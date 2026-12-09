"""Deterministic translator from SymPy expressions to RustMath keyboard protocol.

The protocol uses brace-delimited operator groups such as `{integral({sin({x})},{x})}`,
`{frac({1},{x^2+1})}`, `{=({2*x+3},{7})}`, and `{derivation_diff({x},{y})+y=0}`.
Any unsupported SymPy node raises ``UnsupportedProtocolExpr`` rather than emitting
ambiguous syntax.
"""

from __future__ import annotations

import re
from typing import Iterable

import sympy as sp
from sympy.core.function import AppliedUndef

_VALID_SYMBOL = re.compile(r"^[a-zA-Z](?:_[0-9]+)?$")

_UNARY_FUNCS: dict[type, str] = {
    sp.sin: "sin",
    sp.cos: "cos",
    sp.tan: "tan",
    sp.cot: "cot",
    sp.sec: "sec",
    sp.csc: "csc",
    sp.asin: "asin",
    sp.acos: "acos",
    sp.atan: "atan",
    sp.acot: "acot",
    sp.asec: "asec",
    sp.acsc: "acsc",
    sp.sinh: "sinh",
    sp.cosh: "cosh",
    sp.tanh: "tanh",
    sp.coth: "coth",
    sp.sech: "sech",
    sp.csch: "csch",
    sp.asinh: "asinh",
    sp.acosh: "acosh",
    sp.atanh: "atanh",
    sp.acoth: "acoth",
    sp.asech: "asech",
    sp.acsch: "acsch",
    sp.Abs: "abs",
    sp.floor: "floor",
    sp.factorial: "factorial",
}

_REL_OPS: dict[type, str] = {
    sp.Eq: "=",
    sp.Lt: "<",
    sp.Le: "<=",
    sp.Gt: ">",
    sp.Ge: ">=",
}


class UnsupportedProtocolExpr(ValueError):
    """Raised when a SymPy object has no unambiguous RustMath protocol encoding."""


def _needs_mul_parens(expr: sp.Basic) -> bool:
    return isinstance(expr, sp.Add) or (isinstance(expr, sp.Number) and expr.is_negative)


def _needs_pow_base_parens(expr: sp.Basic, ode_mode: bool = False) -> bool:
    if isinstance(expr, sp.Symbol):
        return False
    if ode_mode and isinstance(expr, AppliedUndef) and expr.func.__name__ == "y":
        return False
    if isinstance(expr, sp.Integer) and expr >= 0:
        return False
    if expr in (sp.pi, sp.E):
        return False
    return True


def _needs_pow_exp_parens(expr: sp.Basic) -> bool:
    if isinstance(expr, sp.Integer) and expr >= 0:
        return False
    if isinstance(expr, sp.Symbol):
        return False
    return True


def _fmt_symbol(sym: sp.Symbol) -> str:
    name = sym.name
    if not _VALID_SYMBOL.match(name):
        raise UnsupportedProtocolExpr(f"unsupported symbol name {name!r}")
    return name


def _fmt_rational(val: sp.Rational) -> str:
    p, q = int(val.p), int(val.q)
    if q == 1:
        return str(p)
    if p < 0:
        return f"-frac({{{abs(p)}}},{{{q}}})"
    return f"frac({{{p}}},{{{q}}})"


def _fmt_pow(base: sp.Expr, exp: sp.Expr, ode_mode: bool) -> str:
    if exp == 1:
        return _expr_body(base, ode_mode)
    if base == sp.E:
        exp_s = _expr_body(exp, ode_mode)
        return f"\\e^({exp_s})" if _needs_pow_exp_parens(exp) else f"\\e^{exp_s}"
    if exp == sp.Rational(1, 2):
        return f"root2({{{_expr_body(base, ode_mode)}}})"
    if exp == sp.Rational(-1, 2):
        return f"frac({{1}},{{root2({{{_expr_body(base, ode_mode)}}})}})"
    if isinstance(exp, sp.Rational) and exp.p == 1 and exp.q > 2:
        return f"root({{{exp.q}}},{{{_expr_body(base, ode_mode)}}})"
    if exp.is_Number and exp.is_negative:
        denom = base if exp == -1 else sp.Pow(base, -exp, evaluate=False)
        return f"frac({{1}},{{{_expr_body(denom, ode_mode)}}})"
    base_s = _expr_body(base, ode_mode)
    if _needs_pow_base_parens(base, ode_mode):
        base_s = f"({base_s})"
    exp_s = _expr_body(exp, ode_mode)
    if _needs_pow_exp_parens(exp):
        exp_s = f"({exp_s})"
    return f"{base_s}^{exp_s}"


def _fmt_mul(expr: sp.Mul, ode_mode: bool) -> str:
    coeff, rest = expr.as_coeff_Mul()
    sign = ""
    if coeff < 0:
        sign = "-"
        coeff = -coeff
    num_factors: list[sp.Expr] = []
    den_factors: list[sp.Expr] = []
    if isinstance(coeff, sp.Rational):
        if coeff.p != 1:
            num_factors.append(sp.Integer(coeff.p))
        if coeff.q != 1:
            den_factors.append(sp.Integer(coeff.q))
    elif coeff != 1:
        num_factors.append(coeff)

    factors = list(rest.args) if isinstance(rest, sp.Mul) else ([] if rest == 1 else [rest])
    for factor in factors:
        if isinstance(factor, sp.Pow) and factor.exp.is_Number and factor.exp.is_negative:
            inv_exp = -factor.exp
            den_factors.append(factor.base if inv_exp == 1 else sp.Pow(factor.base, inv_exp, evaluate=False))
        else:
            num_factors.append(factor)

    def join_factors(items: list[sp.Expr]) -> str:
        if not items:
            return "1"
        rendered: list[str] = []
        for item in items:
            part = _expr_body(item, ode_mode)
            rendered.append(f"({part})" if _needs_mul_parens(item) else part)
        return "*".join(rendered)

    num_s = join_factors(num_factors)
    if den_factors:
        den_s = join_factors(den_factors)
        return f"{sign}frac({{{num_s}}},{{{den_s}}})"
    return f"{sign}{num_s}"


def _fmt_add(expr: sp.Add, ode_mode: bool) -> str:
    # Deterministic order (variables before pure numbers) without triggering SymPy evalf.
    terms = sorted(expr.args, key=lambda t: (not bool(t.free_symbols), t.sort_key()))
    parts: list[str] = []
    for idx, term in enumerate(terms):
        if isinstance(term, sp.Number) and term.is_negative:
            body = _expr_body(-term, ode_mode)
            parts.append(f"-{body}")
            continue
        if isinstance(term, sp.Mul) and term.args and term.args[0] == -1:
            rest_args = term.args[1:]
            pos_term = rest_args[0] if len(rest_args) == 1 else sp.Mul(*rest_args, evaluate=False)
            body = _expr_body(pos_term, ode_mode)
            parts.append(f"-({body})" if isinstance(pos_term, sp.Add) else f"-{body}")
            continue
        if isinstance(term, sp.Mul) and term.args and isinstance(term.args[0], sp.Number) and term.args[0].is_negative:
            pos_term = sp.Mul(-term.args[0], *term.args[1:], evaluate=False)
            body = _expr_body(pos_term, ode_mode)
            parts.append(f"-{body}")
            continue
        body = _expr_body(term, ode_mode)
        parts.append(body if idx == 0 else f"+{body}")
    return "".join(parts)


def _fmt_derivative(expr: sp.Derivative, ode_mode: bool) -> str:
    if len(expr.variable_count) != 1:
        raise UnsupportedProtocolExpr("mixed partial derivative not supported")
    var, order = expr.variable_count[0]
    if not isinstance(var, sp.Symbol) or not isinstance(order, sp.Integer) or int(order) < 1:
        raise UnsupportedProtocolExpr("non-integer derivative order")
    var_s = _fmt_symbol(var)
    body_s = _expr_body(expr.expr, ode_mode)
    if int(order) == 1:
        return f"derivation_diff({{{var_s}}},{{{body_s}}})"
    return f"nderivation_diff({{{var_s}}},{{{int(order)}}},{{{body_s}}})"


def _fmt_integral(expr: sp.Integral, ode_mode: bool) -> str:
    if len(expr.limits) != 1:
        raise UnsupportedProtocolExpr("multi-variable integral not supported directly")
    lim = expr.limits[0]
    if not isinstance(lim[0], sp.Symbol):
        raise UnsupportedProtocolExpr("non-symbol integration variable")
    var_s = _fmt_symbol(lim[0])
    body_s = _expr_body(expr.function, ode_mode)
    if len(lim) == 1:
        return f"integral({{{body_s}}},{{{var_s}}})"
    if len(lim) == 3:
        lo_s = _expr_body(lim[1], ode_mode)
        hi_s = _expr_body(lim[2], ode_mode)
        return f"integral_def({{{lo_s}}},{{{hi_s}}},{{{body_s}}},{{{var_s}}})"
    raise UnsupportedProtocolExpr("unsupported integral limit tuple")


def _fmt_limit(expr: sp.Limit, ode_mode: bool) -> str:
    body, var, pt, direction = expr.args
    if not isinstance(var, sp.Symbol):
        raise UnsupportedProtocolExpr("non-symbol limit variable")
    dir_s = str(direction)
    op = {"+": "lim_right", "-": "lim_left", "+-": "lim"}.get(dir_s)
    if op is None:
        raise UnsupportedProtocolExpr(f"unsupported limit direction {dir_s!r}")
    return f"{op}({{{_fmt_symbol(var)}}},{{{_expr_body(pt, ode_mode)}}},{{{_expr_body(body, ode_mode)}}})"


def _fmt_sum(expr: sp.Sum, ode_mode: bool) -> str:
    if len(expr.limits) != 1:
        raise UnsupportedProtocolExpr("nested Sum limits unsupported")
    var, lo, hi = expr.limits[0]
    if not isinstance(var, sp.Symbol):
        raise UnsupportedProtocolExpr("non-symbol summation index")
    return (
        f"sigma_def({{{_fmt_symbol(var)}}},{{{_expr_body(lo, ode_mode)}}},"
        f"{{{_expr_body(hi, ode_mode)}}},{{{_expr_body(expr.function, ode_mode)}}})"
    )


def _expr_body(expr: sp.Basic, ode_mode: bool = False) -> str:
    if expr is sp.pi:
        return "\\pi"
    if expr is sp.E:
        return "\\e"
    if expr is sp.I:
        return "\\i"
    if expr is sp.oo:
        return "\\infty"
    if expr is -sp.oo:
        return "-\\infty"
    if expr in (sp.zoo, sp.nan) or isinstance(expr, sp.Float):
        raise UnsupportedProtocolExpr(f"unsupported constant/float {expr!r}")
    if isinstance(expr, sp.Integer):
        return str(int(expr))
    if isinstance(expr, sp.Rational):
        return _fmt_rational(expr)
    if isinstance(expr, sp.Symbol):
        return _fmt_symbol(expr)
    if isinstance(expr, AppliedUndef):
        if ode_mode and expr.func.__name__ == "y" and len(expr.args) == 1:
            return "y"
        raise UnsupportedProtocolExpr(f"unsupported undefined function {expr!r}")
    if isinstance(expr, sp.Add):
        return _fmt_add(expr, ode_mode)
    if isinstance(expr, sp.Mul):
        return _fmt_mul(expr, ode_mode)
    if isinstance(expr, sp.Pow):
        return _fmt_pow(expr.base, expr.exp, ode_mode)
    if isinstance(expr, sp.exp):
        arg = expr.args[0]
        arg_s = _expr_body(arg, ode_mode)
        return f"\\e^({arg_s})" if _needs_pow_exp_parens(arg) else f"\\e^{arg_s}"
    if isinstance(expr, sp.log):
        if len(expr.args) == 1:
            return f"ln({{{_expr_body(expr.args[0], ode_mode)}}})"
        if len(expr.args) == 2:
            # RustMath protocol uses log({argument},{base}).
            return f"log({{{_expr_body(expr.args[0], ode_mode)}}},{{{_expr_body(expr.args[1], ode_mode)}}})"
        raise UnsupportedProtocolExpr("unsupported log arity")
    if isinstance(expr, sp.binomial):
        return f"choose({{{_expr_body(expr.args[0], ode_mode)}}},{{{_expr_body(expr.args[1], ode_mode)}}})"
    if isinstance(expr, sp.Mod):
        return f"mod({{{_expr_body(expr.args[0], ode_mode)}}},{{{_expr_body(expr.args[1], ode_mode)}}})"
    if isinstance(expr, sp.Derivative):
        return _fmt_derivative(expr, ode_mode)
    if isinstance(expr, sp.Integral):
        return _fmt_integral(expr, ode_mode)
    if isinstance(expr, sp.Limit):
        return _fmt_limit(expr, ode_mode)
    if isinstance(expr, sp.Sum):
        return _fmt_sum(expr, ode_mode)
    if type(expr) in _UNARY_FUNCS:
        fn_name = _UNARY_FUNCS[type(expr)]
        return f"{fn_name}({{{_expr_body(expr.args[0], ode_mode)}}})"
    if type(expr) in _REL_OPS:
        op = _REL_OPS[type(expr)]
        return f"{_expr_body(expr.lhs, ode_mode)}{op}{_expr_body(expr.rhs, ode_mode)}"
    raise UnsupportedProtocolExpr(f"unsupported SymPy node {type(expr).__name__}: {expr!r}")


def to_protocol(expr: sp.Basic, *, ode_mode: bool = False) -> str:
    """Converts a single SymPy expression or relation into `{...}` protocol text."""
    return "{" + _expr_body(expr, ode_mode=ode_mode) + "}"


def system_to_protocol(relations: Iterable[sp.Basic]) -> str:
    """Converts a sequence of SymPy relations into `system({...},...)` protocol text."""
    encoded: list[str] = []
    for rel in relations:
        op = _REL_OPS.get(type(rel))
        if op is None:
            raise UnsupportedProtocolExpr(f"system member must be a relation, got {type(rel).__name__}")
        lhs = _expr_body(rel.lhs, ode_mode=False)
        rhs = _expr_body(rel.rhs, ode_mode=False)
        encoded.append(f"{{{op}({{{lhs}}},{{{rhs}}})}}")
    if len(encoded) < 2:
        raise UnsupportedProtocolExpr("system requires at least 2 relations")
    return "system(" + ",".join(encoded) + ")"


def ode_to_protocol(expr: sp.Basic) -> str:
    """Converts a SymPy ODE `Eq(lhs, rhs)` or residual `expr` (= 0) to protocol text."""
    if isinstance(expr, sp.Eq):
        lhs = _expr_body(expr.lhs, ode_mode=True)
        rhs = _expr_body(expr.rhs, ode_mode=True)
        return f"{{{lhs}={rhs}}}"
    return f"{{{_expr_body(expr, ode_mode=True)}=0}}"
