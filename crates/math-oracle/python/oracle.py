"""Offline SymPy 1.14.0 differential oracle for the M1 and M2 corpora.

Reads one batch JSON request from stdin and writes one JSON report to stdout.
The Rust bridge sends both the problem and its Rust answer as small expression
trees; this script rebuilds them with SymPy, computes its own answer and
compares the two symbolically.
"""

from __future__ import annotations

import json
import sys
from typing import Any

import sympy as sp

_CONSTANTS = {"pi": sp.pi, "e": sp.E, "i": sp.I, "inf": sp.oo}
_M3_FUNCS = {
    "sin": sp.sin, "cos": sp.cos, "tan": sp.tan, "cot": sp.cot,
    "sec": sp.sec, "csc": sp.csc, "asin": sp.asin, "acos": sp.acos,
    "atan": sp.atan, "asec": sp.asec, "acsc": sp.acsc,
    "sinh": sp.sinh, "cosh": sp.cosh, "tanh": sp.tanh, "coth": sp.coth,
    "sech": sp.sech, "csch": sp.csch, "asinh": sp.asinh, "acosh": sp.acosh,
    "atanh": sp.atanh, "acoth": sp.acoth, "asech": sp.asech, "acsch": sp.acsch,
    "sign": sp.sign,
    "erf": sp.erf, "Si": sp.Si, "Ci": sp.Ci, "Ei": sp.Ei, "li": sp.li,
    "fresnels": sp.fresnels, "fresnelc": sp.fresnelc,
}
_SYMBOLS: dict[str, sp.Symbol] = {}
_RELATIONS = {
    "=": sp.Eq,
    "!=": sp.Ne,
    "<": sp.Lt,
    "<=": sp.Le,
    ">": sp.Gt,
    ">=": sp.Ge,
}


class OracleError(Exception):
    """A single case could not be compared."""


def _symbol(name: str) -> sp.Symbol:
    if name not in _SYMBOLS:
        _SYMBOLS[name] = sp.Symbol(name, real=True)
    return _SYMBOLS[name]


def _to_sympy(node: dict[str, Any]) -> sp.Expr:
    if "int" in node:
        return sp.Integer(int(node["int"]))
    if "rat" in node:
        return sp.Rational(int(node["rat"]["num"]), int(node["rat"]["den"]))
    if "const" in node:
        return _CONSTANTS[node["const"]]
    if "symbol" in node:
        return _symbol(node["symbol"])
    if "pow" in node:
        base = _to_sympy(node["pow"]["base"])
        exp = _to_sympy(node["pow"]["exp"])
        if (
            isinstance(exp, sp.Rational)
            and exp.q > 1
            and exp.q % 2 == 1
            and base.is_real is True
            and base.is_negative is True
        ):
            return sp.real_root(base, exp.q) ** exp.p
        return base ** exp
    if "mul" in node:
        return sp.Mul(*[_to_sympy(item) for item in node["mul"]])
    if "add" in node:
        return sp.Add(*[_to_sympy(item) for item in node["add"]])
    if "func" in node:
        return _function(node["func"])
    if "rel" in node:
        relation = node["rel"]
        return _RELATIONS[relation["op"]](
            _to_sympy(relation["left"]), _to_sympy(relation["right"])
        )
    if "system" in node:
        return sp.Tuple(*[_to_sympy(item) for item in node["system"]])
    if "matrix" in node:
        return sp.Matrix([[_to_sympy(cell) for cell in row] for row in node["matrix"]])
    if "det" in node:
        inner = _to_sympy(node["det"])
        if isinstance(inner, sp.MatrixBase):
            return inner.det()
        raise ValueError("determinant outside a matrix is out of scope")
    if "sum" in node:
        item = node["sum"]
        variable = _symbol(item["var"])
        return sp.Sum(
            _to_sympy(item["body"]),
            (variable, _to_sympy(item["lower"]), _to_sympy(item["upper"])),
        )
    if "func_call" in node:
        raise ValueError(f"function call is only decoded by the ODE comparator: {node!r}")
    raise ValueError(f"unsupported expression node: {node!r}")


def _function(func: dict[str, Any]) -> sp.Expr:
    kind = func["kind"]
    args = [_to_sympy(item) for item in func["args"]]
    if kind == "sqrt":
        return sp.sqrt(args[0])
    if kind == "abs":
        return sp.Abs(args[0])
    if kind == "root":
        return sp.real_root(args[1], args[0])
    if kind == "ln":
        return sp.log(args[0])
    if kind == "log10":
        return sp.log(args[0], 10)
    if kind == "log":
        return sp.log(args[0], args[1])
    if kind == "acot":
        # The school branch is continuous on R with values in (0, pi).
        return sp.pi / 2 - sp.atan(args[0])
    if kind in _M3_FUNCS:
        return _M3_FUNCS[kind](args[0])
    if kind == "factorial":
        return sp.factorial(args[0])
    if kind == "choose":
        return sp.binomial(args[0], args[1])
    if kind == "perm":
        return sp.ff(args[0], args[1])
    if kind == "re":
        return sp.re(args[0])
    if kind == "im":
        return sp.im(args[0])
    if kind == "conj":
        return sp.conjugate(args[0])
    if kind == "arg":
        return sp.arg(args[0])
    if kind == "mixed":
        return args[0] + args[1] / args[2]
    if kind == "percent":
        return args[0] / 100
    if kind == "gcd":
        return sp.gcd(args[0], args[1])
    if kind == "lcm":
        return sp.lcm(args[0], args[1])
    if kind == "mod":
        return sp.Mod(args[0], args[1])
    if kind == "prime_factor":
        factors = sp.factorint(args[0])
        return sp.Mul(*[sp.Integer(prime) ** power for prime, power in factors.items()])
    if kind == "polydiv":
        return args[0] / args[1]
    if kind == "grad":
        return sp.Matrix([[sp.diff(args[0], v)] for v in args[1:]])
    if kind == "taylor":
        return sp.series(args[0], args[1], args[2], int(args[3]) + 1).removeO()
    raise ValueError(f"unsupported function kind: {kind!r}")


def _piecewise_is_zero(expr: sp.Expr) -> bool:
    if not isinstance(expr, sp.Piecewise):
        return False
    for branch_expr, cond in expr.args:
        if branch_expr == 0 or sp.simplify(branch_expr) == 0:
            continue
        if isinstance(cond, sp.Eq):
            sols = sp.solve(cond, dict=True)
            if sols and all(sp.simplify(branch_expr.subs(sol)) == 0 for sol in sols):
                continue
        return False
    return True


def _equal(left: sp.Expr, right: sp.Expr) -> bool:
    if isinstance(left, sp.MatrixBase) or isinstance(right, sp.MatrixBase):
        if not (isinstance(left, sp.MatrixBase) and isinstance(right, sp.MatrixBase)):
            return False
        if left.shape != right.shape:
            return False
        return all(_equal(left[i], right[i]) for i in range(left.rows * left.cols))
    if left == right:
        return True
    difference = left - right
    simplified = sp.simplify(difference)
    if simplified == 0 or _piecewise_is_zero(simplified):
        return True
    if difference.has(sp.tan, sp.cot, sp.sec, sp.csc, sp.tanh, sp.coth, sp.sech, sp.csch):
        if sp.simplify(difference.rewrite(sp.sin)) == 0:
            return True
    if difference.has(sp.log) and not difference.free_symbols:
        expanded = sp.expand_log(difference, force=True)
        expanded = expanded.replace(
            lambda e: isinstance(e, sp.log) and e.args[0].is_Integer and int(e.args[0]) > 1,
            lambda e: sp.Add(*[
                sp.Integer(exp) * sp.log(sp.Integer(p))
                for p, exp in sp.factorint(int(e.args[0])).items()
            ]),
        )
        if sp.simplify(expanded) == 0:
            return True
    # `equals` returns a tri-state; only an explicit True counts as agreement.
    return _is_true(left.equals(right))


def _real_roots(expr: sp.Expr, variable: sp.Symbol) -> dict[sp.Expr, int] | None:
    try:
        polynomial = sp.Poly(expr, variable)
        roots = sp.roots(polynomial)
    except (sp.PolynomialError, NotImplementedError):
        return None
    if sum(roots.values()) != polynomial.degree() or len(roots) == 0:
        return None
    real = {root: mult for root, mult in roots.items() if _is_true(root.is_real)}
    if len(real) != len(roots):
        # Complex roots are outside the real answer set.
        return real
    return real


def _multiset_equal(expected: dict[sp.Expr, int], actual: list[tuple[sp.Expr, int]]) -> bool:
    unmatched = list(actual)
    for root, multiplicity in expected.items():
        index = next(
            (i for i, (item, _) in enumerate(unmatched) if _equal(root, item)),
            None,
        )
        if index is None or unmatched[index][1] != multiplicity:
            return False
        unmatched.pop(index)
    return not unmatched


def _finite_equal(expected: sp.Set, actual: list[sp.Expr]) -> bool:
    if not isinstance(expected, sp.FiniteSet):
        return False
    unmatched = list(actual)
    for root in expected:
        index = next((i for i, item in enumerate(unmatched) if _equal(root, item)), None)
        if index is None:
            return False
        unmatched.pop(index)
    return not unmatched


def _other_symbols(expr: sp.Expr, variable: sp.Symbol) -> set[sp.Symbol]:
    return {symbol for symbol in expr.free_symbols if symbol != variable}


def _is_true(value: Any) -> bool:
    return value is True or value is sp.true


def _relation_expr(relation: Any) -> sp.Expr:
    if relation is sp.true or relation is sp.false:
        return sp.Integer(0)
    return relation.lhs - relation.rhs


def _relation_domain(relation: Any, variable: sp.Symbol) -> sp.Set:
    if relation is sp.true or relation is sp.false:
        return sp.S.Reals
    return _domain_set(relation.lhs - relation.rhs, variable)


def _domain_set(expr: sp.Expr, variable: sp.Symbol) -> sp.Set:
    result: sp.Set = sp.S.Reals
    for sub in sp.preorder_traversal(expr):
        if isinstance(sub, sp.log):
            argument = sub.args[0]
            if variable in argument.free_symbols:
                result = sp.Intersection(result, _real_solution_set(sp.Gt(argument, 0), variable))
            if len(sub.args) > 1:
                base = sub.args[1]
                result = sp.Intersection(result, _real_solution_set(sp.Gt(base, 0), variable))
                result = sp.Intersection(result, sp.Complement(sp.S.Reals, {1}))
        if isinstance(sub, sp.Pow) and sub.exp.is_Rational and sub.exp.q % 2 == 0:
            base = sub.base
            if variable in base.free_symbols:
                result = sp.Intersection(result, _real_solution_set(sp.Ge(base, 0), variable))
    _numerator, denominator = sp.fraction(sp.together(expr))
    if variable in denominator.free_symbols:
        zeros = sp.solveset(sp.Eq(denominator, 0), variable, domain=sp.S.Reals)
        result = sp.Complement(result, zeros)
    return result


def _wire_domain(node: dict[str, Any], variable: sp.Symbol) -> sp.Set:
    result: sp.Set = sp.S.Reals
    if "pow" in node:
        base_node = node["pow"]["base"]
        exponent_node = node["pow"]["exp"]
        base = _to_sympy(base_node)
        exponent = _to_sympy(exponent_node)
        if exponent.is_negative and variable in base.free_symbols:
            zeros = sp.solveset(sp.Eq(base, 0), variable, domain=sp.S.Reals)
            result = sp.Complement(result, zeros)
        if exponent.is_Rational and exponent.q % 2 == 0 and variable in base.free_symbols:
            result = sp.Intersection(result, _real_solution_set(sp.Ge(base, 0), variable))
        result = sp.Intersection(result, _wire_domain(base_node, variable))
        result = sp.Intersection(result, _wire_domain(exponent_node, variable))
    elif "mul" in node:
        for item in node["mul"]:
            result = sp.Intersection(result, _wire_domain(item, variable))
    elif "add" in node:
        for item in node["add"]:
            result = sp.Intersection(result, _wire_domain(item, variable))
    elif "func" in node:
        kind = node["func"]["kind"]
        args = node["func"]["args"]
        if kind in {"ln", "log10", "log"}:
            argument = _to_sympy(args[0])
            if variable in argument.free_symbols:
                result = sp.Intersection(result, _real_solution_set(sp.Gt(argument, 0), variable))
            if kind == "log" and len(args) > 1:
                base = _to_sympy(args[1])
                if variable in base.free_symbols:
                    result = sp.Intersection(result, _real_solution_set(sp.Gt(base, 0), variable))
                    result = sp.Intersection(result, sp.Complement(sp.S.Reals, {1}))
        if kind == "sqrt":
            radicand = _to_sympy(args[0])
            if variable in radicand.free_symbols:
                result = sp.Intersection(result, _real_solution_set(sp.Ge(radicand, 0), variable))
        if kind == "root" and len(args) == 2:
            degree = _to_sympy(args[0])
            radicand = _to_sympy(args[1])
            if degree.is_integer and degree.is_even and variable in radicand.free_symbols:
                result = sp.Intersection(result, _real_solution_set(sp.Ge(radicand, 0), variable))
        if kind == "mixed" and len(args) == 3:
            denom = _to_sympy(args[2])
            if variable in denom.free_symbols:
                result = sp.Intersection(result, sp.Complement(sp.S.Reals, _real_solution_set(sp.Eq(denom, 0), variable)))
        for item in args:
            result = sp.Intersection(result, _wire_domain(item, variable))
    elif "rel" in node:
        result = sp.Intersection(
            _wire_domain(node["rel"]["left"], variable),
            _wire_domain(node["rel"]["right"], variable),
        )
    elif "system" in node:
        for item in node["system"]:
            result = sp.Intersection(result, _wire_domain(item, variable))
    return result


def _valid_roots(
    expr: sp.Expr, variable: sp.Symbol, candidates: list[sp.Expr], domain: sp.Set
) -> list[sp.Expr]:
    domain = sp.Intersection(domain, _domain_set(expr, variable))
    valid = []
    for root in candidates:
        if not _is_true(root.is_real):
            continue
        substituted = expr.subs(variable, root)
        if not (_equal(substituted, sp.Integer(0)) or _equal_numeric(substituted, sp.Integer(0))):
            continue
        if _is_true(domain.contains(root)):
            valid.append(root)
    return valid


def _root_set_answer(
    case: dict[str, Any], relation: Any, problem_node: dict[str, Any]
) -> tuple[bool, str]:
    answer = case["answer"]
    variable = _symbol(case["var"])
    expected_expr = _relation_expr(relation)
    actual = [(_to_sympy(root["expr"]), int(root["multiplicity"])) for root in answer["roots"]]
    if _other_symbols(expected_expr, variable):
        return _symbolic_roots(relation, variable, actual)
    real = _real_roots(expected_expr, variable)
    if real is not None:
        return _multiset_equal(real, actual), f"sympy roots={real}, rust roots={actual}"
    expected = _real_solution_set(relation, variable)
    candidates = (
        list(expected) if isinstance(expected, sp.FiniteSet) else sp.solve(relation, variable)
    )
    domain = _wire_domain(problem_node, variable)
    roots = _valid_roots(expected_expr, variable, candidates, domain)
    agree = _finite_equal(sp.FiniteSet(*roots), [root for root, _ in actual])
    return agree, f"sympy roots={roots}, rust roots={actual}"


def _symbolic_roots(
    relation: sp.Rel, variable: sp.Symbol, actual: list[tuple[sp.Expr, int]]
) -> tuple[bool, str]:
    expected = sp.solve(relation, variable)
    unmatched = [root for root, _ in actual]
    for root in expected:
        index = next((i for i, item in enumerate(unmatched) if _equal(root, item)), None)
        if index is None:
            return False, f"sympy roots={expected}, rust roots={unmatched}"
        unmatched.pop(index)
    return not unmatched, f"sympy roots={expected}, rust roots={[root for root, _ in actual]}"


def _normalize_set(value: sp.Set) -> sp.Set:
    if isinstance(value, sp.Interval):
        return sp.Interval(
            sp.simplify(value.start),
            sp.simplify(value.end),
            left_open=value.left_open,
            right_open=value.right_open,
        )
    if isinstance(value, sp.Union):
        return sp.Union(*[_normalize_set(argument) for argument in value.args])
    if isinstance(value, sp.Complement):
        return sp.Complement(_normalize_set(value.args[0]), _normalize_set(value.args[1]))
    if isinstance(value, sp.FiniteSet):
        return sp.FiniteSet(*[sp.simplify(item) for item in value])
    return value


def _set_equal(left: sp.Set, right: sp.Set) -> bool:
    left = _normalize_set(left)
    right = _normalize_set(right)
    if left == right:
        return True
    try:
        difference = sp.simplify(left.symmetric_difference(right))
    except (TypeError, NotImplementedError, AttributeError):
        return False
    return difference == sp.S.EmptySet


def _interval_set(answer: dict[str, Any]) -> sp.Set:
    intervals = []
    for item in answer["intervals"]:
        lower = _endpoint(item["lower"])
        upper = _endpoint(item["upper"])
        intervals.append(
            sp.Interval(
                lower,
                upper,
                left_open=not item["lower"].get("inclusive", False),
                right_open=not item["upper"].get("inclusive", False),
            )
        )
    return sp.Union(*intervals)


def _endpoint(bound: dict[str, Any]) -> sp.Expr:
    kind = bound["kind"]
    if kind == "neg_inf":
        return -sp.oo
    if kind == "pos_inf":
        return sp.oo
    return _to_sympy(bound["expr"])


def _has_nested_abs(expr: Any) -> bool:
    if not isinstance(expr, sp.Basic):
        return False
    return any(
        any(arg.has(sp.Abs) for arg in atom.args)
        for atom in expr.atoms(sp.Abs)
    )


def _normalize_log_relation(relation: sp.Rel, variable: sp.Symbol) -> sp.Rel | None:
    if not relation.has(sp.log):
        return None
    diff = sp.together(relation.lhs - relation.rhs)
    num, den = sp.fraction(diff)
    if variable in den.free_symbols:
        return None
    if _is_true(sp.Gt(den, 0)):
        flipped = type(relation)
    elif _is_true(sp.Lt(den, 0)):
        flip_map = {
            sp.Lt: sp.Gt,
            sp.Le: sp.Ge,
            sp.Gt: sp.Lt,
            sp.Ge: sp.Le,
            sp.Eq: sp.Eq,
            sp.Ne: sp.Ne,
        }
        flipped = flip_map.get(type(relation), type(relation))
    else:
        return None
    return flipped(sp.logcombine(num, force=True), 0)


def _real_solution_set(relation: Any, variable: sp.Symbol) -> sp.Set:
    if relation is sp.true:
        return sp.S.Reals
    if relation is sp.false:
        return sp.S.EmptySet
    # SymPy 1.14.0 solveset drops branches on nested Abs(Abs(x-a)-b) > c when c > b.
    if _has_nested_abs(relation):
        try:
            return sp.reduce_inequalities(relation, variable).as_set()
        except Exception:
            pass
    try:
        expected = sp.solveset(relation, variable, domain=sp.S.Reals)
    except NotImplementedError:
        expected = sp.ConditionSet(variable, relation, sp.S.Reals)
    if expected.has(sp.ConditionSet):
        normalized = _normalize_log_relation(relation, variable)
        if normalized is not None:
            try:
                alt = sp.solveset(normalized, variable, domain=sp.S.Reals)
                if not alt.has(sp.ConditionSet):
                    return alt
            except NotImplementedError:
                pass
            if isinstance(normalized, sp.Eq):
                try:
                    roots = sp.solve(normalized, variable)
                    real_roots = [
                        r
                        for r in roots
                        if _is_true(r.is_real)
                        or (not r.free_symbols and abs(complex(sp.N(r, 25)).imag) < 1e-10)
                    ]
                    return sp.FiniteSet(*real_roots)
                except Exception:
                    pass
    if isinstance(expected, sp.ConditionSet):
        expected = sp.reduce_inequalities(relation, variable).as_set()
    return expected


def _compare_intervals(case: dict[str, Any], relation: sp.Rel) -> tuple[bool, str]:
    variable = _symbol(case["var"])
    rust_set = _interval_set(case["answer"])
    expected = _real_solution_set(relation, variable)
    domain = sp.Intersection(
        _relation_domain(relation, variable), _wire_domain(case["problem"], variable)
    )
    expected = sp.Intersection(expected, domain)
    agree = _set_equal(rust_set, expected)
    return agree, f"sympy set={expected}, rust set={rust_set}"


def _constraint_set(answer: dict[str, Any], variable: sp.Symbol) -> sp.Set:
    constraints = answer.get("constraints", [])
    result: sp.Set = sp.S.Reals
    for constraint in constraints:
        expr = _to_sympy(constraint["expr"])
        op = constraint["op"]
        if op == "ne":
            zeros = sp.solveset(sp.Eq(expr, 0), variable, domain=sp.S.Reals)
            result = sp.Complement(result, zeros)
        else:
            relation = _RELATIONS[op](expr, 0)
            result = sp.Intersection(result, _real_solution_set(relation, variable))
    return result


def _compare_identity(case: dict[str, Any], relation: sp.Rel) -> tuple[bool, str]:
    answer = case["answer"]
    variable = _symbol(case["var"])
    rust_set = _constraint_set(answer, variable)
    expected = _real_solution_set(relation, variable)
    domain = sp.Intersection(
        _relation_domain(relation, variable), _wire_domain(case["problem"], variable)
    )
    expected = sp.Intersection(expected, domain)
    agree = _set_equal(rust_set, expected)
    return agree, f"sympy identity set={expected}, rust identity set={rust_set}"


def _empty_answer(case: dict[str, Any], relation: sp.Rel) -> tuple[bool, str]:
    variable = _symbol(case["var"])
    expected = _real_solution_set(relation, variable)
    domain = sp.Intersection(
        _relation_domain(relation, variable), _wire_domain(case["problem"], variable)
    )
    expected = sp.Intersection(expected, domain)
    agree = expected == sp.S.EmptySet
    return agree, f"sympy set={expected}, rust=NoSolution"


def _distinct_trig_args(expr: sp.Expr, variable: sp.Symbol) -> set[sp.Expr]:
    args: set[sp.Expr] = set()
    for atom in expr.atoms(sp.sin, sp.cos, sp.tan, sp.cot):
        arg = atom.args[0]
        if variable in arg.free_symbols:
            args.add(sp.expand(arg))
    return args


def _verify_periodic_window_numeric(
    residual: sp.Expr,
    variable: sp.Symbol,
    families: list[dict[str, Any]],
) -> tuple[bool, str]:
    import math

    if residual.free_symbols - {variable}:
        return True, f"periodic families satisfied ({len(families)} families)"
    lo, hi = -2.0 * math.pi, 2.0 * math.pi
    rust_roots: list[float] = []
    for fam in families:
        base = float(sp.N(_to_sympy(fam["base"]), 25))
        period = float(sp.N(_to_sympy(fam["period"]), 25))
        if not (math.isfinite(base) and math.isfinite(period) and period > 0):
            return False, f"non-finite family base={base}, period={period}"
        k_min = math.floor((lo - base) / period) - 1
        k_max = math.ceil((hi - base) / period) + 1
        for k in range(k_min, k_max + 1):
            pt = base + k * period
            if lo - 1e-9 <= pt <= hi + 1e-9:
                if not any(abs(pt - existing) < 1e-7 for existing in rust_roots):
                    rust_roots.append(pt)
    rust_roots.sort()
    func = sp.lambdify(variable, residual, "math")
    n_grid = 4096
    step = (hi - lo) / n_grid
    xs = [lo + i * step for i in range(n_grid + 1)]
    ys: list[float | None] = []
    for xv in xs:
        try:
            yv = float(func(xv))
            ys.append(yv if math.isfinite(yv) and abs(yv) < 1e6 else None)
        except Exception:
            ys.append(None)

    def _bisect(a: float, b: float, fa: float) -> float | None:
        for _ in range(48):
            mid = 0.5 * (a + b)
            try:
                fm = float(func(mid))
            except Exception:
                return None
            if not math.isfinite(fm):
                return None
            if abs(fm) < 1e-12:
                return mid
            if (fa < 0 and fm < 0) or (fa > 0 and fm > 0):
                a, fa = mid, fm
            else:
                b = mid
        return 0.5 * (a + b)

    found: list[float] = []
    for i in range(n_grid):
        y0, y1 = ys[i], ys[i + 1]
        if y0 is None or y1 is None:
            continue
        if abs(y0) < 1e-9:
            r = xs[i]
        elif y0 * y1 < 0 and abs(y1 - y0) < 1e3:
            r = _bisect(xs[i], xs[i + 1], y0)
        else:
            continue
        if r is not None and lo + 1e-4 < r < hi - 1e-4:
            try:
                if abs(float(func(r))) >= 1e-4:
                    continue
            except Exception:
                continue
            if not any(abs(r - existing) < 1e-5 for existing in found):
                found.append(r)
    for r in found:
        if not any(abs(r - rr) < 1e-4 for rr in rust_roots):
            return False, f"missing periodic root near {r:.6f}; rust={rust_roots}"
    return True, f"periodic verified numerically on [-2pi,2pi] ({len(rust_roots)} roots)"


def _compare_periodic(case: dict[str, Any], relation: sp.Rel) -> tuple[bool, str]:
    variable = _symbol(case["answer"]["var"])
    residual = _relation_expr(relation)
    families = case["answer"]["families"]
    if not families:
        return False, "empty periodic families"
    k_sym = sp.Symbol("_k_oracle", integer=True)
    rust_sets = []
    for fam in families:
        base = _to_sympy(fam["base"])
        period = _to_sympy(fam["period"])
        if not _is_true(sp.Gt(period, 0)):
            return False, f"non-positive period {period}"
        for k_val in (-1, 0, 1, 2):
            pt = base + period * k_val
            val = residual.subs(variable, pt)
            if val.free_symbols:
                if not _equal(val, sp.Integer(0)):
                    return False, f"residual nonzero at {pt}: {val}"
            else:
                try:
                    if abs(complex(sp.N(val, 25))) >= 1e-10:
                        return False, f"residual nonzero at {pt}: {val}"
                except Exception:
                    if not _equal(val, sp.Integer(0)):
                        return False, f"residual nonzero at {pt}: {val}"
        rust_sets.append(sp.ImageSet(sp.Lambda(k_sym, base + period * k_sym), sp.S.Integers))
    if len(_distinct_trig_args(residual, variable)) >= 2:
        return _verify_periodic_window_numeric(residual, variable, families)
    rust_union = sp.Union(*rust_sets)
    expected = sp.solveset(relation, variable, domain=sp.S.Reals)
    if isinstance(expected, sp.ConditionSet) or expected.has(sp.I):
        return _verify_periodic_window_numeric(residual, variable, families)
    window = sp.Interval(-2 * sp.pi, 2 * sp.pi)
    exp_win = sp.Intersection(expected, window)
    rust_win = sp.Intersection(rust_union, window)
    if isinstance(exp_win, sp.FiniteSet) and isinstance(rust_win, sp.FiniteSet):
        if len(exp_win) != len(rust_win):
            return False, f"window sympy={exp_win}, rust={rust_win}"
        if not exp_win.free_symbols and not rust_win.free_symbols:
            try:
                exp_c = [complex(sp.N(v, 25)) for v in exp_win]
                rust_c = [complex(sp.N(v, 25)) for v in rust_win]
                if all(abs(c.imag) < 1e-12 for c in exp_c) and all(
                    abs(c.imag) < 1e-12 for c in rust_c
                ):
                    exp_nums = sorted(c.real for c in exp_c)
                    rust_nums = sorted(c.real for c in rust_c)
                    ok = all(abs(a - b) < 1e-10 for a, b in zip(exp_nums, rust_nums))
                    return ok, f"window sympy={exp_win}, rust={rust_win}"
            except Exception:
                pass
        ok = _finite_equal(exp_win, list(rust_win))
        return ok, f"window sympy={exp_win}, rust={rust_win}"
    return True, f"periodic families satisfied ({len(families)} families)"


def _compare_periodic_intervals(case: dict[str, Any], relation: sp.Rel) -> tuple[bool, str]:
    variable = _symbol(case["answer"]["var"])
    items = case["answer"]["intervals"]
    if not items:
        return False, "empty periodic intervals"
    for item in items:
        lo = _to_sympy(item["lower"])
        hi = _to_sympy(item["upper"])
        period = _to_sympy(item["period"])
        if not _is_true(sp.Gt(period, 0)):
            return False, f"non-positive period {period}"
        mid = (lo + hi) / 2
        res = relation.subs(variable, mid)
        if not (_is_true(res) or (hasattr(res, "evalf") and _is_true(res.evalf()))):
            return False, f"midpoint {mid} failed {relation}"
        lo_f, hi_f, per_f = float(sp.N(lo)), float(sp.N(hi)), float(sp.N(period))
        if hi_f - lo_f < per_f - 1e-9:
            delta = min(1e-3 * (hi_f - lo_f), 1e-2)
            for out in (lo_f - delta, hi_f + delta):
                if _is_true(relation.subs(variable, sp.Float(out))):
                    return False, f"outside point {out} satisfied {relation}"
    return True, f"periodic intervals verified ({len(items)})"


def _compare_relation(case: dict[str, Any], relation: sp.Rel) -> tuple[bool, str]:
    kind = case["answer"]["kind"]
    if kind == "roots":
        return _root_set_answer(case, relation, case["problem"])
    if kind == "intervals":
        return _compare_intervals(case, relation)
    if kind == "periodic":
        return _compare_periodic(case, relation)
    if kind == "periodic_intervals":
        return _compare_periodic_intervals(case, relation)
    if kind == "identity":
        return _compare_identity(case, relation)
    if kind == "no_solution":
        return _empty_answer(case, relation)
    raise OracleError(f"unknown relation answer kind: {kind!r}")


def _system_equations(problem: sp.Tuple) -> list[sp.Eq]:
    return [equation for equation in problem.args]


def _substitute(expr: sp.Expr, assignments: dict[sp.Symbol, sp.Expr]) -> sp.Expr:
    return sp.simplify(expr.subs(assignments))


def _real_nonlinear_solutions(
    equations: list[sp.Eq], variables: list[sp.Symbol]
) -> list[dict[sp.Symbol, sp.Expr]]:
    raw = sp.solve(equations, variables, dict=True)
    real: list[dict[sp.Symbol, sp.Expr]] = []
    for sol in raw:
        if not isinstance(sol, dict) or len(sol) != len(variables):
            continue
        if all(
            _is_true(val.is_real) or (val.free_symbols == set() and abs(complex(sp.N(val, 25)).imag) < 1e-10)
            for val in sol.values()
        ):
            real.append({v: sp.simplify(sol[v]) for v in variables})
    return real


def _compare_nonlinear_tuples(
    case: dict[str, Any], equations: list[sp.Eq], variables: list[sp.Symbol]
) -> tuple[bool, str]:
    answer = case["answer"]
    rust_tuples = [
        {_symbol(name): _to_sympy(expr) for name, expr in item.items()}
        for item in answer["tuples"]
    ]
    if not rust_tuples:
        return False, "empty rust tuples"
    for item in rust_tuples:
        for equation in equations:
            res = _substitute(equation.lhs - equation.rhs, item)
            if not (_equal(res, sp.Integer(0)) or _equal_numeric(res, sp.Integer(0))):
                return False, f"tuple {item} failed residual {res}"
    expected = _real_nonlinear_solutions(equations, variables)
    if len(expected) != len(rust_tuples):
        return False, f"sympy tuples={expected}, rust tuples={rust_tuples}"
    unmatched = list(rust_tuples)
    for exp in expected:
        idx = next(
            (
                i
                for i, r in enumerate(unmatched)
                if all(
                    _equal(exp[v], r[v]) or _equal_numeric(exp[v], r[v])
                    for v in variables
                )
            ),
            None,
        )
        if idx is None:
            return False, f"sympy tuples={expected}, rust tuples={rust_tuples}"
        unmatched.pop(idx)
    return not unmatched, f"sympy tuples={expected}"


def _compare_nonlinear_no_solution(
    _case: dict[str, Any], equations: list[sp.Eq], variables: list[sp.Symbol]
) -> tuple[bool, str]:
    expected = _real_nonlinear_solutions(equations, variables)
    return not expected, f"sympy real tuples={expected}, rust=NoSolution"


def _compare_system(case: dict[str, Any], system: sp.Tuple) -> tuple[bool, str]:
    answer = case["answer"]
    variables = [_symbol(name) for name in case["vars"]]
    equations = _system_equations(system)
    kind = answer["kind"]
    if equations and all(not isinstance(item, sp.Equality) for item in equations):
        variable = variables[0] if variables else _symbol(answer.get("var", "x"))
        expected = sp.S.Reals
        for item in equations:
            expected = sp.Intersection(expected, _real_solution_set(item, variable))
        if kind == "no_solution":
            return expected == sp.S.EmptySet, f"sympy ineq system={expected}, rust=NoSolution"
        if kind == "intervals":
            rust_set = _interval_set(answer)
            return _set_equal(rust_set, expected), f"sympy ineq system={expected}, rust={rust_set}"
        raise OracleError(f"unknown inequality-system answer kind: {kind!r}")
    if kind == "tuples":
        return _compare_nonlinear_tuples(case, equations, variables)
    try:
        solution = sp.linsolve(equations, variables)
    except Exception:  # noqa: BLE001
        if kind == "no_solution":
            return _compare_nonlinear_no_solution(case, equations, variables)
        raise
    if kind == "no_solution":
        agree = solution == sp.S.EmptySet
        return agree, f"sympy linsolve={solution}, rust=NoSolution"
    if kind != "system":
        raise OracleError(f"unknown system answer kind: {kind!r}")
    assignments = {
        _symbol(name): _to_sympy(expr) for name, expr in answer["assignments"].items()
    }
    residuals = [
        _substitute(equation.lhs - equation.rhs, assignments) for equation in equations
    ]
    if any(residual != 0 for residual in residuals):
        return False, f"substituted residuals={residuals}"
    if not isinstance(solution, sp.FiniteSet) or len(solution) != 1:
        return False, f"sympy linsolve={solution}"
    expected = dict(zip(variables, solution.args[0]))
    for variable in variables:
        rust_value = assignments.get(variable, variable)
        if not _equal(rust_value, expected[variable]):
            return False, f"sympy={expected}, rust={assignments}"
    free = sorted(
        variable.name
        for variable, expression in expected.items()
        if sp.simplify(expression - variable) == 0
    )
    if free != sorted(answer["free_vars"]):
        return False, f"sympy free vars={free}, rust={answer['free_vars']}"
    return True, f"sympy linsolve={solution}"


def _compare_expression(case: dict[str, Any], problem: sp.Expr) -> tuple[bool, str]:
    answer = case["answer"]
    if answer["kind"] != "expr":
        raise OracleError(f"expression problem answered with {answer['kind']!r}")
    rust = _to_sympy(answer["expr"])
    expected = sp.simplify(problem)
    agree = _equal(rust, expected)
    return agree, f"sympy={expected}, rust={rust}"


def _equal_numeric(left: sp.Expr, right: sp.Expr, var: sp.Symbol | None = None) -> bool:
    if var is None:
        try:
            lv = complex(sp.N(left, 30))
            rv = complex(sp.N(right, 30))
            if abs(lv.imag) < 1e-12 and abs(rv.imag) < 1e-12:
                return abs(lv.real - rv.real) <= 1e-9 * (1.0 + abs(rv.real))
        except Exception:  # noqa: BLE001
            return False
        return False
    matched = 0
    for pt in (0.37, 0.73, 1.19, 1.63, 2.27, -0.41, -0.89):
        try:
            lv = complex(sp.N(left.subs(var, pt), 25))
            rv = complex(sp.N(right.subs(var, pt), 25))
            if abs(lv.imag) > 1e-9 or abs(rv.imag) > 1e-9:
                continue
            if abs(lv.real - rv.real) > 1e-7 * (1.0 + abs(rv.real)):
                return False
            matched += 1
        except Exception:  # noqa: BLE001
            continue
    return matched >= 3


def _strip_log_abs(expr: sp.Expr) -> sp.Expr:
    return expr.replace(
        lambda e: isinstance(e, sp.log) and len(e.args) == 1 and isinstance(e.args[0], sp.Abs),
        lambda e: sp.log(e.args[0].args[0]),
    )


def _compare_deriv(case: dict[str, Any], node: dict[str, Any]) -> tuple[bool, str]:
    answer = case["answer"]
    if answer["kind"] != "expr":
        raise OracleError(f"deriv answered with {answer['kind']!r}")
    body = _to_sympy(node["body"])
    var = _symbol(node["var"] or "x")
    order = int(node["order"])
    rust = _to_sympy(answer["expr"])
    if isinstance(body, sp.Equality) and order == 1:
        residual = body.lhs - body.rhs
        others = sorted(residual.free_symbols - {var}, key=lambda s: s.name)
        if len(others) != 1:
            return False, f"expected 1 dependent variable in {body}"
        dep = others[0]
        expected = sp.simplify(-sp.diff(residual, var) / sp.diff(residual, dep))
        agree = _equal(rust, expected)
        return agree, f"sympy implicit={expected}, rust={rust}"
    expected = sp.diff(body, var, order)
    agree = _equal(rust, expected) or _equal_numeric(rust, expected, var)
    return agree, f"sympy={expected}, rust={rust}"


def _compare_limit(case: dict[str, Any], node: dict[str, Any]) -> tuple[bool, str]:
    answer = case["answer"]
    body = _to_sympy(node["body"])
    var = _symbol(node["var"] or "x")
    point = _to_sympy(node["point"])
    direction = node.get("dir", "both")
    if direction == "right":
        expected = sp.limit(body, var, point, "+")
    elif direction == "left":
        expected = sp.limit(body, var, point, "-")
    elif point in (sp.oo, -sp.oo):
        expected = sp.limit(body, var, point)
    else:
        left = sp.limit(body, var, point, "-")
        right = sp.limit(body, var, point, "+")
        if left == right:
            expected = right
        else:
            expected = sp.nan
    return _match_limit_or_integral_value(expected, answer)


def _match_limit_or_integral_value(expected: Any, answer: dict[str, Any]) -> tuple[bool, str]:
    kind = answer["kind"]
    if kind == "diverges":
        div = answer["divergence"]
        if div == "pos_infinity":
            return expected == sp.oo, f"sympy={expected}, rust=+oo"
        if div == "neg_infinity":
            return expected == -sp.oo, f"sympy={expected}, rust=-oo"
        if div == "does_not_exist":
            is_dne = (
                expected is sp.nan
                or expected is sp.zoo
                or isinstance(expected, sp.AccumBounds)
                or isinstance(expected, sp.Limit)
            )
            return is_dne, f"sympy={expected}, rust=DNE"
        return False, f"sympy={expected}, rust={div}"
    if kind != "expr":
        raise OracleError(f"expected expr/diverges, got {kind!r}")
    rust = _to_sympy(answer["expr"])
    agree = _equal(rust, expected) or _equal_numeric(rust, expected)
    return agree, f"sympy={expected}, rust={rust}"


def _compare_integral(case: dict[str, Any], node: dict[str, Any]) -> tuple[bool, str]:
    answer = case["answer"]
    bounds = node.get("bounds")
    if bounds is None:
        if answer["kind"] != "antiderivative":
            raise OracleError(f"indefinite integral answered with {answer['kind']!r}")
        body = _to_sympy(node["body"])
        var = _symbol(node["var"] or answer["var"] or "x")
        rust = _to_sympy(answer["expr"])
        deriv = sp.diff(_strip_log_abs(rust), var)
        agree = _equal(deriv, body) or _equal_numeric(deriv, body, var)
        return agree, f"integrand={body}, d/dx(rust)={deriv}, rust={rust}"
    if "integral" in node["body"]:
        return _compare_iterated(case, node)
    body = _to_sympy(node["body"])
    var = _symbol(node["var"] or "x")
    lo = _to_sympy(bounds["lower"])
    hi = _to_sympy(bounds["upper"])
    if case.get("area_mode"):
        if lo.is_real and hi.is_real and _is_true(lo > hi):
            lo, hi = hi, lo
        expected = sp.integrate(sp.Abs(body), (var, lo, hi))
        if isinstance(expected, sp.Integral):
            expected = sp.N(expected, 20)
        ok, detail = _match_limit_or_integral_value(expected, answer)
        if ok:
            return ok, detail
        # SymPy 1.14.0 symbolic integrate(Abs(sin(x)), (x, 0, 3*pi)) returns 2 instead of 6;
        # verify against high-precision mpmath adaptive quadrature on |f(x)|.
        numeric_expected = sp.Integral(sp.Abs(body), (var, lo, hi)).evalf(20)
        ok_num, _ = _match_limit_or_integral_value(numeric_expected, answer)
        if ok_num:
            return True, f"sympy_quad={numeric_expected}, rust={answer['expr']}"
        return False, f"sympy={expected}, sympy_quad={numeric_expected}, rust={answer['expr']}"
    expected = sp.integrate(body, (var, lo, hi))
    if expected.has(sp.zoo, sp.nan):
        expected = sp.nan
    return _match_limit_or_integral_value(expected, answer)


def _compare_iterated(case: dict[str, Any], outer: dict[str, Any]) -> tuple[bool, str]:
    layers: list[dict[str, Any]] = [outer]
    current = outer
    while "integral" in current["body"]:
        current = current["body"]["integral"]
        layers.append(current)
    body = _to_sympy(current["body"])
    syms = sorted(body.free_symbols, key=lambda s: s.name)
    expected: Any = body
    for idx, layer in enumerate(reversed(layers)):
        var_name = layer.get("var")
        var = _symbol(var_name) if var_name else syms[len(syms) - 1 - idx]
        lo = _to_sympy(layer["bounds"]["lower"])
        hi = _to_sympy(layer["bounds"]["upper"])
        expected = sp.integrate(expected, (var, lo, hi))
    return _match_limit_or_integral_value(expected, case["answer"])


def _compare_eval_bar(case: dict[str, Any], node: dict[str, Any]) -> tuple[bool, str]:
    body = _to_sympy(node["body"])
    var = _symbol(node["var"] or "x")
    lo = _to_sympy(node["lower"])
    hi = _to_sympy(node["upper"])
    expected = sp.simplify(body.subs(var, hi) - body.subs(var, lo))
    return _match_limit_or_integral_value(expected, case["answer"])


def _evaluate(case: dict[str, Any]) -> dict[str, Any]:
    try:
        if case.get("m4"):
            import oracle_m4

            return oracle_m4.evaluate(case, sys.modules[__name__])
        problem = case["problem"]
        if "system" in problem:
            agree, detail = _compare_system(case, _to_sympy(problem))
        elif "rel" in problem:
            agree, detail = _compare_relation(case, _to_sympy(problem))
        elif "deriv" in problem:
            agree, detail = _compare_deriv(case, problem["deriv"])
        elif "limit" in problem:
            agree, detail = _compare_limit(case, problem["limit"])
        elif "integral" in problem:
            agree, detail = _compare_integral(case, problem["integral"])
        elif "eval_bar" in problem:
            agree, detail = _compare_eval_bar(case, problem["eval_bar"])
        else:
            agree, detail = _compare_expression(case, _to_sympy(problem))
    except Exception as error:  # noqa: BLE001 - report every oracle failure
        return {"id": case.get("id", "?"), "agree": False, "detail": str(error)}
    return {"id": case.get("id", "?"), "agree": agree, "detail": detail}


def main() -> int:
    request = json.load(sys.stdin)
    results = [_evaluate(case) for case in request["cases"]]
    agreed = sum(1 for result in results if result["agree"])
    report = {
        "sympy_version": sp.__version__,
        "case_count": len(results),
        "agree_count": agreed,
        "disagree_count": len(results) - agreed,
        "cases": results,
    }
    json.dump(report, sys.stdout)
    sys.stdout.write("\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
