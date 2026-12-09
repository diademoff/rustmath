"""Differential SymPy gap-finder evaluator for math-oracle.

Reads a JSON batch of generated problems (with Rust solve outcomes) from stdin:
- For Rust-solved cases: delegates to oracle._evaluate for exact symbolic agreement.
- For Rust-unsupported / verify-failed cases: independently solves in SymPy 1.14.0
  with a per-case timeout and reports whether a clean elementary closed-form exists.
"""

from __future__ import annotations

import json
import signal
import sys
from typing import Any

import sympy as sp

import oracle

_NON_ELEMENTARY_NAMES = frozenset({
    "Integral", "Derivative", "Limit", "Sum", "Product",
    "RootOf", "CRootOf", "ComplexRootOf", "ConditionSet",
    "LambertW", "erf", "erfc", "erfi", "Si", "Ci", "Shi", "Chi",
    "Ei", "li", "polylog", "hyper", "meijerg", "gamma",
    "lowergamma", "uppergamma", "fresnels", "fresnelc",
    "elliptic_e", "elliptic_f", "elliptic_k", "elliptic_pi",
    "zeta", "polygamma", "lerchphi", "harmonic", "AccumBounds",
})


class _CaseTimeout(BaseException):
    """Per-case SymPy evaluation timeout."""


def _alarm_handler(_signum: int, _frame: Any) -> None:
    raise _CaseTimeout("sympy timeout")


def _has_non_elementary(obj: Any) -> bool:
    if isinstance(obj, (list, tuple, set, frozenset)):
        return any(_has_non_elementary(x) for x in obj)
    if isinstance(obj, dict):
        return any(_has_non_elementary(v) for v in obj.values())
    if not isinstance(obj, sp.Basic):
        return False
    if obj.has(sp.nan, sp.zoo):
        return True
    for atom in sp.preorder_traversal(obj):
        if type(atom).__name__ in _NON_ELEMENTARY_NAMES:
            return True
    return False


def _short_str(obj: Any, limit: int = 140) -> str:
    text = str(obj)
    return text if len(text) <= limit else text[: limit - 3] + "..."


def _contains_key(node: Any, key: str) -> bool:
    if isinstance(node, dict):
        if key in node:
            return True
        return any(_contains_key(v, key) for v in node.values())
    if isinstance(node, list):
        return any(_contains_key(v, key) for v in node)
    return False


def _solve_integral_ode_in_sympy(node: dict[str, Any]) -> tuple[bool, str]:
    x = sp.Symbol("x", real=True)
    y_fn = sp.Function("y")
    y_of_x = y_fn(x)

    def to_ode_expr(item: dict[str, Any]) -> sp.Expr:
        if "int" in item:
            return sp.Integer(int(item["int"]))
        if "rat" in item:
            return sp.Rational(int(item["rat"]["num"]), int(item["rat"]["den"]))
        if "const" in item:
            return oracle._CONSTANTS[item["const"]]
        if "symbol" in item:
            return y_of_x if item["symbol"] == "y" else sp.Symbol(item["symbol"], real=True)
        if "pow" in item:
            return to_ode_expr(item["pow"]["base"]) ** to_ode_expr(item["pow"]["exp"])
        if "mul" in item:
            return sp.Mul(*[to_ode_expr(c) for c in item["mul"]])
        if "add" in item:
            return sp.Add(*[to_ode_expr(c) for c in item["add"]])
        if "func" in item:
            fn = oracle._function(item["func"])
            return fn.subs(oracle._symbol("y"), y_of_x)
        if "deriv" in item:
            order = int(item["deriv"]["order"])
            return sp.diff(y_of_x, x, order)
        if "integral" in item:
            integ = item["integral"]
            body = to_ode_expr(integ["body"])
            var = integ.get("var")
            if var == "y":
                return body * sp.diff(y_of_x, x)
            if var == "x":
                return body
            raise ValueError(f"unsupported integral var {var}")
        if "rel" in item:
            rel = item["rel"]
            return sp.Eq(to_ode_expr(rel["left"]), to_ode_expr(rel["right"]))
        raise ValueError(f"unsupported ODE node {item!r}")

    eq = to_ode_expr(node)
    sol = sp.dsolve(eq, y_of_x)
    if _has_non_elementary(sol):
        return False, f"non-elementary ODE solution: {_short_str(sol)}"
    return True, _short_str(sol)


def _solve_unsolved_in_sympy(case: dict[str, Any]) -> tuple[bool, str]:
    problem = case["problem"]
    allow_complex = bool(case.get("allow_complex", False))
    domain = sp.S.Complexes if allow_complex else sp.S.Reals
    method = case.get("method")

    if "deriv" in problem:
        d = problem["deriv"]
        body = oracle._to_sympy(d["body"])
        var = oracle._symbol(d.get("var") or "x")
        res = sp.simplify(sp.diff(body, var, int(d.get("order", 1))))
        if _has_non_elementary(res):
            return False, f"non-elementary deriv: {_short_str(res)}"
        return True, _short_str(res)

    if "limit" in problem:
        lim = problem["limit"]
        body = oracle._to_sympy(lim["body"])
        var = oracle._symbol(lim.get("var") or "x")
        point = oracle._to_sympy(lim["point"])
        direction = {"left": "-", "right": "+", "both": "+-"}.get(lim.get("dir", "both"), "+-")
        res = sp.limit(body, var, point, dir=direction)
        if _has_non_elementary(res):
            return False, f"non-elementary limit: {_short_str(res)}"
        return True, _short_str(res)

    if "integral" in problem:
        integ = problem["integral"]
        if "integral" in integ["body"]:
            return True, "iterated integral"
        body = oracle._to_sympy(integ["body"])
        var = oracle._symbol(integ.get("var") or "x")
        bounds = integ.get("bounds")
        if bounds is None:
            res = sp.integrate(body, var)
        else:
            lo = oracle._to_sympy(bounds["lower"])
            hi = oracle._to_sympy(bounds["upper"])
            integrand = sp.Abs(body) if case.get("area_mode") else body
            res = sp.integrate(integrand, (var, lo, hi))
        if _has_non_elementary(res):
            return False, f"non-elementary integral: {_short_str(res)}"
        return True, _short_str(res)

    if "sum" in problem:
        expr = oracle._to_sympy(problem)
        if expr.limits and expr.limits[0][2] == sp.oo:
            conv = expr.is_convergent()
            if conv in (True, False, sp.true, sp.false):
                return True, f"convergent={conv}"
        res = expr.doit()
        if _has_non_elementary(res):
            return False, f"non-elementary sum: {_short_str(res)}"
        return True, _short_str(res)

    if "system" in problem:
        if _contains_key(problem, "deriv") or _contains_key(problem, "integral"):
            deriv_eqs = sum(1 for item in problem["system"] if _contains_key(item, "deriv"))
            if deriv_eqs >= 2:
                return True, "linear 2x2 ODE system"
            return _solve_integral_ode_in_sympy(problem["system"][0])
        eqs = [oracle._to_sympy(item) for item in problem["system"]]
        var_names = case.get("vars") or ["x", "y"]
        syms = [oracle._symbol(name) for name in var_names]
        if eqs and all(not isinstance(item, sp.Equality) for item in eqs):
            res_set = sp.S.Reals
            for item in eqs:
                res_set = sp.Intersection(res_set, oracle._real_solution_set(item, syms[0]))
            if _has_non_elementary(res_set):
                return False, f"non-elementary ineq system: {_short_str(res_set)}"
            return True, _short_str(res_set)
        sol = sp.solve(eqs, syms, dict=True)
        if not sol:
            return True, "no_solution"
        if _has_non_elementary(sol):
            return False, f"non-elementary system: {_short_str(sol)}"
        return True, _short_str(sol)

    if "rel" in problem:
        if _contains_key(problem, "deriv") or _contains_key(problem, "integral"):
            return _solve_integral_ode_in_sympy(problem)
        rel_expr = oracle._to_sympy(problem)
        var = oracle._symbol(case.get("var") or "x")
        op = problem["rel"]["op"]
        if op == "=":
            sol = sp.solveset(rel_expr, var, domain=domain)
            if isinstance(sol, sp.ConditionSet):
                fallback = sp.solve(rel_expr, var)
                if not allow_complex:
                    fallback = [r for r in fallback if r.is_real is not False and not r.has(sp.I)]
                if _has_non_elementary(fallback):
                    return False, f"non-elementary roots: {_short_str(fallback)}"
                return True, _short_str(fallback)
            if _has_non_elementary(sol):
                return False, f"non-elementary eq: {_short_str(sol)}"
            return True, _short_str(sol)
        sol = sp.solveset(rel_expr, var, domain=sp.S.Reals)
        if _has_non_elementary(sol):
            return False, f"non-elementary ineq: {_short_str(sol)}"
        return True, _short_str(sol)

    if "func" in problem and problem["func"].get("kind") in {
        "lu", "qr", "nullspace", "colspace", "laplace", "ilaplace"
    }:
        return True, f"m4 {problem['func']['kind']} operation"
    expr = oracle._to_sympy(problem)
    if method == "matrix_inverse" and isinstance(expr, sp.MatrixBase):
        if expr.det() == 0:
            return False, "singular matrix"
        return True, _short_str(expr.inv())
    res = sp.simplify(expr)
    if _has_non_elementary(res):
        return False, f"non-elementary expr: {_short_str(res)}"
    return True, _short_str(res)


def _evaluate_one(case: dict[str, Any], timeout_sec: int) -> dict[str, Any]:
    cid = case.get("id", "?")
    rust_status = case.get("rust_status", "unsupported")
    signal.signal(signal.SIGALRM, _alarm_handler)
    signal.alarm(max(1, timeout_sec))
    try:
        if rust_status == "solved":
            res = oracle._evaluate(case)
            verdict = "agreed" if res.get("agree") else "disagree"
            return {
                "id": cid,
                "verdict": verdict,
                "sympy_solvable": True,
                "detail": res.get("detail", ""),
            }
        solvable, detail = _solve_unsolved_in_sympy(case)
        if rust_status == "verify_failed":
            verdict = "verify_fail"
        elif solvable:
            verdict = "solver_gap"
        else:
            verdict = "both_unsolved"
        return {
            "id": cid,
            "verdict": verdict,
            "sympy_solvable": solvable,
            "detail": detail,
        }
    except _CaseTimeout:
        return {
            "id": cid,
            "verdict": "sympy_timeout",
            "sympy_solvable": False,
            "detail": f"exceeded {timeout_sec}s timeout",
        }
    except Exception as error:  # noqa: BLE001 - isolate per-case failures
        verdict = "verify_fail" if rust_status == "verify_failed" else "both_unsolved"
        return {
            "id": cid,
            "verdict": verdict,
            "sympy_solvable": False,
            "detail": f"sympy error: {error}",
        }
    finally:
        signal.alarm(0)


def main() -> int:
    request = json.load(sys.stdin)
    timeout_sec = int(request.get("timeout_sec", 2))
    results = [_evaluate_one(case, timeout_sec) for case in request.get("cases", [])]
    report = {
        "sympy_version": sp.__version__,
        "case_count": len(results),
        "cases": results,
    }
    json.dump(report, sys.stdout)
    sys.stdout.write("\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
