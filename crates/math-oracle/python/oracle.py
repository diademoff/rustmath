"""Offline SymPy 1.14.0 differential oracle for the M1 corpus.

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

_CONSTANTS = {"pi": sp.pi, "e": sp.E, "i": sp.I}


def _to_sympy(node: dict[str, Any]) -> sp.Expr:
    if "int" in node:
        return sp.Integer(int(node["int"]))
    if "rat" in node:
        return sp.Rational(int(node["rat"]["num"]), int(node["rat"]["den"]))
    if "const" in node:
        return _CONSTANTS[node["const"]]
    if "symbol" in node:
        return sp.Symbol(node["symbol"])
    if "pow" in node:
        return _to_sympy(node["pow"]["base"]) ** _to_sympy(node["pow"]["exp"])
    if "mul" in node:
        return sp.Mul(*[_to_sympy(item) for item in node["mul"]])
    if "add" in node:
        return sp.Add(*[_to_sympy(item) for item in node["add"]])
    if "func" in node:
        kind = node["func"]["kind"]
        args = [_to_sympy(item) for item in node["func"]["args"]]
        if kind == "sqrt":
            return sp.sqrt(args[0])
        if kind == "abs":
            return sp.Abs(args[0])
    if "rel" in node:
        left = _to_sympy(node["rel"]["left"])
        right = _to_sympy(node["rel"]["right"])
        return sp.Eq(left, right)
    raise ValueError(f"unsupported expression node: {node!r}")


def _simplifies_to_zero(expr: sp.Expr) -> bool:
    return sp.simplify(expr) == 0


def _equal_roots(expected: sp.Expr, actual: sp.Expr) -> bool:
    return _simplifies_to_zero(expected - actual)


def _finite_equal(expected: sp.FiniteSet, actual: sp.FiniteSet) -> bool:
    unmatched = list(actual)
    for root in expected:
        found = next(
            (item for item in unmatched if _equal_roots(root, item)),
            None,
        )
        if found is None:
            return False
        unmatched.remove(found)
    return not unmatched


def _multiset_equal(
    expected: dict[sp.Expr, int], actual: list[tuple[sp.Expr, int]]
) -> bool:
    unmatched = list(actual)
    for root, multiplicity in expected.items():
        index = next(
            (
                position
                for position, (item, _) in enumerate(unmatched)
                if _equal_roots(root, item)
            ),
            None,
        )
        if index is None:
            return False
        if unmatched[index][1] != multiplicity:
            return False
        unmatched.pop(index)
    return not unmatched


def _compare_expression(case: dict[str, Any]) -> tuple[bool, str]:
    problem = _to_sympy(case["problem"])
    rust = _to_sympy(case["answer"]["expr"])
    expected = sp.simplify(problem)
    if _simplifies_to_zero(rust - expected):
        return True, "simplify(rust - sympy) == 0"
    return False, f"rust={rust}, sympy={expected}"


def _compare_equation(case: dict[str, Any]) -> tuple[bool, str]:
    problem = _to_sympy(case["problem"])
    variable = sp.Symbol(case["var"])
    expected = sp.solveset(problem, variable, domain=sp.S.Reals)
    answer = case["answer"]
    kind = answer["kind"]
    if kind == "no_solution":
        return (expected is sp.S.EmptySet, f"rust=NoSolution, sympy={expected}")
    if kind == "identity":
        return (expected == sp.S.Reals, f"rust=Identity, sympy={expected}")
    if kind != "roots":
        return False, f"unknown answer kind: {kind!r}"
    actual = [
        (_to_sympy(root["expr"]), int(root["multiplicity"]))
        for root in answer["roots"]
    ]
    if not isinstance(expected, sp.FiniteSet):
        return False, f"rust={actual}, sympy={expected}"
    polynomial = sp.Poly(problem.lhs - problem.rhs, variable)
    multiplicities = sp.roots(polynomial)
    if multiplicities:
        agree = _multiset_equal(multiplicities, actual)
        detail = f"sympy roots={multiplicities}, rust roots={actual}"
    else:
        agree = _finite_equal(expected, sp.FiniteSet(*[root for root, _ in actual]))
        detail = f"sympy roots={expected}, rust roots={actual}"
    return agree, detail


def _evaluate(case: dict[str, Any]) -> dict[str, Any]:
    try:
        problem = case["problem"]
        if "rel" in problem:
            agree, detail = _compare_equation(case)
        else:
            agree, detail = _compare_expression(case)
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
    return 0 if agreed == len(results) else 1


if __name__ == "__main__":
    raise SystemExit(main())
