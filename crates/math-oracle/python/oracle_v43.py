"""Exact real solution sets for the generated v4.3 families, from typed trees only."""

import json
import sys
from itertools import product

import sympy as s

from oracle import _endpoint, _symbol, _to_sympy
from oracle_v43_periodic import InvalidAnswer, canonical_angle, periodic, residues


x, y = _symbol("x"), _symbol("y")
pi = s.pi
turn = 2 * pi
window = s.Interval.Ropen(0, turn)


def _candidate(node, parameter=False):
    """Validate leaves and partial operations before an enclosing product can cancel them."""
    symbol_seen = None

    def visit(part, allow_symbol):
        nonlocal symbol_seen
        kind, value = next(iter(part.items()))
        dependent = 0
        if kind == "symbol":
            if not allow_symbol or value in ("x", "y") or not value.isidentifier():
                raise InvalidAnswer(f"unexpected symbol: {value}")
            if symbol_seen is not None and value != symbol_seen:
                raise InvalidAnswer("mixed parameters in a coordinate")
            symbol_seen = value
            return True
        elif kind in ("add", "mul"):
            if not value:
                raise InvalidAnswer("empty arithmetic node")
            dependent = sum(visit(child, allow_symbol) for child in value)
            if kind == "mul" and dependent > 1:
                raise InvalidAnswer("nonlinear parameter product")
        elif kind == "pow":
            exponent = value["exp"]
            if not ("int" in exponent or "rat" in exponent):
                raise InvalidAnswer("nonliteral exponent")
            if _to_sympy(exponent) not in (-1, 2, s.S.Half, -s.S.Half):
                raise InvalidAnswer("unsupported exponent")
            visit(value["base"], False)
        elif kind == "func":
            allowed = {"abs", "sqrt", "sin", "cos", "tan", "cot", "asin", "acos", "atan", "acot"}
            if value["kind"] not in allowed or len(value["args"]) != 1:
                raise InvalidAnswer(f"unsupported function: {value['kind']}")
            visit(value["args"][0], False)
        elif kind not in ("int", "rat") and (kind != "const" or value != "pi"):
            raise InvalidAnswer(f"unsupported candidate node: {kind}")
        if kind in ("pow", "func", "add", "mul"):
            result = _to_sympy(part)
            if any(max(int(q.p).bit_length(), int(q.q).bit_length()) > 4096 for q in result.atoms(s.Rational)):
                raise InvalidAnswer("intermediate rational exceeds 4096 bits")
            if result.is_real is not True or result.is_finite is not True:
                raise InvalidAnswer(f"undefined or nonreal subexpression: {result}")
        return dependent > 0

    visit(node, parameter)
    return _to_sympy(node)


def _angles(equation):
    roots = s.solveset(equation, x, domain=window)
    if not isinstance(roots, s.FiniteSet):
        raise ValueError(f"unresolved trigonometric equation: {roots}")
    return set(roots)


def _trig(problem):
    sin, cos = s.sin, s.cos
    for d, sign in [(4, -1), *((d, 1) for d in (3, 4, 5, 6, 8, 10))]:
        guard = sin(x + pi / d)
        factor = 1 + sign * 2 * cos(x)
        if problem == s.Eq(factor * s.sqrt(guard), 0):
            zeros = _angles(guard)
            return zeros | {t for t in _angles(factor) if guard.subs(x, t) >= 0}
    if problem == s.Eq(abs(sin(x)) / sin(x), 1 - cos(2 * x)):
        # The RHS is nonnegative, so only the strictly positive sine branch survives.
        return {t for t in _angles(cos(2 * x)) if sin(t) > 0}
    for k in (1, 2, 4, 6):
        if problem == s.Eq(abs(cos(x)) / cos(x), 1 - sin(k * x)):
            return {t for t in _angles(sin(k * x)) if cos(t) > 0}
    for k in range(1, 9):
        if problem == s.Eq(s.sqrt(1 + cos(k * x)), sin(k * x)):
            candidates = _angles(cos(k * x)) | _angles(cos(k * x) + 1)
            return {t for t in candidates if sin(k * t) >= 0}
    if problem == s.Eq(s.sqrt(1 - cos(2 * x)), sin(2 * x)):
        # Squaring gives cos(2x)^2 = cos(2x); restore the sign before lifting.
        candidates = _angles(cos(2 * x)) | _angles(cos(2 * x) - 1)
        return {t for t in candidates if sin(2 * t) >= 0}
    return _trig_substitution(problem)


def _trig_substitution(problem):
    sx, cx = s.sin(x), s.cos(x)
    if problem == s.Eq(abs(1 - cx) * sx / (1 - cx), 4 * sx**2 * cx):
        # Dividing by 1-cos(x) excludes 0 in the reference turn.
        return (_angles(sx) | _angles(2 * s.sin(2 * x) - 1)) - _angles(1 - cx)
    u = s.Symbol("u", real=True)
    if problem == s.Eq(s.log(3 * sx - cx, 2) + s.log(cx, 2), 0):
        # Positive cosine fixes the tangent branch: (3u-1)/(1+u²)=1.
        roots = s.solveset(3 * u - 1 - (1 + u**2), u, domain=s.S.Reals)
        return {s.Mod(s.atan(t), turn) for t in roots if 3 * t > 1}
    if problem == s.Eq(4**sx + 2 ** (5 - 2 * sx), 18):
        values = s.solveset(u**2 - 18 * u + 32, u, domain=s.Interval(s.S.One / 4, 4))
        return set().union(*(_angles(sx - s.simplify(s.log(t, 4))) for t in values))
    raise ValueError(f"unsupported equation: {problem}")


def _acot(problem):
    for k in range(2, 11):
        if problem == s.Eq(s.sin(k * (pi / 2 - s.atan(x))), 1):
            # k*t = pi/2 + 2*pi*j, with 0 < t < pi.
            angles = [(pi / 2 + turn * j) / k for j in range(k)]
            return {s.cot(t) for t in angles if 0 < t < pi}
    return None


def _inequality(problem):
    arg = 1 - 3 * x / 2
    if problem == (s.log(arg, 3) / s.log(2 * x, 9) >= 1):
        # A negative numerator requires a negative denominator, reversing the comparison.
        return s.reduce_inequalities([arg > 0, x > 0, 2 * x < 1, arg**2 <= 2 * x], x).as_set()
    if problem == (s.log(s.log(x - 2, 3), s.S.Half) >= 1):
        return s.reduce_inequalities([x - 2 > 1, (x - 2)**2 <= 3], x).as_set()
    for n in range(2, 13):
        a = n * (n + 1)
        inner = s.log(s.sqrt(a - x), x)
        if problem == (s.log(inner, x / a) > 0):
            # 0 < x < a forces 0 < inner < 1. For x < 1 the radical
            # exceeds 1, so only 1 < sqrt(a-x) < x with x > 1 is possible.
            conditions = [x > 1, a - x > 1, a - x < x**2]
            return s.reduce_inequalities(conditions, x).as_set()
    for b in range(3, 13):
        exponent = 2 * x**2 - (2 * b + 1) * x
        if problem == (abs(x - b) ** exponent > 1):
            # ln(base) has the sign of base^2 - 1 on the positive domain.
            positive = exponent * ((x - b) ** 2 - 1) > 0
            return s.reduce_inequalities([positive, s.Ne(x, b)], x).as_set()
    raise ValueError(f"unsupported inequality: {problem}")


def _system(problem):
    u, v = s.symbols("u v", real=True)
    sx, cy, ty = s.sin(x), s.cos(y), s.tan(y)
    for weight in (-1, *range(1, 9)):
        if problem == s.Tuple(s.Eq(sx + weight * ty, 0), s.Eq(sx**2 + ty**2, 1)):
            equations = [u + weight * v, u**2 + v**2 - 1]
            guarded = False
            break
    else:
        if problem != s.Tuple(s.Eq(s.sqrt(sx) * cy, 0), s.Eq(2 * sx**2 - s.cos(2 * y) - 2, 0)):
            raise ValueError(f"unsupported system: {problem}")
        # u = sin(x) >= 0, v = cos(y); square the first equation.
        equations = [u * v**2, 2 * u**2 - 2 * v**2 - 1]
        guarded = True
    pairs = set()
    for a, b in s.solve_poly_system(equations, u, v):
        if not (a.is_real and b.is_real and abs(a) <= 1):
            continue
        if guarded and (a < 0 or abs(b) > 1):
            continue
        xs = {s.asin(a), pi - s.asin(a)}
        ys = {s.acos(b), -s.acos(b)} if guarded else {s.atan(b)}
        pairs.update(product(xs, ys))
    return pairs, (turn, turn if guarded else pi)


def _axis(expr):
    """Split an affine coordinate into offset, integer parameter and stride."""
    symbols = expr.free_symbols
    if not symbols:
        return expr, None, 0
    if len(symbols) != 1 or symbols & {x, y}:
        raise InvalidAnswer(f"unsupported tuple coordinate: {expr}")
    param, = symbols
    offset = expr.subs(param, 0)
    stride = s.diff(expr, param)
    if stride.free_symbols or s.expand(expr - offset - stride * param) != 0:
        raise InvalidAnswer(f"non-affine tuple coordinate: {expr}")
    return offset, param, abs(stride)


def _compare_system(problem, answer):
    expected, periods = _system(s.Tuple(*problem[:2]))
    if answer["kind"] != "tuples":
        return f"expected tuple families, got {answer['kind']}"
    if sorted(answer["vars"]) != ["x", "y"]:
        return "wrong tuple variables"
    points = set()
    families = []
    bounds = tuple(problem[2:])
    if bounds and (
        bounds[:3] != (x >= 0, x < turn, y >= 0)
        or len(bounds) != 4
        or bounds[3] not in (y < 3*pi/2, y <= 3*pi/2, y <= 5*pi/2, y <= 4*pi)
    ):
        raise ValueError(f"unsupported box: {bounds}")
    for row in answer["tuples"]:
        if set(row) != {"x", "y"}:
            return "missing or extra tuple coordinate"
        a, k, dx = _axis(_candidate(row["x"], parameter=not bounds))
        b, m, dy = _axis(_candidate(row["y"], parameter=not bounds))
        if bounds:
            if k is not None or m is not None:
                return "unbounded tuple in finite box"
            point = canonical_angle(a), canonical_angle(b)
            if point in points:
                return "duplicate tuple in finite box"
            points.add(point)
        elif k is None or m is None or k == m:
            return f"missing independent periods in {(a, b)}: {k}, {m}"
        else:
            families.append(((a, b), (dx, dy)))
    if not bounds:
        return periodic(expected, periods, families)
    if periods != (turn, turn):
        raise ValueError("box requires two full-turn periods")
    cell = residues(expected, periods)
    lifts = range(int(s.floor(bounds[3].rhs / turn)) + 1)
    target = {(a, b + n * turn) for a, b in cell for n in lifts if bounds[3].subs(y, b + n * turn)}
    return "" if points == target else f"expected {sorted(map(str, target))}, got {sorted(map(str, points))}"


def _intervals_match(expected, intervals):
    """Compare the ordered components before a union can hide empty or redundant spans."""
    parts = expected.args if isinstance(expected, s.Union) else (expected,)
    if len(parts) != len(intervals):
        return False
    for span, item in zip(sorted(parts, key=lambda p: p.start), intervals):
        for side, endpoint, opened in (
            ("lower", span.start, span.left_open),
            ("upper", span.end, span.right_open),
        ):
            bound = item[side]
            value = _candidate(bound["expr"]) if bound["kind"] == "finite" else _endpoint(bound)
            if bound.get("inclusive", False) == bool(opened):
                return False
            if value != endpoint and s.simplify(value - endpoint) != 0:
                return False
    return True


def _compare(problem, answer, complete):
    kind = answer["kind"]
    if isinstance(problem, s.Tuple):
        result = _compare_system(problem, answer)
    elif isinstance(problem, (s.StrictGreaterThan, s.GreaterThan)):
        expected = _inequality(problem)
        if kind != "intervals" or answer["var"] != "x":
            return f"expected intervals for x, got {answer}"
        actual = answer["intervals"]
        result = "" if _intervals_match(expected, actual) else f"expected {expected}, got {actual}"
    elif (roots := _acot(problem)) is not None:
        if kind != "roots":
            return f"expected finite roots, got {kind}"
        # Finite trig answers enumerate values, not the analytic orders of the zeros.
        if any(item["multiplicity"] != 1 for item in answer["roots"]):
            return "finite trig roots must have unit multiplicity"
        actual = [_candidate(item["expr"]) for item in answer["roots"]]
        remaining = set(roots)
        for value in actual:
            match = next((r for r in remaining if s.simplify(value - r) == 0), None)
            if match is None:
                return f"unexpected or repeated root: {value}"
            remaining.remove(match)
        result = "" if not remaining else f"missing roots: {sorted(map(str, remaining))}"
    else:
        expected = {(t,) for t in _trig(problem)}
        if kind != "periodic" or answer["var"] != "x":
            return f"expected periodic families for x, got {answer}"
        families = []
        for family in answer["families"]:
            if family["param"] == "x" or not family["param"].isidentifier():
                return f"invalid integer parameter: {family['param']}"
            families.append(((_candidate(family["base"]),), (_candidate(family["period"]),)))
        result = periodic(expected, (turn,), families)
    return result or ("" if complete else "answer claims soundness only")


def main():
    if s.__version__ != "1.14.0":
        raise RuntimeError(f"SymPy 1.14.0 required, got {s.__version__}")
    results = []
    for case in json.load(sys.stdin):
        try:
            detail = _compare(_to_sympy(case["problem"]), case["answer"], case["complete"])
        except InvalidAnswer as exc:
            detail = str(exc)
        except Exception as exc:
            raise ValueError(f"{case['id']}: {exc}") from exc
        results.append({"id": case["id"], "agree": not detail, "detail": detail})
    json.dump({"sympy_version": s.__version__, "cases": results}, sys.stdout)


if __name__ == "__main__":
    main()
