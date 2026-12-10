"""SymPy 1.14.0 symbolic comparators for the M4 differential oracle.

The module is imported lazily by `oracle.py` and receives the core oracle module
so it can reuse the wire decoders and equality helpers.
"""

from __future__ import annotations

import os
import traceback
from typing import Any

import sympy as sp

_TOLERANCE = 5e-3


def evaluate(case: dict[str, Any], core: Any) -> dict[str, Any]:
    """Compares one M4 case and returns the oracle result dictionary."""
    agree = False
    detail = "not evaluated"
    try:
        answer = case.get("answer") or {}
        handlers = {
            "expr": _compare_expr,
            "roots": _compare_roots,
            "complex": _compare_complex,
            "series": _compare_series,
            "eigen": _compare_eigen,
            "conic": _compare_conic,
            "function_analysis": _compare_function_analysis,
            "ode": _compare_ode,
            "system": _compare_ode_system,
        }
        handler = handlers.get(answer.get("kind"))
        if handler is None:
            agree, detail = False, f"unknown M4 answer kind {answer.get('kind')!r}"
        else:
            agree, detail = handler(case, core)
    except Exception as error:  # noqa: BLE001 - report every oracle failure
        detail = f"{type(error).__name__}: {error}"
        if os.environ.get("M4_ORACLE_DEBUG"):
            detail = traceback.format_exc()
    return {"id": case.get("id", "?"), "agree": agree, "detail": detail}


def _relation_polynomial(core: Any, node: dict[str, Any]) -> sp.Expr:
    relation = node["rel"]
    return core._to_sympy(relation["left"]) - core._to_sympy(relation["right"])


def _as_vector(value: Any) -> list[sp.Expr]:
    if isinstance(value, sp.MatrixBase):
        if value.rows == 1:
            return list(value.row(0))
        if value.cols == 1:
            return list(value.col(0))
    return list(value) if isinstance(value, (list, tuple)) else [value]


def _vector_expected(node: dict[str, Any], core: Any) -> sp.Expr:
    if "mul" in node:
        left, right = (core._to_sympy(item) for item in node["mul"])
        a, b = _as_vector(left), _as_vector(right)
        if len(a) == 3 and len(b) == 3:
            return sp.Matrix([a[1] * b[2] - a[2] * b[1],
                              a[2] * b[0] - a[0] * b[2],
                              a[0] * b[1] - a[1] * b[0]])
        return sum(a[i] * b[i] for i in range(len(a)))
    if "func" in node and node["func"]["kind"] == "abs":
        vector = _as_vector(core._to_sympy(node["func"]["args"][0]))
        return sp.sqrt(sum(item * item for item in vector))
    return core._to_sympy(node)


def _compare_expr(case: dict[str, Any], core: Any) -> tuple[bool, str]:
    method = case.get("method", "")
    problem_node = case["problem"]
    if method in ("matrix_lu", "matrix_qr", "matrix_subspace"):
        return _compare_matrix_decomp(method, problem_node, case["answer"]["expr"], core)
    rust = core._to_sympy(case["answer"]["expr"])
    if method == "laplace_transform":
        return _compare_laplace(problem_node, rust, core, direct=True)
    if method == "inverse_laplace":
        return _compare_laplace(problem_node, rust, core, direct=False)
    if method == "vector_ops":
        expected = _vector_expected(problem_node, core)
    elif method == "matrix_arith" and "mul" in problem_node:
        factors = [core._to_sympy(item) for item in problem_node["mul"]]
        expected = factors[0]
        for factor in factors[1:]:
            expected = expected * factor
    else:
        problem = core._to_sympy(problem_node)
        if method == "matrix_inverse":
            expected = problem if "pow" in problem_node else problem.inv()
        elif method == "matrix_det":
            expected = problem.det() if isinstance(problem, sp.MatrixBase) else problem
        elif method == "matrix_rank":
            expected = sp.Integer(problem.rank())
        elif method == "binomial_expansion":
            expected = sp.expand(problem)
        elif method == "sum_finite":
            expected = sp.summation(problem.function, *problem.limits)
        else:
            expected = sp.simplify(problem)
    agree = core._equal(rust, expected)
    return agree, f"sympy={expected}, rust={rust}"


def _compare_roots(case: dict[str, Any], core: Any) -> tuple[bool, str]:
    polynomial = _relation_polynomial(core, case["problem"])
    variable = core._symbol(case["var"])
    try:
        roots = sp.roots(sp.Poly(polynomial, variable))
    except (sp.PolynomialError, NotImplementedError):
        roots = dict.fromkeys(sp.solve(polynomial, variable), 1)
    if case.get("base_set") != "complex":
        roots = {root: mult for root, mult in roots.items() if root.is_real is True}
    actual = [
        (core._to_sympy(item["expr"]), int(item["multiplicity"]))
        for item in case["answer"]["roots"]
    ]
    agree = core._multiset_equal(roots, actual)
    return agree, f"sympy roots={roots}, rust roots={actual}"


def _compare_complex(case: dict[str, Any], core: Any) -> tuple[bool, str]:
    answer = case["answer"]
    value = core._to_sympy(case["problem"])
    expected = {
        "rectangular": value,
        "modulus": sp.Abs(value),
        "argument": sp.arg(value),
        "polar": value,
        "exponential": value,
    }
    for field, target in expected.items():
        rust = core._to_sympy(answer[field])
        if not core._equal(rust, target):
            return False, f"field {field}: sympy={target}, rust={rust}"
    return True, "polar certificate matches"


def _series_term(node: dict[str, Any], core: Any) -> tuple[sp.Expr, sp.Symbol, sp.Expr, sp.Expr]:
    return (
        core._to_sympy(node["body"]),
        core._symbol(node["var"]),
        core._to_sympy(node["lower"]),
        core._to_sympy(node["upper"]),
    )


def _expected_verdict(core: Any, body: sp.Expr, var: sp.Symbol, lower: sp.Expr) -> str | None:
    if body.has(sp.factorial):
        try:
            ratio_expr = sp.combsimp(body.subs(var, var + 1) / body)
            lim = sp.limit(sp.Abs(ratio_expr), var, sp.oo)
            if core._is_true(sp.Lt(lim, 1)):
                return "converges_absolutely"
            if lim is sp.oo or core._is_true(sp.Gt(lim, 1)):
                return "diverges"
        except Exception:
            pass
    series = sp.Sum(body, (var, lower, sp.oo))
    converges = series.is_convergent()
    if not core._is_true(converges):
        return "diverges" if converges is sp.false else None
    try:
        absolute = sp.Sum(sp.Abs(body), (var, lower, sp.oo)).is_convergent()
    except NotImplementedError:
        tail_sign = sp.limit(sp.sign(body), var, sp.oo)
        absolute = sp.true if tail_sign in (sp.Integer(1), sp.Integer(-1)) else None
    if core._is_true(absolute):
        return "converges_absolutely"
    if absolute is sp.false:
        return "converges_conditionally"
    return None


def _radius_and_ends(
    body: sp.Expr, var: sp.Symbol, lower: sp.Expr
) -> tuple[sp.Expr, sp.Expr] | None:
    names = body.free_symbols - {var}
    if len(names) != 1:
        return None
    center_var = next(iter(names))
    powers = [item for item in body.atoms(sp.Pow)
              if item.exp == var and center_var in item.base.free_symbols]
    if len(powers) != 1:
        return None
    base = powers[0].base
    center = sp.solve(sp.Eq(base, 0), center_var)
    if len(center) != 1:
        return None
    coefficient = sp.simplify(body.subs(center_var, center[0] + 1))
    ratio = sp.limit(sp.Abs(coefficient.subs(var, var + 1) / coefficient), var, sp.oo)
    if ratio in (sp.oo, -sp.oo):
        return None
    radius = sp.oo if ratio == 0 else sp.simplify(1 / ratio)
    return center[0], radius


def _bound_value(bound: dict[str, Any], core: Any) -> tuple[sp.Expr, bool]:
    if bound["kind"] == "neg_inf":
        return -sp.oo, False
    if bound["kind"] == "pos_inf":
        return sp.oo, False
    return core._to_sympy(bound["expr"]), bool(bound.get("inclusive", False))


def _compare_series(case: dict[str, Any], core: Any) -> tuple[bool, str]:
    answer = case["answer"]
    body, var, lower, upper = _series_term(case["problem"]["sum"], core)
    if upper != sp.oo:
        return False, "series comparator expects an infinite sum"
    if not (body.free_symbols - {var}):
        # A fixed-x power series is not a numeric sum; its radius is checked below.
        verdict = _expected_verdict(core, body, var, lower)
        if verdict is None:
            return False, "SymPy could not decide convergence"
        if verdict != answer["verdict"]:
            return False, f"sympy verdict={verdict}, rust={answer['verdict']}"
    if answer.get("sum") is not None:
        expected = sp.summation(body, (var, lower, sp.oo))
        rust_sum = core._to_sympy(answer["sum"])
        if not core._equal(rust_sum, expected):
            return False, f"sum sympy={expected}, rust={rust_sum}"
    if answer.get("radius") is not None:
        derived = _radius_and_ends(body, var, lower)
        if derived is None:
            return False, "SymPy could not derive a power radius"
        center, radius = derived
        rust_radius = core._to_sympy(answer["radius"])
        if not core._equal(rust_radius, radius):
            return False, f"radius sympy={radius}, rust={rust_radius}"
        interval = answer.get("interval")
        if interval is None:
            return False, "power series answer is missing its interval"
        for side, offset in (("lower", -radius), ("upper", radius)):
            rust_value, inclusive = _bound_value(interval[side], core)
            expected_value = sp.simplify(center + offset)
            if not core._equal(rust_value, expected_value):
                return False, f"{side} sympy={expected_value}, rust={rust_value}"
            endpoint_term = body.subs(next(iter(body.free_symbols - {var})), expected_value)
            converges = sp.Sum(endpoint_term, (var, lower, sp.oo)).is_convergent()
            if core._is_true(converges) != inclusive:
                return False, f"{side} endpoint convergence mismatch"
    return True, "series verdict/sum/radius match"


def _compare_eigen(case: dict[str, Any], core: Any) -> tuple[bool, str]:
    answer = case["answer"]
    matrix = core._to_sympy(case["problem"])
    lam = sp.Symbol("lambda")
    char_poly = sp.expand(matrix.charpoly(lam).as_expr())
    rust_char = sp.expand(
        core._to_sympy(answer["char_poly"]).subs(core._symbol("lambda"), lam)
    )
    if not core._equal(rust_char, char_poly):
        return False, f"char poly sympy={char_poly}, rust={rust_char}"
    expected = sp.roots(sp.Poly(char_poly, lam))
    actual = [
        (core._to_sympy(pair["eigenvalue"]), int(pair["multiplicity"]))
        for pair in answer["pairs"]
    ]
    if not core._multiset_equal(expected, actual):
        return False, f"eigenvalues sympy={expected}, rust={actual}"
    for pair in answer["pairs"]:
        value = core._to_sympy(pair["eigenvalue"])
        for raw in pair["eigenvectors"]:
            vector = sp.Matrix([core._to_sympy(item) for item in raw])
            if vector.is_zero_matrix:
                return False, "zero eigenvector"
            residual = matrix * vector - value * vector
            if any(sp.simplify(item) != 0 for item in residual):
                return False, f"eigenpair residual {residual}"
    return True, f"eigenvalues={expected}"


def _conic_coefficients(core: Any, node: dict[str, Any]) -> tuple[Any, ...]:
    polynomial = sp.expand(_relation_polynomial(core, node))
    names = sorted(polynomial.free_symbols, key=lambda item: item.name)
    if len(names) != 2:
        raise ValueError("conic needs two variables")
    x, y = names
    poly = sp.Poly(polynomial, x, y)
    return (
        x,
        y,
        poly.coeff_monomial(x ** 2),
        poly.coeff_monomial(x * y),
        poly.coeff_monomial(y ** 2),
        poly.coeff_monomial(x),
        poly.coeff_monomial(y),
        poly.coeff_monomial(1),
    )


def _conic_kind(A: sp.Expr, B: sp.Expr, C: sp.Expr, Delta: sp.Expr) -> str:
    delta = sp.simplify(B ** 2 - 4 * A * C)
    if Delta != 0:
        if delta < 0:
            if sp.simplify(A * Delta) < 0:
                return "circle" if sp.simplify(A - C) == 0 and B == 0 else "ellipse"
            return "degenerate_empty"
        if delta == 0:
            return "parabola"
        return "hyperbola"
    if delta < 0:
        return "degenerate_point"
    return "degenerate_lines"


def _unit(vector: sp.Matrix) -> sp.Matrix:
    return sp.simplify(vector / vector.norm())


def _match_line(core: Any, rust_relation: dict[str, Any], target: sp.Expr) -> bool:
    rust = sp.expand(_relation_polynomial(core, rust_relation))
    quotient = sp.simplify(rust / target)
    return quotient != 0 and not quotient.free_symbols


def _line_coefficients(core: Any, rust_relation: dict[str, Any], x: sp.Symbol, y: sp.Symbol):
    expression = sp.expand(_relation_polynomial(core, rust_relation))
    return sp.Poly(expression, x, y)


def _points_equal(core: Any, expected: list[tuple[sp.Expr, sp.Expr]],
                  actual: list[dict[str, Any]]) -> bool:
    unmatched = [(core._to_sympy(item["x"]), core._to_sympy(item["y"])) for item in actual]
    for ex, ey in expected:
        index = next(
            (i for i, (ax, ay) in enumerate(unmatched)
             if core._equal(ax, ex) and core._equal(ay, ey)),
            None,
        )
        if index is None:
            return False
        unmatched.pop(index)
    return not unmatched


def _central_properties(core: Any, answer: dict[str, Any], center: sp.Matrix,
                        lam1: sp.Expr, lam2: sp.Expr, u1: sp.Matrix, u2: sp.Matrix,
                        k: sp.Expr, kind: str) -> tuple[bool, str]:
    scale = 1 if k > 0 else -1
    l1, l2 = sp.simplify(scale * lam1), sp.simplify(scale * lam2)
    kk = sp.simplify(scale * k)
    if kind == "hyperbola":
        if l1 > 0:
            positive, pvec, negative, nvec = l1, u1, l2, u2
        else:
            positive, pvec, negative, nvec = l2, u2, l1, u1
        a2 = sp.simplify(kk / positive)
        b2 = sp.simplify(-kk / negative)
        a, b = sp.sqrt(a2), sp.sqrt(b2)
        c = sp.sqrt(sp.simplify(a2 + b2))
        vertices = []
        for sign in (1, -1):
            point = center + sign * a * pvec
            vertices.append((point[0], point[1]))
        foci = []
        for sign in (1, -1):
            point = center + sign * c * pvec
            foci.append((point[0], point[1]))
        eccentricity = sp.simplify(c / a)
    else:
        a2, b2 = sp.simplify(kk / l1), sp.simplify(kk / l2)
        if a2 >= b2:
            major, major_vec, minor, minor_vec = a2, u1, b2, u2
        else:
            major, major_vec, minor, minor_vec = b2, u2, a2, u1
        a, b = sp.sqrt(major), sp.sqrt(minor)
        c = sp.sqrt(sp.simplify(major - minor))
        vertices = []
        for vec, axis in ((major_vec, a), (minor_vec, b)):
            for sign in (1, -1):
                point = center + sign * axis * vec
                vertices.append((point[0], point[1]))
        foci = []
    if kind != "hyperbola":
        for sign in (1, -1):
            point = center + sign * c * major_vec
            foci.append((point[0], point[1]))
        if kind == "circle":
            foci = [(center[0], center[1])]
            eccentricity = sp.Integer(0)
        else:
            eccentricity = sp.simplify(c / a)
    expected_vertices = vertices
    expected_foci = foci
    if not _points_equal(core, expected_vertices, answer["vertices"]):
        return False, f"vertices sympy={expected_vertices}, rust={answer['vertices']}"
    if not _points_equal(core, expected_foci, answer["foci"]):
        return False, f"foci sympy={expected_foci}, rust={answer['foci']}"
    rust_e = answer.get("eccentricity")
    if rust_e is None or not core._equal(core._to_sympy(rust_e), eccentricity):
        return False, f"eccentricity sympy={eccentricity}, rust={rust_e}"
    if kind == "hyperbola":
        directions = [pvec + (b / a) * nvec, pvec - (b / a) * nvec]
        lines = []
        for direction in directions:
            lines.append(sp.expand(direction[1] * (core._symbol("x") - center[0])
                                   - direction[0] * (core._symbol("y") - center[1])))
        for rust_line in answer["asymptotes"]:
            if not any(_match_line(core, rust_line, line) for line in lines):
                return False, f"asymptote mismatch {rust_line}"
        if len(answer["asymptotes"]) != 2:
            return False, "hyperbola needs two asymptotes"
        directrix_distance = sp.simplify(a2 / c)
        normal = pvec
    else:
        directrix_distance = sp.simplify(major / c) if c != 0 else None
        normal = major_vec
    if directrix_distance is not None:
        for rust_line in answer["directrices"]:
            matched = False
            for sign in (1, -1):
                target = sp.expand(normal[0] * (core._symbol("x") - (center + sign * directrix_distance * normal)[0])
                                   + normal[1] * (core._symbol("y") - (center + sign * directrix_distance * normal)[1]))
                if _match_line(core, rust_line, target):
                    matched = True
                    break
            if not matched:
                return False, f"directrix mismatch {rust_line}"
    return True, f"conic {kind} properties match"


def _parabola_properties(core: Any, answer: dict[str, Any], lam: sp.Expr, u: sp.Matrix,
                         w: sp.Matrix, lu: sp.Expr, lw: sp.Expr, f0: sp.Expr):
    x, y = core._symbol("x"), core._symbol("y")
    u0 = sp.simplify(-lu / (2 * lam))
    fshift = sp.simplify(f0 - lu ** 2 / (4 * lam))
    if lw == 0:
        return False, "degenerate parabola"
    w0 = sp.simplify(-fshift / lw)
    vertex = u0 * u + w0 * w
    p = sp.simplify(-lw / (4 * lam))
    focus = vertex + p * w
    directrix_point = vertex - p * w
    if not _points_equal(core, [(vertex[0], vertex[1])], answer["vertices"]):
        return False, "parabola vertex mismatch"
    if not _points_equal(core, [(focus[0], focus[1])], answer["foci"]):
        return False, "parabola focus mismatch"
    target = sp.expand(w[0] * (x - directrix_point[0]) + w[1] * (y - directrix_point[1]))
    if not any(_match_line(core, line, target) for line in answer["directrices"]):
        return False, "parabola directrix mismatch"
    if not core._equal(core._to_sympy(answer["eccentricity"]), sp.Integer(1)):
        return False, "parabola eccentricity"
    return True, "parabola properties match"


def _circle_properties(core: Any, answer: dict[str, Any], center: sp.Matrix,
                       lam: sp.Expr, k: sp.Expr) -> tuple[bool, str]:
    radius = sp.sqrt(sp.simplify(k / lam))
    expected_vertices = []
    for axis in (sp.Matrix([1, 0]), sp.Matrix([0, 1])):
        for sign in (1, -1):
            point = center + sign * radius * axis
            expected_vertices.append((point[0], point[1]))
    if not _points_equal(core, expected_vertices, answer["vertices"]):
        return False, f"circle vertices sympy={expected_vertices}"
    expected_foci = [(center[0], center[1])]
    if not _points_equal(core, expected_foci, answer["foci"]):
        return False, "circle focus mismatch"
    if not core._equal(core._to_sympy(answer["eccentricity"]), sp.Integer(0)):
        return False, "circle eccentricity"
    return True, "circle properties match"


def _compare_conic(case: dict[str, Any], core: Any) -> tuple[bool, str]:
    answer = case["answer"]
    x, y, A, B, C, D, E, F = _conic_coefficients(core, case["problem"])
    half = sp.Rational(1, 2)
    matrix = sp.Matrix([[A, B * half, D * half], [B * half, C, E * half],
                        [D * half, E * half, F]])
    Delta = sp.simplify(matrix.det())
    kind = _conic_kind(A, B, C, Delta)
    if kind != answer["conic_kind"]:
        return False, f"kind sympy={kind}, rust={answer['conic_kind']}"
    if kind.startswith("degenerate"):
        return True, f"degenerate {kind}"
    Q = sp.Matrix([[A, B * half], [B * half, C]])
    linear = sp.Matrix([D, E])
    det_q = sp.simplify(Q.det())
    rotation = answer.get("rotation")
    if rotation is None:
        if B != 0:
            return False, "missing rotation"
    else:
        cosine = core._to_sympy(rotation["cos"])
        sine = core._to_sympy(rotation["sin"])
        vector = sp.Matrix([cosine, sine])
        if not core._equal(sp.simplify(vector.dot(vector)), sp.Integer(1)):
            return False, "rotation is not a unit vector"
        image = Q * vector
        cross = sp.simplify(image[0] * sine - image[1] * cosine)
        if cross != 0:
            return False, "rotation is not an eigenvector"
    if det_q == 0:
        eigen = Q.eigenvects()
        nonzero = [item for item in eigen if sp.simplify(item[0]) != 0]
        zero = [item for item in eigen if sp.simplify(item[0]) == 0]
        if len(nonzero) != 1 or len(zero) != 1:
            return False, "parabola eigenstructure"
        lam = sp.simplify(nonzero[0][0])
        u = _unit(nonzero[0][2][0])
        w = _unit(zero[0][2][0])
        return _parabola_properties(
            core, answer, lam, u, w,
            sp.simplify(linear.dot(u)), sp.simplify(linear.dot(w)), F,
        )
    center = sp.simplify(-Q.inv() * linear / 2)
    k = sp.simplify((center.T * Q * center)[0] - F)
    if answer.get("center") is None:
        return False, "missing center"
    center_actual = (core._to_sympy(answer["center"]["x"]),
                     core._to_sympy(answer["center"]["y"]))
    if not core._equal(center_actual[0], center[0]) or not core._equal(center_actual[1], center[1]):
        return False, f"center sympy={center}, rust={center_actual}"
    if kind == "circle":
        return _circle_properties(core, answer, center, sp.simplify(A), k)
    eigen = Q.eigenvects()
    if len(eigen) != 2:
        return False, "central conic eigenstructure"
    lam1, u1 = sp.simplify(eigen[0][0]), _unit(eigen[0][2][0])
    lam2, u2 = sp.simplify(eigen[1][0]), _unit(eigen[1][2][0])
    return _central_properties(core, answer, center, lam1, lam2, u1, u2, k, kind)


def _domain_from_answer(core: Any, answer: dict[str, Any], var: sp.Symbol) -> sp.Set:
    result: sp.Set = sp.S.Reals
    relations = {
        "eq": sp.Eq, "ne": sp.Ne, "lt": sp.Lt, "le": sp.Le, "gt": sp.Gt, "ge": sp.Ge,
    }
    for constraint in answer["domain"].get("constraints", []):
        expression = core._to_sympy(constraint["expr"])
        op = constraint["op"]
        if op == "ne":
            zeros = sp.solveset(sp.Eq(expression, 0), var, domain=sp.S.Reals)
            result = sp.Complement(result, zeros)
        else:
            result = sp.Intersection(
                result, core._real_solution_set(relations[op](expression, 0), var)
            )
    return result


def _finite(values: sp.Set) -> list[sp.Expr]:
    return list(values) if isinstance(values, sp.FiniteSet) else []


def _parity(core: Any, function: sp.Expr, var: sp.Symbol) -> str:
    reflected = function.subs(var, -var)
    if core._equal(sp.simplify(reflected), function):
        return "even"
    if core._equal(sp.simplify(reflected), -function):
        return "odd"
    return "neither"


def _expected_asymptotes(core: Any, function: sp.Expr, var: sp.Symbol) -> list[tuple[str, sp.Expr]]:
    x = var
    y = core._symbol("y")
    output: list[tuple[str, sp.Expr]] = []
    numerator, denominator = sp.fraction(sp.together(function))
    poles = set()
    if denominator.free_symbols:
        poles.update(_finite(sp.solveset(sp.Eq(denominator, 0), var, domain=sp.S.Reals)))
    for sub in function.atoms(sp.log):
        argument = sub.args[0]
        if var in argument.free_symbols:
            poles.update(_finite(sp.solveset(sp.Eq(argument, 0), var, domain=sp.S.Reals)))
    for pole in poles:
        if pole.is_real is True and sp.limit(function, var, pole) in (sp.oo, -sp.oo):
            output.append(("vertical", sp.expand(x - pole)))
    horizontal = sp.limit(function, var, sp.oo)
    if horizontal.is_finite:
        output.append(("horizontal", sp.expand(y - horizontal)))
    slope = sp.limit(function / x, var, sp.oo)
    if slope.is_finite and slope != 0:
        intercept = sp.limit(function - slope * x, var, sp.oo)
        if intercept.is_finite:
            output.append(("oblique", sp.expand(y - slope * x - intercept)))
    return output


def _normalize_expr(expression: sp.Expr, x: sp.Symbol, y: sp.Symbol) -> list[sp.Expr]:
    expression = sp.expand(expression)
    coefficients = [sp.simplify(expression.coeff(term)) for term in (x, y, 1)]
    first = next((item for item in coefficients if item != 0), sp.Integer(1))
    return [sp.simplify(item / first) for item in coefficients]


def _normalized_line(core: Any, relation: dict[str, Any], x: sp.Symbol, y: sp.Symbol) -> list[sp.Expr]:
    return _normalize_expr(_relation_polynomial(core, relation), x, y)


def _stationary(expression: sp.Expr, var: sp.Symbol, domain: sp.Set) -> list[sp.Expr]:
    numerator, _denominator = sp.fraction(sp.together(expression))
    roots = sp.Intersection(
        sp.solveset(sp.Eq(numerator, 0), var, domain=sp.S.Reals), domain
    )
    return [item for item in _finite(roots) if item.is_real is True]


def _inflection_candidates(expression: sp.Expr, var: sp.Symbol, domain: sp.Set) -> list[sp.Expr]:
    numerator, _denominator = sp.fraction(sp.together(expression))
    try:
        roots = sp.roots(sp.Poly(numerator, var))
    except (sp.PolynomialError, NotImplementedError):
        return _stationary(expression, var, domain)
    return [
        root for root, multiplicity in roots.items()
        if multiplicity % 2 == 1 and root.is_real is True and domain.contains(root) is sp.true
    ]


def _extremum_kind(function: sp.Expr, var: sp.Symbol, point: sp.Expr) -> str | None:
    for order in range(2, 7):
        value = sp.simplify(sp.diff(function, var, order).subs(var, point))
        if value == 0:
            continue
        if order % 2 == 1:
            return None
        return "local_min" if value.is_positive else "local_max"
    return None


def _compare_function_analysis(case: dict[str, Any], core: Any) -> tuple[bool, str]:
    answer = case["answer"]
    function = core._to_sympy(case["problem"])
    var = core._symbol(answer["var"])
    if isinstance(function, sp.Eq):
        lhs, rhs = function.lhs, function.rhs
        if isinstance(lhs, sp.Symbol) and lhs != var:
            function = rhs
        elif isinstance(rhs, sp.Symbol) and rhs != var:
            function = lhs
        else:
            return False, "function relation is not y = f(x)"
    expected_domain = core._wire_domain(case["problem"], var)
    rust_domain = _domain_from_answer(core, answer, var)
    if not core._set_equal(rust_domain, expected_domain):
        return False, f"domain sympy={expected_domain}, rust={rust_domain}"
    intercepts = sp.Intersection(sp.solveset(sp.Eq(function, 0), var, domain=sp.S.Reals), expected_domain)
    expected_x = [item for item in _finite(intercepts) if item.is_real is True]
    actual_x = [core._to_sympy(item) for item in answer["x_intercepts"]]
    if not core._multiset_equal(dict.fromkeys(expected_x, 1), [(item, 1) for item in actual_x]):
        return False, f"x-intercepts sympy={expected_x}, rust={actual_x}"
    if expected_domain.contains(sp.Integer(0)) is sp.true:
        expected_y = sp.simplify(function.subs(var, 0))
        actual_y = answer.get("y_intercept")
        if actual_y is None or not core._equal(core._to_sympy(actual_y), expected_y):
            return False, f"y-intercept sympy={expected_y}, rust={actual_y}"
    elif answer.get("y_intercept") is not None:
        return False, "unexpected y-intercept"
    parity = _parity(core, function, var)
    if parity != answer["parity"]:
        return False, f"parity sympy={parity}, rust={answer['parity']}"
    derivative = sp.diff(function, var)
    expected_critical = _stationary(derivative, var, expected_domain)
    actual_critical = [core._to_sympy(item) for item in answer["critical_points"]]
    if not core._multiset_equal(dict.fromkeys(expected_critical, 1),
                                [(item, 1) for item in actual_critical]):
        return False, f"critical sympy={expected_critical}, rust={actual_critical}"
    second = sp.diff(function, var, 2)
    extrema = []
    for point in expected_critical:
        kind = _extremum_kind(function, var, point)
        if kind is not None:
            extrema.append((kind, point, sp.simplify(function.subs(var, point))))
    actual_extrema = [
        (item["kind"], core._to_sympy(item["x"]), core._to_sympy(item["y"]))
        for item in answer["extrema"]
    ]
    for kind, point, value in extrema:
        index = next((i for i, item in enumerate(actual_extrema)
                      if item[0] == kind and core._equal(item[1], point) and core._equal(item[2], value)), None)
        if index is None:
            return False, f"missing extremum {kind} at {point}"
        actual_extrema.pop(index)
    if actual_extrema:
        return False, f"extra extrema {actual_extrema}"
    expected_inflection = _inflection_candidates(second, var, expected_domain)
    actual_inflection = [core._to_sympy(item) for item in answer["inflection_points"]]
    if not core._multiset_equal(dict.fromkeys(expected_inflection, 1),
                                [(item, 1) for item in actual_inflection]):
        return False, f"inflection sympy={expected_inflection}, rust={actual_inflection}"
    expected_asymptotes = _expected_asymptotes(core, function, var)
    actual_asymptotes = [
        (item["kind"], _normalized_line(core, item["expr"], var, core._symbol("y")))
        for item in answer["asymptotes"]
    ]
    for kind, expression in expected_asymptotes:
        normalized = _normalize_expr(expression, var, core._symbol("y"))
        index = next((i for i, item in enumerate(actual_asymptotes)
                      if item[0] == kind and item[1] == normalized), None)
        if index is None:
            return False, f"missing asymptote {kind} {expression}"
        actual_asymptotes.pop(index)
    if actual_asymptotes:
        return False, f"extra asymptotes {actual_asymptotes}"
    return _check_samples(core, answer, function, var)


def _check_samples(core: Any, answer: dict[str, Any], function: sp.Expr, var: sp.Symbol) -> tuple[bool, str]:
    total = 0
    for segment in answer["graph_samples"]:
        total += len(segment)
        previous = None
        for x_fixed, y_fixed in segment:
            if previous is not None and x_fixed <= previous:
                return False, "graph samples are not increasing"
            previous = x_fixed
            x = sp.Rational(x_fixed, 1_000_000)
            value = function.subs(var, x)
            if value.has(sp.zoo, sp.nan, sp.oo, -sp.oo) or value.is_real is not True:
                return False, f"sample outside domain at {x}"
            expected = sp.N(value, 20)
            actual = sp.Rational(y_fixed, 1_000_000)
            if abs(float(expected) - float(actual)) > _TOLERANCE * (1 + abs(float(expected))):
                return False, f"sample {x}: sympy={expected}, rust={actual}"
    if total > 200:
        return False, f"too many graph samples: {total}"
    return True, "function analysis matches"


def _ode_symbols(node: dict[str, Any], dependent: str) -> set[str]:
    names: set[str] = set()
    if isinstance(node, dict):
        for key, value in node.items():
            if key == "symbol":
                names.add(value)
            elif key == "func_call":
                names.add(value["name"])
                for item in value["args"]:
                    names.update(_ode_symbols(item, dependent))
            elif key == "deriv":
                names.update(_ode_symbols(value["body"], dependent))
            elif isinstance(value, (dict, list)):
                names.update(_ode_symbols(value, dependent))
    elif isinstance(node, list):
        for item in node:
            names.update(_ode_symbols(item, dependent))
    return names


def _ode_eval(core: Any, node: dict[str, Any], x: sp.Symbol, dependent: str,
              derivs: list[sp.Expr | None]) -> sp.Expr:
    if "int" in node:
        return sp.Integer(int(node["int"]))
    if "rat" in node:
        return sp.Rational(int(node["rat"]["num"]), int(node["rat"]["den"]))
    if "const" in node:
        return core._CONSTANTS[node["const"]]
    if "symbol" in node:
        name = node["symbol"]
        return derivs[0] if name == dependent else core._symbol(name)
    if "pow" in node:
        return (_ode_eval(core, node["pow"]["base"], x, dependent, derivs)
                ** _ode_eval(core, node["pow"]["exp"], x, dependent, derivs))
    if "mul" in node:
        result = sp.Integer(1)
        for item in node["mul"]:
            result *= _ode_eval(core, item, x, dependent, derivs)
        return result
    if "add" in node:
        return sum(_ode_eval(core, item, x, dependent, derivs)
                   for item in node["add"])
    if "func" in node:
        expr = core._function(node["func"])
        if derivs[0] is not None:
            expr = expr.subs(core._symbol(dependent), derivs[0])
        return expr
    if "integral" in node:
        item = node["integral"]
        if item.get("bounds") is not None:
            raise ValueError("definite integral in ODE equation")
        body_val = _ode_eval(core, item["body"], x, dependent, derivs)
        var_name = item.get("var")
        if var_name == dependent:
            if len(derivs) < 2 or derivs[1] is None:
                raise ValueError("missing first derivative for integral ODE")
            return body_val * derivs[1]
        if var_name == x.name:
            return body_val
        raise ValueError(f"unsupported integral variable {var_name!r} in ODE equation")
    if "rel" in node:
        relation = node["rel"]
        return (_ode_eval(core, relation["left"], x, dependent, derivs)
                - _ode_eval(core, relation["right"], x, dependent, derivs))
    if "deriv" in node:
        order = int(node["deriv"]["order"])
        if order >= len(derivs) or derivs[order] is None:
            raise ValueError(f"missing derivative of order {order}")
        return derivs[order]
    if "func_call" in node:
        call = node["func_call"]
        if call["name"] == dependent:
            order = int(call["order"])
            if order < len(derivs) and derivs[order] is not None:
                return derivs[order]
        raise ValueError("function call in ODE equation")
    raise ValueError(f"unsupported ODE node {node!r}")


def _residual(core: Any, equation: dict[str, Any], x: sp.Symbol, dependent: str,
              derivs: list[sp.Expr | None]) -> sp.Expr:
    residual = sp.simplify(_ode_eval(core, equation, x, dependent, derivs))
    if not core._equal(residual, sp.Integer(0)):
        residual = sp.simplify(sp.expand(sp.trigsimp(residual)))
    if not core._equal(residual, sp.Integer(0)):
        residual = sp.simplify(sp.expand(sp.logcombine(residual, force=True)) if residual.has(sp.log) else residual)
    return residual


def _strip_log_abs(expression: sp.Expr) -> sp.Expr:
    def strip_abs(item: sp.Expr) -> sp.Expr:
        if isinstance(item, sp.log) and len(item.args) == 1 and item.args[0].has(sp.Abs):
            inner = item.args[0].replace(lambda node: isinstance(node, sp.Abs),
                                         lambda node: node.args[0])
            return sp.log(inner)
        return item

    return expression.replace(lambda node: isinstance(node, sp.log), strip_abs)


def _generic_zero(residual: sp.Expr) -> bool:
    if residual == 0:
        return True
    if not isinstance(residual, sp.Piecewise):
        return False
    for branch, condition in residual.args:
        if branch == 0:
            continue
        if branch is sp.nan and isinstance(condition, sp.Eq):
            continue
        return False
    return True


def _conditions(case: dict[str, Any], equation: dict[str, Any]) -> list[dict[str, Any]]:
    problem = case["problem"]
    if "system" in problem:
        return [item for item in problem["system"] if item is not equation]
    return []


def _compare_ode(case: dict[str, Any], core: Any) -> tuple[bool, str]:
    answer = case["answer"]
    problem = case["problem"]
    equation = problem["system"][0] if "system" in problem else problem
    dependent = answer["dependent_var"]
    independent = answer["independent_var"]
    x = core._symbol(independent)
    relation = answer["relation"]["rel"]
    left = core._to_sympy(relation["left"])
    right = core._to_sympy(relation["right"])
    form = answer["form"]
    constants = [core._symbol(name) for name in answer.get("constants", [])]
    if form == "implicit":
        y = core._symbol(dependent)
        implicit = sp.simplify(_strip_log_abs(left - right))
        fy = sp.diff(implicit, y)
        if sp.simplify(fy) == 0:
            return False, "implicit relation is singular in y"
        dy_value = sp.simplify(-sp.diff(implicit, x) / fy)
        residual = _residual(core, equation, x, dependent, [y, dy_value, None])
        if not (_generic_zero(residual) or core._equal(residual, sp.Integer(0))):
            return False, f"implicit residual {residual}"
        return True, "implicit ODE residual is zero"
    if sp.simplify(left - core._symbol(dependent)) != 0:
        return False, f"explicit solution does not define {dependent}"
    y_value = sp.expand(_strip_log_abs(right))
    derivs: list[sp.Expr | None] = [y_value]
    for k in range(1, 5):
        derivs.append(sp.simplify(sp.diff(derivs[-1], x)))
    residual = _residual(core, equation, x, dependent, derivs)
    if not (_generic_zero(residual) or core._equal(residual, sp.Integer(0))):
        # Check deterministic constant assignments numerically for radical/Cauchy-Euler roots.
        free_consts = sorted(residual.free_symbols - {x}, key=lambda s: s.name)
        num_ok = True
        for chosen in (free_consts or [None]):
            sub_map = {c: (sp.Integer(1) if c == chosen else sp.Integer(0)) for c in free_consts}
            if not core._equal_numeric(residual.subs(sub_map), sp.Integer(0), x):
                num_ok = False
                break
        if not num_ok:
            return False, f"ODE residual {residual}"
    for condition in _conditions(case, equation):
        rel = condition["rel"]
        call = rel["left"].get("func_call") or rel["right"].get("func_call")
        value_node = rel["right"] if "func_call" in rel["left"] else rel["left"]
        if call is None:
            return False, "malformed initial condition"
        point = core._to_sympy(call["args"][0])
        value = core._to_sympy(value_node)
        order = int(call["order"])
        evaluated = y_value if order == 0 else sp.diff(y_value, x, order)
        if not core._equal(sp.simplify(evaluated.subs(x, point)), value):
            return False, f"initial condition y^({order})({point}) mismatch"
    singular = answer.get("singular_solutions", [])
    for item in singular:
        candidate = core._to_sympy(item)
        residual = _residual(core, equation, x, dependent, [candidate, sp.Integer(0), sp.Integer(0)])
        if not (_generic_zero(residual) or core._equal(residual, sp.Integer(0))):
            return False, f"singular solution residual {residual}"
    const_subs = {symbol: sp.Integer(1) for symbol in constants}
    for item in answer.get("excluded_values", []):
        value = core._to_sympy(item)
        solutions = sp.solveset(sp.Eq(y_value, value), x, domain=sp.S.Reals)
        if isinstance(solutions, sp.ConditionSet) and const_subs:
            specialized = y_value.subs(const_subs)
            solutions = sp.solveset(sp.Eq(specialized, value), x, domain=sp.S.Reals)
            if isinstance(solutions, sp.ConditionSet):
                roots = [
                    r for r in sp.solve(sp.Eq(specialized, value), x)
                    if r.is_real and not specialized.subs(x, r).has(sp.oo, -sp.oo, sp.zoo, sp.nan)
                ]
                solutions = sp.FiniteSet(*roots)
        if solutions != sp.S.EmptySet:
            return False, f"excluded value {value} is attained"
    _ = constants
    return True, "ODE residual and initial values match"


def _compare_ode_system(case: dict[str, Any], core: Any) -> tuple[bool, str]:
    assignments = {
        core._symbol(name): core._to_sympy(expr)
        for name, expr in case["answer"]["assignments"].items()
    }
    items = case["problem"]["system"]
    indep = None
    for item in items:
        rel = item["rel"]
        left, right = rel["left"], rel["right"]
        if "deriv" in left:
            dep = core._symbol(left["deriv"]["body"]["symbol"])
            t = core._symbol(left["deriv"]["var"] or "t")
            indep = t
            lhs = sp.diff(assignments[dep], t)
            rhs = core._to_sympy(right).subs(assignments)
            res = sp.simplify(lhs - rhs)
            if not (core._equal(res, sp.Integer(0)) or core._equal_numeric(res, sp.Integer(0), t)):
                return False, f"ODE system residual for {dep}: {res}"
        elif "func_call" in left:
            dep = core._symbol(left["func_call"]["name"])
            pt = core._to_sympy(left["func_call"]["args"][0])
            expected = core._to_sympy(right)
            t = indep or core._symbol("t")
            actual = sp.simplify(assignments[dep].subs(t, pt))
            if not core._equal(actual, expected):
                return False, f"ODE system IVP {dep}({pt}): sympy={expected}, rust={actual}"
    return True, "2x2 ODE system verified"


def _compare_laplace(
    problem_node: dict[str, Any], rust: sp.Expr, core: Any, *, direct: bool
) -> tuple[bool, str]:
    args = problem_node["func"]["args"]
    body = core._to_sympy(args[0])
    src = core._to_sympy(args[1])
    dst = core._to_sympy(args[2])
    if direct:
        t_pos = sp.Symbol(src.name, positive=True)
        expected = sp.laplace_transform(body.subs(src, t_pos), t_pos, dst, noconds=True)
        agree = core._equal(rust, expected) or core._equal_numeric(rust, expected, dst)
        return agree, f"sympy laplace={expected}, rust={rust}"
    t_pos = sp.Symbol(dst.name, positive=True)
    recovered = sp.laplace_transform(rust.subs(dst, t_pos), t_pos, src, noconds=True)
    agree = core._equal(recovered, body) or core._equal_numeric(recovered, body, src)
    return agree, f"L{{rust}}={recovered}, expected={body}"


def _compare_matrix_decomp(
    method: str, problem_node: dict[str, Any], answer_node: dict[str, Any], core: Any
) -> tuple[bool, str]:
    fn = problem_node["func"]
    kind = fn["kind"]
    matrix = core._to_sympy(fn["args"][0])
    items = answer_node.get("system")
    if not isinstance(items, list):
        return False, f"expected labelled system, got {answer_node!r}"
    labelled: dict[str, sp.MatrixBase] = {}
    vecs: list[sp.MatrixBase] = []
    for item in items:
        rel = item.get("rel") or {}
        name = (rel.get("left") or {}).get("symbol")
        mat = core._to_sympy(rel["right"])
        if name:
            labelled[name] = mat
        vecs.append(mat)
    if method == "matrix_lu":
        l_mat, u_mat, p_mat = labelled["L"], labelled["U"], labelled["P"]
        n = matrix.rows
        for i in range(n):
            if not core._equal(l_mat[i, i], sp.Integer(1)):
                return False, "L not unit lower triangular"
            for j in range(n):
                if j > i and not core._equal(l_mat[i, j], sp.Integer(0)):
                    return False, "L has nonzero upper entry"
                if j < i and not core._equal(u_mat[i, j], sp.Integer(0)):
                    return False, "U has nonzero lower entry"
        ok = core._equal(p_mat * matrix, l_mat * u_mat)
        return ok, f"LU check P*A == L*U: {ok}"
    if method == "matrix_qr":
        q_mat, r_mat = labelled["Q"], labelled["R"]
        cols = matrix.cols
        for i in range(cols):
            for j in range(i):
                if not core._equal(r_mat[i, j], sp.Integer(0)):
                    return False, "R not upper triangular"
        if not core._equal(q_mat.T * q_mat, sp.eye(cols)):
            return False, "Q not orthonormal"
        ok = core._equal(q_mat * r_mat, matrix)
        return ok, f"QR check Q*R == A: {ok}"
    rank = matrix.rank()
    if kind == "nullspace":
        expected_dim = matrix.cols - rank
        if expected_dim == 0:
            ok = len(vecs) == 1 and vecs[0] == sp.zeros(matrix.cols, 1)
            return ok, f"trivial nullspace: {ok}"
        if len(vecs) != expected_dim:
            return False, f"nullspace dim expected {expected_dim}, got {len(vecs)}"
        for v in vecs:
            if not core._equal(matrix * v, sp.zeros(matrix.rows, 1)):
                return False, f"A*v != 0 for {v}"
        stacked = sp.Matrix.hstack(*vecs)
        return stacked.rank() == expected_dim, "nullspace basis verified"
    if len(vecs) != rank:
        return False, f"colspace dim expected {rank}, got {len(vecs)}"
    cols_of_a = [matrix.col(c) for c in range(matrix.cols)]
    for v in vecs:
        if not any(core._equal(v, c) for c in cols_of_a):
            return False, f"vector {v} is not a column of A"
    stacked = sp.Matrix.hstack(*vecs)
    return stacked.rank() == rank, "colspace basis verified"
