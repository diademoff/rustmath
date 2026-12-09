"""Importers normalizing external math benchmarks into RustMath gap_finder JSONL.

Supported sources:
- ``integration_suites``: JSONL integral benchmarks (Rubi, MIT Integration Bee, independent suites)
- ``kamke``: Kamke ODE test suite Python module (`test_kamke.py`)
- ``competition_math``: Hendrycks MATH parquet (`problem`, `level`, `type`, `solution`)
- ``big_math``: Big-Math verified parquet (`problem`, `answer`, `domain`, `source`)

Each emitted JSONL record matches `math_oracle::gap_external::ExternalCaseRecord`.
"""

from __future__ import annotations

import argparse
import importlib.util
import json
import re
import sys
from pathlib import Path
from typing import Any, Iterator

import sympy as sp
from sympy.core.function import AppliedUndef

from sympy_to_protocol import UnsupportedProtocolExpr, ode_to_protocol, to_protocol

_NON_ELEM_TOKENS = (
    "Elliptic", "PolyLog", "Hyper", "MeijerG", "Fresnel", "Erf", "Erfc", "Erfi",
    "Gamma", "Beta", "Zeta", "LambertW", "ProductLog", "DiracDelta", "Heaviside",
    "Bessel", "Airy", "Struve", "Appell", "Si(", "Ci(", "Ei(", "Shi(", "Chi(",
    "li(", "Li(", "erf(", "erfc(", "erfi(", "gamma(", "zeta(", "polylog(",
    "elliptic_", "fresnels(", "fresnelc(", "hyper(", "meijerg(", "Sign(", "sign(",
)

_SYMPY_LOCALS: dict[str, Any] = {
    "x": sp.Symbol("x"),
    "t": sp.Symbol("t"),
    "y": sp.Symbol("y"),
    "u": sp.Symbol("u"),
    "z": sp.Symbol("z"),
    "e": sp.E,
    "E": sp.E,
    "pi": sp.pi,
    "I": sp.I,
    "oo": sp.oo,
    "inf": sp.oo,
    "ln": sp.log,
    "log": sp.log,
    "exp": sp.exp,
    "sqrt": sp.sqrt,
    "Abs": sp.Abs,
    "abs": sp.Abs,
    "sin": sp.sin,
    "cos": sp.cos,
    "tan": sp.tan,
    "cot": sp.cot,
    "sec": sp.sec,
    "csc": sp.csc,
    "asin": sp.asin,
    "acos": sp.acos,
    "atan": sp.atan,
    "acot": sp.acot,
    "asec": sp.asec,
    "acsc": sp.acsc,
    "sinh": sp.sinh,
    "cosh": sp.cosh,
    "tanh": sp.tanh,
    "coth": sp.coth,
    "sech": sp.sech,
    "csch": sp.csch,
    "asinh": sp.asinh,
    "acosh": sp.acosh,
    "atanh": sp.atanh,
    "acoth": sp.acoth,
    "asech": sp.asech,
    "acsch": sp.acsch,
}

_PROSE_REJECT = re.compile(
    r"\b(how many|sum of|product of|largest|smallest|least|greatest|minimum|maximum|"
    r"integer|positive|negative|digits?|prime|divisible|remainder|modulo|"
    r"triangle|circle|square|rectangle|polygon|angle|area|volume|perimeter|radius|"
    r"probability|ways|choose|arrange|cards?|dice|coins?|students?|dollars?|hours?|miles?|"
    r"graph|asymptote|domain|range|inverse|coefficient|degree|constant term|leading|"
    r"complex|imaginary|ordered pair|distinct|real solutions? exist|number of)\b",
    re.IGNORECASE,
)

_SOLVE_PREFIX = re.compile(
    r"^(?:solve(?:\s+for\s+\$?[a-z]\$?)?|"
    r"find\s+(?:the\s+value\s+of\s+)?\$?[a-z]\$?\s+(?:if|when|such\s+that|in|given)|"
    r"what\s+is\s+(?:the\s+value\s+of\s+)?\$?[a-z]\$?\s+(?:if|when|such\s+that|in)|"
    r"find\s+all(?:\s+real)?\s+(?:values\s+of|solutions?\s+(?:for|of))\s+\$?[a-z]\$?\s+(?:such\s+that|satisfying|for\s+which|if))\s*:?\s*",
    re.IGNORECASE,
)

_EVAL_PREFIX = re.compile(
    r"^(?:evaluate|compute|simplify|calculate|express|what\s+is(?:\s+the\s+value\s+of)?|find(?:\s+the\s+value\s+of)?)\s*:?\s*",
    re.IGNORECASE,
)

_FACTOR_PREFIX = re.compile(r"^factor(?:\s+completely)?\s*:?\s*", re.IGNORECASE)

_MATH_BLOCKS = re.compile(r"\$\$(.+?)\$\$|\\\[(.+?)\\\]|\$(.+?)\$", re.DOTALL)


def _has_non_elem_text(text: str | None) -> bool:
    return bool(text) and any(tok in text for tok in _NON_ELEM_TOKENS)


def _iter_integration_files(root: Path, suite_filter: str | None) -> list[Path]:
    if root.is_file():
        return [root]
    files = sorted(
        p for p in root.rglob("*.jsonl")
        if p.name != "ANSWER_AUDIT.jsonl"
    )
    if suite_filter and suite_filter != "all":
        wanted = {s.strip() for s in suite_filter.split(",") if s.strip()}
        files = [
            p for p in files
            if any(part in wanted for part in p.relative_to(root).parts) or p.stem in wanted
        ]
    return files


def _import_integration_suites(
    root: Path,
    suite_filter: str | None,
    limit: int | None,
) -> Iterator[dict[str, Any]]:
    seen: set[str] = set()
    emitted = 0
    for path in _iter_integration_files(root, suite_filter):
        pattern = path.stem
        with path.open("r", encoding="utf-8") as fh:
            for line_no, raw in enumerate(fh, start=1):
                line = raw.strip()
                if not line:
                    continue
                rec = json.loads(line)
                integrand_s = rec.get("integrand")
                var_s = rec.get("variable", "x")
                ref_s = rec.get("integral") or rec.get("value")
                if not integrand_s or not isinstance(var_s, str) or len(var_s) != 1:
                    continue
                if _has_non_elem_text(integrand_s) or _has_non_elem_text(ref_s):
                    continue
                try:
                    local_map = dict(_SYMPY_LOCALS)
                    var = sp.Symbol(var_s)
                    local_map[var_s] = var
                    integrand = sp.sympify(integrand_s, locals=local_map)
                    if not isinstance(integrand, sp.Expr):
                        continue
                    if integrand.free_symbols - {var}:
                        continue
                    if integrand.atoms(AppliedUndef):
                        continue
                    if "lower" in rec and "upper" in rec:
                        lo = sp.sympify(rec["lower"], locals=local_map)
                        hi = sp.sympify(rec["upper"], locals=local_map)
                        if (lo.free_symbols | hi.free_symbols) - set():
                            continue
                        expr = sp.Integral(integrand, (var, lo, hi))
                        subtopic = "m3.int.definite"
                    else:
                        expr = sp.Integral(integrand, var)
                        subtopic = "m3.int.indefinite"
                    proto = to_protocol(expr)
                except (UnsupportedProtocolExpr, sp.SympifyError, TypeError, ValueError, SyntaxError):
                    continue
                if len(proto) > 220 or proto in seen:
                    continue
                seen.add(proto)
                suite = str(rec.get("suite", "integration"))
                idx = rec.get("index", line_no)
                yield {
                    "id": f"{suite}_{pattern}_{idx}",
                    "tier": 3,
                    "topic": "integrals",
                    "subtopic": subtopic,
                    "pattern": f"{suite}:{pattern}",
                    "input": proto,
                }
                emitted += 1
                if limit is not None and emitted >= limit:
                    return


def _import_kamke(script_path: Path, limit: int | None) -> Iterator[dict[str, Any]]:
    spec = importlib.util.spec_from_file_location("kamke_suite_mod", script_path)
    if spec is None or spec.loader is None:
        raise RuntimeError(f"cannot load Python module {script_path}")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    kamke_cls = getattr(mod, "Kamke")
    x_sym = getattr(mod, "x")
    y_fn = getattr(mod, "y")

    seen: set[str] = set()
    emitted = 0
    for attr in sorted(dir(kamke_cls)):
        if not attr.startswith("chapter_"):
            continue
        chapter = getattr(kamke_cls, attr)
        if not isinstance(chapter, dict):
            continue
        for name, ode_expr in chapter.items():
            if not isinstance(ode_expr, sp.Basic):
                continue
            if ode_expr.free_symbols - {x_sym}:
                continue
            undefs = ode_expr.atoms(AppliedUndef)
            if not undefs or any(u.func != y_fn or u.args != (x_sym,) for u in undefs):
                continue
            derivs = ode_expr.atoms(sp.Derivative)
            if not derivs:
                continue
            max_order = max(
                int(cnt) for d in derivs for _, cnt in d.variable_count
            )
            if max_order > 4:
                continue
            try:
                proto = ode_to_protocol(ode_expr)
            except UnsupportedProtocolExpr:
                continue
            if len(proto) > 220 or proto in seen:
                continue
            seen.add(proto)
            subtopic = "m4.ode.first_classes" if max_order == 1 else "m4.ode.higher_order"
            yield {
                "id": name,
                "tier": 4,
                "topic": "ode",
                "subtopic": subtopic,
                "pattern": f"kamke:{attr}_order{max_order}",
                "input": proto,
            }
            emitted += 1
            if limit is not None and emitted >= limit:
                return


def _clean_latex(raw: str) -> str:
    s = raw.strip().rstrip(".,;:")
    s = s.replace("\\dfrac", "\\frac").replace("\\tfrac", "\\frac")
    s = s.replace("\\left", "").replace("\\right", "")
    s = s.replace("\\!", "").replace("\\,", " ").replace("\\;", " ").replace("\\:", " ")
    s = s.replace("\\cdot", "*").replace("\\times", "*")
    return s.strip()


def _parse_latex_expr(raw: str) -> sp.Basic | None:
    from sympy.parsing.latex import parse_latex

    cleaned = _clean_latex(raw)
    if not cleaned or any(bad in cleaned for bad in ("\\begin", "\\text", "\\mbox", "\\ldots", "\\cdots", "\\dots", "\\neq", "\\pm", "\\equiv", "\\pmod", "\\binom", "\\lfloor", "\\lceil")):
        return None
    try:
        with sp.evaluate(False):
            parsed = parse_latex(cleaned, backend="lark")
    except Exception:
        return None
    return parsed if isinstance(parsed, sp.Basic) else None


def _extract_symbolic_prompt(
    problem: str,
    subject: str,
) -> tuple[str, str, str, int, bool, str | None] | None:
    text = " ".join(problem.strip().split())
    if len(text) > 260 or _PROSE_REJECT.search(text):
        return None
    blocks = [
        next(g for g in m.groups() if g is not None).strip()
        for m in _MATH_BLOCKS.finditer(text)
    ]
    if len(blocks) != 1:
        return None
    # Strip the single math block to ensure surrounding prose is a short direct imperative.
    without_math = _MATH_BLOCKS.sub("", text).strip().rstrip("?.:")
    if len(without_math.split()) > 16:
        return None

    latex_body = blocks[0]
    expr = _parse_latex_expr(latex_body)
    if expr is None or isinstance(expr, (sp.Integer, sp.Rational, sp.Symbol)):
        return None

    allow_complex = False
    i_sym = sp.Symbol("i")
    if expr.free_symbols == {i_sym} and any(
        isinstance(p, sp.Pow) and p.base == i_sym for p in sp.preorder_traversal(expr)
    ):
        with sp.evaluate(False):
            expr = expr.xreplace({i_sym: sp.I})
        allow_complex = True

    is_rel = isinstance(expr, (sp.Eq, sp.Lt, sp.Le, sp.Gt, sp.Ge))
    if _FACTOR_PREFIX.match(text) and not is_rel and len(expr.free_symbols) == 1:
        try:
            proto = to_protocol(expr)
            return proto, "poly_expr", "m1.poly.factor", 1, False, "poly_factoring"
        except UnsupportedProtocolExpr:
            return None

    if is_rel and _SOLVE_PREFIX.match(text):
        syms = expr.free_symbols
        if len(syms) != 1:
            return None
        try:
            proto = to_protocol(expr)
        except UnsupportedProtocolExpr:
            return None
        if isinstance(expr, sp.Eq):
            topic = "trig" if expr.has(sp.sin, sp.cos, sp.tan, sp.cot) else "alg_eq"
            tier = 3 if topic == "trig" else 2
            return proto, topic, f"ext.{subject.lower().replace(' ', '_')}.eq", tier, allow_complex, None
        return proto, "ineq", f"ext.{subject.lower().replace(' ', '_')}.ineq", 2, False, None

    if not is_rel and _EVAL_PREFIX.match(text):
        if len(expr.free_symbols) > 0 and not isinstance(expr, (sp.Integral, sp.Derivative, sp.Limit, sp.Sum)):
            # Pure algebraic simplification of single/two-var expression.
            if len(expr.free_symbols) > 2:
                return None
        try:
            proto = to_protocol(expr)
        except UnsupportedProtocolExpr:
            return None
        if isinstance(expr, sp.Integral):
            return proto, "integrals", "m3.int.ext", 3, False, None
        if isinstance(expr, sp.Derivative):
            return proto, "deriv", "m3.deriv.ext", 3, False, None
        if isinstance(expr, sp.Limit):
            return proto, "limits", "m3.lim.ext", 3, False, None
        if isinstance(expr, sp.Sum):
            return proto, "series", "m4.series.ext", 4, False, None
        if allow_complex:
            return proto, "complex", "m4.complex.ext", 4, True, None
        topic = "arith" if not expr.free_symbols else "poly_expr"
        return proto, topic, f"ext.{subject.lower().replace(' ', '_')}.eval", 1, False, None

    return None


def _import_parquet_math(
    parquet_path: Path,
    source_kind: str,
    limit: int | None,
) -> Iterator[dict[str, Any]]:
    import pyarrow.parquet as pq

    table = pq.read_table(parquet_path)
    cols = set(table.column_names)
    problems = table["problem"].to_pylist()
    subjects = (
        table["type"].to_pylist()
        if "type" in cols
        else [
            (d[0] if isinstance(d, list) and d else str(d or "general"))
            for d in table["domain"].to_pylist()
        ]
        if "domain" in cols
        else ["general"] * len(problems)
    )
    skip_subjects = {"Geometry", "Counting & Probability"}

    seen: set[str] = set()
    emitted = 0
    for idx, (prob, subj) in enumerate(zip(problems, subjects)):
        if not isinstance(prob, str) or subj in skip_subjects:
            continue
        extracted = _extract_symbolic_prompt(prob, str(subj))
        if extracted is None:
            continue
        proto, topic, subtopic, tier, allow_complex, method = extracted
        key = f"{method or ''}:{proto}"
        if len(proto) > 220 or key in seen:
            continue
        seen.add(key)
        row: dict[str, Any] = {
            "id": f"{source_kind}_{idx:06d}",
            "tier": tier,
            "topic": topic,
            "subtopic": subtopic,
            "pattern": f"{source_kind}:{str(subj).lower().replace(' ', '_')}",
            "input": proto,
        }
        if allow_complex:
            row["allow_complex"] = True
        if method is not None:
            row["method"] = method
        yield row
        emitted += 1
        if limit is not None and emitted >= limit:
            return


def main(argv: list[str]) -> int:
    parser = argparse.ArgumentParser(description="Import external math benchmarks to RustMath JSONL.")
    parser.add_argument(
        "--source",
        required=True,
        choices=["integration_suites", "kamke", "competition_math", "big_math"],
    )
    parser.add_argument("--input", required=True, help="Path to source file or directory.")
    parser.add_argument("--output", required=True, help="Output JSONL file path.")
    parser.add_argument("--suite", default="all", help="Suite filter for integration_suites.")
    parser.add_argument("--limit", type=int, default=None, help="Optional maximum cases to emit.")
    args = parser.parse_args(argv)

    in_path = Path(args.input)
    out_path = Path(args.output)
    out_path.parent.mkdir(parents=True, exist_ok=True)

    if args.source == "integration_suites":
        rows = _import_integration_suites(in_path, args.suite, args.limit)
    elif args.source == "kamke":
        rows = _import_kamke(in_path, args.limit)
    else:
        rows = _import_parquet_math(in_path, args.source, args.limit)

    count = 0
    with out_path.open("w", encoding="utf-8") as fh:
        for row in rows:
            fh.write(json.dumps(row, ensure_ascii=False) + "\n")
            count += 1
    print(f"imported {count} cases ({args.source}) -> {out_path}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
