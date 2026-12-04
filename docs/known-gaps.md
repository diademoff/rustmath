# Known Gaps — M1 (`v0.1.0-m1-core`)

This file records intentional M1 scope boundaries and the differential-oracle
result against offline SymPy 1.14.0. A gap listed here is not a failing step:
every emitted M1 step is still machine-verified (`Confidence::Proved`).

## Oracle status

- Pinned oracle: `sympy==1.14.0` in an isolated `uv` virtual environment under
  `crates/math-oracle/python/.venv/` (dev/CI only, never shipped).
- Corpus: 101 curated cases in `crates/math-oracle/fixtures/m1_corpus.json`
  (arithmetic, fractions, linear and quadratic equations).
- Differential method: one batch process; expressions compare through
  `simplify(rust - sympy) == 0`; equations compare normalized real root sets
  with multiplicity (`NoSolution ↔ EmptySet`, `Identity ↔ S.Reals`).
- Result: **0 unexplained discrepancies on the M1 corpus** (100% agreement,
  100% whole-solution `verify` pass rate). Run `make oracle` to reproduce.

## Intentional M1 scope boundaries

1. **Complex roots** — `D < 0` returns `NoSolution { base_set: Real }`.
   `Opts::allow_complex = true` returns `Unsupported::OutOfScope("complex_roots: M4")`
   (`a + bi` arithmetic is M4).
2. **Systems and parametric equations** — more than one free symbol without an
   explicit target returns `Unsupported::NeedsAssumption`; 3×3 systems are M2.
3. **Inequalities** — `<`, `<=`, `>`, `>=`, `!=` parse but return
   `Unsupported::OutOfScope("inequalities: M2")`.
4. **Trigonometry, calculus, matrices, sets, intervals** — parse into
   `Expr::Opaque`; `verify` rejects any rewrite that touches an opaque subterm
   (`Unsupported::OutOfScope`), and `solve` does not process them in M1.
5. **Controllers and product surfaces** — camera OCR, word problems, synthetic
   geometry, accounts/telemetry and locales beyond RU/EN are explicitly out of
   scope; Flutter/Android packaging is deferred to `v0.1.0`.
6. **No numeric fallback** — M1 arithmetic, linear and quadratic results are
   exact and `Proved`; `Confidence::Numeric` is never used as a success path.
7. **No runtime Python** — the oracle is a development tool only. Release
   binaries and mobile release builds contain zero CPython/SymPy.

## Deliberate behavioral notes

- Zero denominators stay visible instead of silently producing a value.
- Division by a variable is not simplified to one (`x/x` keeps its domain
  guard), so a stricter result is reported rather than an unsound rewrite.
- Multiplicity is preserved for double roots; the oracle compares the full
  real multiset, not only distinct values.
