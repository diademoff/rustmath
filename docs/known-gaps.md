# Known Gaps — M1, M2 & M3 (v0.3.0)

This file records intentional M1, M2 and M3 scope boundaries and the
differential oracle results against offline SymPy 1.14.0. A gap listed here is
not a failing step: every emitted step is machine-verified
(`Confidence::Proved` or explicitly labeled `Confidence::Numeric`) or rejected
cleanly with `Unsupported::OutOfScope`.

## Oracle status

- Pinned oracle: `sympy==1.14.0` in an isolated `uv` virtual environment under
  `crates/math-oracle/python/.venv/` (development/CI only, never shipped).
- Differential method: one batch process per corpus; expressions compare through
  `simplify(rust - sympy) == 0`; equations compare normalized real root sets
  with multiplicity (`NoSolution ↔ EmptySet`, `Identity ↔ S.Reals`); systems
  compare assignments and free variables; inequalities compare interval unions.
- **M1 corpus: 101 curated cases, `101/101` agree (100%)** — arithmetic,
  fractions, linear and quadratic equations. Run `make oracle` to reproduce.
- **M2 corpus: 412 curated cases, `412/412` agree (100%) with zero unexplained
  disagreements across all 15 topics** — polynomials, rational expressions,
  powers/logs, higher-degree equations, rational/radical/exponential/
  logarithmic/absolute equations, linear/polynomial/rational/absolute/
  transcendental inequalities and linear systems.
- **M3 corpus: 260 curated cases, `260/260` agree (100%) with zero unexplained
  disagreements across all 7 calculus topics** — exact trigonometry/hyperbolics,
  first-order derivatives, higher-order derivatives (0..6), limits (direct,
  algebraic, Taylor, L'Hopital, infinite/one-sided poles), indefinite integrals,
  definite/improper/`EvalBar`/iterated integrals and geometric area under
  curves. (Total across M1+M2+M3: **773/773 = 100%**.)
- **M3 randomized soundness gate**: 10,000 deterministic randomized integrands
  verified with **0 panics** and **0 false `Confidence::Proved` labels** (98.9%
  symbolically `Proved`), plus 2,400 categorized adversarial antiderivative
  mutations and 50 interior-pole FTC attacks rejected at **100%**.
- Release binaries and mobile release builds contain zero CPython/SymPy.

## Intentional M1 scope boundaries

1. **Complex roots** — `D < 0` returns `NoSolution { base_set: Real }`.
   `Opts::allow_complex = true` returns
   `Unsupported::OutOfScope("complex_roots: M4")` (`a + bi` arithmetic is M4).
2. **Inequalities and systems** — these are implemented in M2; the M1 engine
   itself only solved single-variable equations.
3. **Trigonometry, calculus, matrices, sets, intervals** — parse into
   `Expr::Opaque`; `verify` rejects any rewrite that touches an opaque subterm
   (`Unsupported::OutOfScope`).
4. **Controllers and product surfaces** — camera OCR, word problems, synthetic
   geometry, accounts/telemetry and locales beyond RU/EN are explicitly out of
   scope.
5. **No numeric fallback** — M1 arithmetic, linear and quadratic results are
   exact and `Proved`; `Confidence::Numeric` is never used as a success path.

## M2 scope boundaries

1. **Irreducible single-parameter determinants** — a system whose determinant is
   irreducible over `Q` and changes sign (for example `a^2 - 2`) cannot be
   split into rational branches and returns
   `Unsupported::OutOfScope("det_irreducible_over_q")`. A sign-definite
   determinant such as `a^2 + 1` has no real root, so the system collapses to a
   bare unique `SystemSolution`.
2. **Polynomial degree cap** — `MAX_POLY_DEGREE = 8`. Equations or expressions
   above the cap return `Unsupported::OutOfScope("equation_degree_or_form: M2")`
   or `Unsupported::OutOfScope("irreducible_high_degree_poly")`; inequality
   forms return `Unsupported::OutOfScope("inequality_degree_or_form: M2")`.
3. **Conditional branch cap** — `MAX_CONDITIONAL_BRANCHES = 16`. A case split
   that would exceed it returns
   `Unsupported::OutOfScope("conditional_branch_budget")`.
4. **Single-parameter systems only** — `a*x + y = 1` style templates are
   supported; two or more symbolic parameters return
   `Unsupported::OutOfScope("multi_param_system")`, and non-square parametric
   systems return `Unsupported::OutOfScope("non_square_parametric_system")`.
5. **Single-parameter equations and inequalities** — parametric templates cover
   degree-one/degree-two equations and linear/quadratic inequalities in one
   parameter; mixed or higher forms return
   `Unsupported::OutOfScope("parametric_form_not_supported")`.
6. **Transcendental coverage** — equations and inequalities are supported only
   for the documented single-step/injective forms; mixed transcendental forms
   return `Unsupported::OutOfScope("mixed_transcendental_equation")` and nested
   radicals return `Unsupported::OutOfScope("nested_radicals")`.
7. **Systems above 3×3, nonlinear systems and calculus** — more than three
   unknowns returns `Unsupported::OutOfScope("systems_over_3x3: M4")`,
   nonlinear systems return `Unsupported::OutOfScope("nonlinear_systems: M4")`;
   derivatives, integrals, limits and series are M3, and complex arithmetic and
   ODEs are M4.

## M3 calculus scope boundaries

1. **Non-elementary antiderivatives** — integrands without elementary
   antiderivatives (such as `e^(x^2)`, `sin(x)/x`, `1/ln(x)`) return
   `Unsupported::OutOfScope("non_elementary_integral")`.
2. **Partial-fraction denominator limits** — denominators containing an
   irreducible factor of degree `>= 3` return
   `Unsupported::OutOfScope("irreducible_denominator_degree_gt_2")`; repeated
   irreducible quadratic factors (`(x^2 + 1)^2`) return
   `Unsupported::OutOfScope("repeated_irreducible_quadratic")`.
3. **Interior singularities in definite integrals** — definite integrals whose
   integrand has a real pole strictly inside `(a, b)` (such as
   `∫_{-1}^1 1/x^2 dx` or Cauchy principal value `∫_{-1}^1 1/x dx`) are rejected
   fail-closed with `Unsupported::OutOfScope("interior_singularity")` and
   independently blocked by `VerifyFailure::DefiniteIntegralDiscontinuity`.
4. **Parameterized definite integrands** — definite/improper/area integrands
   carrying free symbolic parameters other than the integration variable (for
   example `∫_0^1 1/(x - a) dx`) return
   `Unsupported::OutOfScope("parameterized_integrand_pole_undecidable")` so
   an unconditional FTC step can never skip a parameter-dependent pole.
5. **Iterated double integrals** — constant rectangular bounds are supported;
   variable inner bounds return
   `Unsupported::OutOfScope("iterated_variable_bounds: M4")`, and ambiguous
   single-variable nested integrals require explicit integration variables.
6. **Derivative order & Taylor/by-parts caps** — higher-order derivatives are
   capped at `MAX_DERIV_ORDER = 6` (`deriv_order_budget`); integration by parts
   is capped at depth 4 and overall recursive integration at depth 6.
7. **Area zero isolation** — geometric area (`--area` / `area_mode = true`)
   isolates exact real zeros of polynomials (rational and quadratic surd roots
   verified complete via Sturm count) and linear-argument `sin(k*x)` /
   `cos(k*x)`; other transcendental zero sets return
   `Unsupported::OutOfScope("area_zeros_not_isolated")`.
8. **Strict `Confidence::Numeric` honesty** — `verify::trig_equiv` is
   deliberately conservative on double-angle/angle-addition identities and
   sequence-checked limits/improper integrals; any step verified numerically
   rather than symbolically is explicitly tagged `Confidence::Numeric` across
   CLI, `math-steps` (`Numerically checked` / `Проверено численно`), and
   `math-ffi`, and any forged `Confidence::Proved` claim fails verification with
   `VerifyFailure::FalseProvedDowngrade`.
9. **Series, matrices, complex arithmetic and ODEs** — deferred to Milestone 4.

## Deliberate behavioral notes

- Zero denominators stay visible instead of silently producing a value.
- Division by a variable is not simplified to one (`x/x` keeps its domain
  guard), so a stricter result is reported rather than an unsound rewrite.
- Multiplicity is preserved for double and repeated roots; the oracle compares
  the full real multiset, not only distinct values.
- Inequality answers are normalized, sorted and coalesced interval unions; pole
  points excluded by a rational sign chart remain open endpoints.
