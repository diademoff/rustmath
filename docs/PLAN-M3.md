# RustMath — Milestone 3 (`v0.3.0` Calculus) Specification & Implementation Plan

## 1. Context, Scope & Acceptance Criteria

Milestone 3 (`v0.3.0`) extends the verified M1+M2 Rust core (`v0.2.0`) across the single-variable calculus curriculum defined in `ROADMAP.md` §Milestone 3: exact trigonometric/hyperbolic evaluation, symbolic differentiation (1st and higher order up to order 6), limits (direct substitution, removable discontinuities, infinite limits, one-sided limits, remarkable limits, L'Hopital's rule, truncated Taylor series), indefinite integrals (table, linearity, linear and general u-substitution, integration by parts including cyclic cases, rational partial fractions, basic trigonometric integrals), definite integrals, improper integrals (infinite bounds and endpoint singularities), iterated double integrals, evaluation bar (`F(x)|_a^b`), and geometric area under curves (`∫ |f(x)| dx`).

All public Rust types, constructors, `VerificationContext`, `Confidence`, `Obligation`, and `Report` definitions live normatively in **`docs/ARCHITECTURE.md` (v0.4)**.

### 1.1 Hard Invariants & Verification Confidence Discipline
1. **Zero Python in runtime**: `math-core`, `math-steps`, and `math-ffi` contain zero Python; `math-oracle` is dev/CI-only.
2. **Strict `Confidence::Proved` vs `Confidence::Numeric` separation**:
   - Every emitted step passes independent `verify_step` before entering `Solution::steps`, and every completed `Solution` passes `verify(&Solution)`.
   - **`Confidence::Proved`** is granted ONLY when `verify` proves the obligation symbolically using exact arithmetic, independent symbolic differentiation (`verify::diff`), exact algebraic/trig simplification, and exact continuity/pole scanning.
   - **`Confidence::Numeric`** is granted ONLY for calculus obligations (`AntiderivativeCheck`, `LimitCheck`, `DefiniteIntegralCheck`, `AreaCheck`) when symbolic equivalence cannot close AND the independent deterministic numerical checker passes every sample/quadrature/sequence check without NaN, overflow, or discontinuity violation.
   - **Zero false `Proved` invariant**: If any step claims `Confidence::Proved` while `verify` only achieves `Confidence::Numeric`, `verify` MUST **reject** the step with `VerifyFailure::FalseProvedDowngrade`. `Solution::confidence` is computed strictly by `Report::overall_confidence()` (downgraded to `Numeric` if any step is `Numeric`).
   - UI/CLI/FFI MUST display `Numeric` explicitly as numerically checked and NEVER present it as symbolically proved.
3. **Determinism**: Strictly `BTreeMap`/`BTreeSet`, pinned structural `Ord`, deterministic sample grids (fixed seed / Chebyshev nodes — zero OS entropy, zero wall-clock nondeterminism), fixed quadrature nodes.
4. **Safety & explicit algorithmic budgets**:
   - `#![forbid(unsafe_code)]`, zero `unwrap`/`expect`/`panic` outside `#[cfg(test)]`.
   - `MAX_DERIV_ORDER: u8 = 6`.
   - `MAX_TAYLOR_ORDER: usize = 8`.
   - `MAX_LHOPITAL_STEPS: usize = 4`.
   - `MAX_INTEGRATION_DEPTH: usize = 6` (caps recursive by-parts / u-sub nesting).
   - `MAX_EXPR_NODES: usize = 4_096`, `MAX_EXPR_DEPTH: usize = 128` (`ast/convert.rs` & `canon/mod.rs`), `MAX_POLY_DEGREE: usize = 8` (`poly/unipoly.rs`).
   - Any budget overflow returns structured `Unsupported::OutOfScope(...)` or `VerifyFailure::BudgetExceeded(...)`.
5. **Modularity**: Soft cap 350 LOC, hard cap 500 LOC per `.rs` file (`./tools/ci/check_modularity.sh` ZERO warnings), function length `<= 60 LOC` (`clippy.toml`). `verify/` (recursively across all subdirectories) is mechanically barred by `tools/ci/check_modularity.sh` from importing `engine`, `rules`, `parser`, `poly::factor`, or any `canon` submodule other than `canon::{surd, interval}` (including `canon::trig` and module aliases).

### 1.2 Mandatory M3 Acceptance Criteria (`v0.3.0` Release Gate)
1. **10,000 Randomized Integrand Verification Gate (`tests/m3_integrand_fuzz.rs`)**:
   - Deterministic seeded generator produces **10,000** integrands across polynomials, rationals, trig, exp, log, products, compositions, plus **>= 2,000 deliberate adversarial mutations** (wrong sign, dropped chain factor, dropped term, wrong exponent, constant scale error, integration across an interior pole like `∫_{-1}^1 1/x^2 dx`).
   - Assert **0 panics**, **0 false `Confidence::Proved` labels** across all 10,000 cases, and **>= 99% mutation rejection rate** (with per-category rejection breakdown; 100% rejection on symbolic-`Proved` claims and interior-pole FTC attempts). Target wall-clock runtime `<= 15 s` in debug `cargo test` (`make ci`).
2. **Differential Oracle (`make oracle`, offline SymPy 1.14.0)**:
   - M1 (`101/101`) and M2 (`412/412`) regression suites remain **100%** passing.
   - M3 curated corpus (`crates/math-oracle/fixtures/m3_corpus.json`, **`>= 250` cases** across 7 topics, `>= 25` per topic: (1) trig evaluation, (2) 1st-order derivatives, (3) higher-order derivatives, (4) limits including one-sided & `±inf` & indeterminate forms, (5) indefinite integrals, (6) definite & improper integrals, (7) area under curves): **`>= 98%`** agreement with SymPy 1.14.0, **0 unexplained disagreements** (any documented gap must carry an explicit `docs/known-gaps.md` entry ID).
   - SymPy M3 comparison rules: `Antiderivative { expr, var, .. }` checks `sp.simplify(sp.diff(rust, var) - integrand) == 0`; `Diverges(PosInfinity) <-> sp.oo`, `Diverges(NegInfinity) <-> -sp.oo`, `Diverges(DoesNotExist) <-> sp.zoo | AccumBounds | nan | left != right`; finite limits, derivatives, definite integrals, and areas compare via `sp.simplify(rust - sympy) == 0` (or `equals is True`).
3. **Performance Budgets (`make bench`)**:
   - Existing M1 + M2 budgets unchanged and passing.
   - New M3 budgets (`<= 30 ms` p99 each): `solve_deriv_chain_product`, `solve_limit_lhopital`, `solve_integral_by_parts`, `solve_integral_partial_fractions` (deg `<= 4` rational), `solve_area_under_curve`.
   - Release binary peak RSS `<= 30 MiB`.
4. **Quality Gates**:
   - `make ci` (fmt, clippy `-D warnings`, **0 modularity warnings**, `>= 2,000` workspace tests: `1,628` M1+M2 baseline + `>= 540` new M3 tests).
   - `make deny` clean (`advisories ok, bans ok, licenses ok, sources ok`).
   - Independent blind diff-review on critical modules: `M3-01`, `M3-03`, `M3-04`, `M3-06`, `M3-07`, `M3-08`, `M3-09`, `M3-10`, `M3-11`.

---

## 2. IR Promotions, Canonical Forms & Semantics

### 2.1 Promoted M3 Wire `CoreNodeType`s

All nodes already exist in `ALL_NODE_TYPES` (143 variants in `ast/node_type.rs`) and `parser/keywords.rs`:

| Wire `CoreNodeType` | Typed `Expr` Construction (`to_expr`) | Wire Round-Trip (`to_core_node`) |
|---|---|---|
| `CONSTANT("∞")` | `Expr::infinity()` (`Const(Infinity)`) | `CONSTANT("∞")` |
| `NEGATIVE([CONSTANT("∞")])` | `Expr::neg_infinity()` (`Mul([Int(-1), Const(Infinity)])`) | `NEGATIVE([CONSTANT("∞")])` |
| `SIN..ACSCH`, `SIGN` (25 functions) | `Expr::func(FuncKind::Sin, [arg])`, ... | `SIN([arg])`, ... |
| `DEGREE` (`deg({a})`) | `Mul([a, Const(Pi), Pow(Int(180), Int(-1))])` | canonical radian expression |
| `DERIVATION1`, `PRIME`, `DERIVATION1_PRIME` | `Expr::deriv(body, None, 1)` | `DERIVATION1([body])` |
| `DERIVATION2_PRIME` | `Expr::deriv(body, None, 2)` | `DERIVATION2_PRIME([body])` |
| `DERIVATION1_DIFF`, `DERIVATION`, `DERIVATION_DIFF` | `Expr::deriv(body, Some(var), order)` (`[var, body]` or `[var, order, body]`) | `DERIVATION1_DIFF([var, body])` / `DERIVATION_DIFF([var, order, body])` |
| `LIMIT`, `LIMIT_LEFT`, `LIMIT_RIGHT` | `Expr::limit(body, var, point, dir)` (`[point, body]` or `[var, point, body]`) | `LIMIT` / `LIMIT_LEFT` / `LIMIT_RIGHT` |
| `INTEGRAL` | `Expr::integral(body, var, None)` (`[body]` or `[body, var]`) | `INTEGRAL([body])` |
| `INTEGRAL_DEFINITE` | `Expr::integral(body, var, Some((lo, hi)))` (`[lo, hi, body]` or `[lo, hi, body, var]`) | `INTEGRAL_DEFINITE([lo, hi, body])` |
| `INTEGRAL_RIGHT_DASH` | `Expr::eval_bar(body, None, lo, hi)` (`[body, lo, hi]`) | `INTEGRAL_RIGHT_DASH([body, lo, hi])` |

*Canonical `±∞` rules*: `Expr::is_pos_infinity()` matches `Const(Infinity)`; `Expr::is_neg_infinity()` matches `Mul([Int(-1), Const(Infinity)])`. In `canon`, `c * ∞ -> ∞` (`c > 0`), `c * ∞ -> -∞` (`c < 0`), `c + ∞ -> ∞`, `c + (-∞) -> -∞`, `1 / (±∞) -> 0`; indeterminate forms (`∞ - ∞`, `0 * ∞`, `∞ / ∞`, `1^∞`, `0^0`, `∞^0`) are NEVER folded and remain unreduced so limit solvers recognize them explicitly.

*`free_symbols()` truth table* (on the unevaluated `Expr` node):

| Node | `var: Some(v)` | `var: None` |
|---|---|---|
| `Deriv { body, var, .. }` | `free(body) ∪ {v}` | `free(body)` |
| `Limit { body, var, point, .. }` | `(free(body) \ {v}) ∪ free(point)` | `free(body) ∪ free(point)` |
| `Integral { body, var, bounds: None }` | `free(body) ∪ {v}` | `free(body)` |
| `Integral { body, var, bounds: Some((lo, hi)) }` | `(free(body) \ {v}) ∪ free(lo) ∪ free(hi)` | `free(body) ∪ free(lo) ∪ free(hi)` |
| `EvalBar { body, var, lower, upper }` | `(free(body) \ {v}) ∪ free(lower) ∪ free(upper)` | `free(body) ∪ free(lower) ∪ free(upper)` |

When `var: None` on a calculus node: `engine/classifier.rs` resolves the variable from `opts.target_var()`, else the unique symbol in `free(body)`, else `SymbolId("x")` if `free(body)` is empty (e.g. `{integral({5})}`), else returns `Unsupported::NeedsAssumption { reason: "multiple_variables_specify_target", symbols }`.

### 2.2 Exact Trigonometric & Hyperbolic Canonicalization (`canon/trig.rs`)
Pass order inside `canon/normalize.rs`: canonicalize children first (turning `deg(a)` into `a * pi / 180` and reducing rational coefficients of `pi`) -> run `canon::trig::reduce_func(kind, args)` -> re-canonicalize any newly produced arithmetic/surd expression. This guarantees idempotence (`canon(canon(e)) == canon(e)`) even for composed degree/radian arguments.
- Special angles (exact `Rat * pi` multiples mod `2*pi`): `0, pi/6, pi/4, pi/3, pi/2, 2*pi/3, 3*pi/4, 5*pi/6, pi, ...` evaluate to exact `Int`/`Rat`/`Sqrt` values (`sin(pi/6) = 1/2`, `cos(pi/4) = sqrt(2)/2`, `tan(pi/3) = sqrt(3)`). Singular values (`tan(pi/2)`, `cot(0)`, `sec(pi/2)`, `csc(0)`) stay unreduced so domain guards / limit poles stay visible!
- Parity normalization on negative constant-scaled arguments (`-u`): `sin(-u) -> -sin(u)`, `cos(-u) -> cos(u)`, `tan(-u) -> -tan(u)`, `sinh(-u) -> -sinh(u)`, `cosh(-u) -> cosh(u)`, `tanh(-u) -> -tanh(u)`, `asin(-u) -> -asin(u)`, `atan(-u) -> -atan(u)`.
- Exact inverse trig & hyperbolic points: `asin(0)=0`, `asin(1/2)=pi/6`, `asin(1)=pi/2`, `acos(1)=0`, `acos(0)=pi/2`, `acos(-1)=pi`, `atan(0)=0`, `atan(1)=pi/4`, `sinh(0)=0`, `cosh(0)=1`, `tanh(0)=0`, `asinh(0)=0`, `acosh(1)=0`, `atanh(0)=0`.
- `Sign` on exact nonzero constants: `sign(c) -> 1` (`c > 0`), `-1` (`c < 0`), `0` (`c = 0`).

### 2.3 Classification Precedence (`engine/classifier.rs`)
Before M2 relation/expression classification (after `Opaque` and `allow_complex` checks):
1. `Expr::Integral { bounds: Some(_), .. }` with `opts.area_mode() == true` -> `ProblemKind::AreaUnderCurve`.
2. `Expr::Integral { bounds: Some(_), .. }` -> `ProblemKind::DefiniteIntegral` (improper if either bound is `±Infinity` or integrand has an endpoint pole).
3. `Expr::Integral { bounds: None, .. }` -> `ProblemKind::IndefiniteIntegral`.
4. `Expr::EvalBar { .. }` -> `ProblemKind::EvalBar`.
5. `Expr::Limit { .. }` -> `ProblemKind::Limit`.
6. `Expr::Deriv { .. }` -> `ProblemKind::Derivative`.
7. Any non-relational expression with `opts.deriv_order() == Some(n)` -> `ProblemKind::Derivative` (order `n`, `1..=6`; `n == 0` returns the canonical expression unchanged; `n > 6` -> `OutOfScope("deriv_order_budget")`). If `opts.area_mode() == true` on a non-definite-integral input -> `OutOfScope("area_requires_definite_integral")`.
8. Non-relational expression containing trig/hyperbolic `FuncKind` -> `ProblemKind::TrigExpr` (evaluated by `TrigStandard`).
9. Existing M1+M2 precedence unchanged!

---

## 3. Independent Verification Architecture (M3)

`verify/` stays strictly independent of `engine/`, `rules/`, `parser/`, `poly::factor`, and `canon::{normalize, eval, trig}`.

### 3.1 Independent Symbolic Differentiator (`verify/diff.rs`)
Implements total recursive `diff(expr: &Expr, var: &SymbolId) -> Result<Expr, Unsupported>` for:
- Constants, symbols, sums, products (generalized n-ary product rule), powers `u^c` (constant exponent) and `u^v` (generalized logarithmic derivative `u^v * (v'*ln(u) + v*u'/u)`).
- All 25 M3 functions + M1/M2 functions (`Sqrt`, `Root`, `Ln`, `Log10`, `Log`, `Abs` -> `sign(u)*u'`, `Sin..Acsch`, `Sign` -> `0` on `u != 0`).
- Zero simplification heuristics beyond trivial algebraic identity folding (`+0`, `*0`, `*1`, `^1`, `^0`) so `verify/diff.rs` is tiny (< 260 LOC), transparent, and auditable.

### 3.2 Symbolic Equivalence with Trig Identities (`verify/trig_equiv.rs`)
Proves `a - b == 0` symbolically by:
1. Checking existing exact `verify::eval::eval_diff_is_zero(a, b)` (polynomials, rationals, exact `Q(sqrt(d))`, exact logs/exps).
2. Normalizing elementary trig/hyperbolic identities in a bounded rewrite pass:
   - Rewrite `tan(u) -> sin(u)/cos(u)`, `cot(u) -> cos(u)/sin(u)`, `sec(u) -> 1/cos(u)`, `csc(u) -> 1/sin(u)`, `tanh(u) -> sinh(u)/cosh(u)`, `coth`, `sech`, `csch` into `{sin, cos, sinh, cosh}` basis.
   - Apply Pythagorean reductions modulo `sin^2(u) + cos^2(u) - 1 = 0` and `cosh^2(u) - sinh^2(u) - 1 = 0` (polynomial reduction treating `sin(u), cos(u)` as indeterminates and substituting `sin^2(u) -> 1 - cos^2(u)` and `sinh^2(u) -> cosh^2(u) - 1`!).
   - Reduce exact special angles (`0, pi/6, pi/4, pi/3, pi/2, pi`) and parity.
   - Check rational cross-multiplication numerator vanishes identically!

### 3.3 Deterministic Real Evaluator, Trusted Metatheory & Numerical Verifier (`verify/numeric_eval.rs`, `verify/numeric_interval.rs`)
- **Trusted Calculus Metatheory (`Confidence::Proved` vs `Confidence::Numeric`)**:
  - `DerivativeCheck`: ALWAYS symbolic via independent `verify::diff` + `verify::trig_equiv` -> `Proved` (never downgrades to `Numeric`).
  - `AntiderivativeCheck`: `Proved` iff `trig_equiv(diff(F), f)`; else `Numeric` iff domain-adaptive numerical check passes (target >= 90% `Proved` on M3 corpus).
  - `LimitCheck`: `Proved` ONLY for explicitly discharged symbolic classes: (a) direct evaluation of a structurally continuous elementary composition at a finite point where all domain guards hold, (b) exact removable algebraic cancellation (`f(x) == g(x)` on a punctured neighborhood + continuous `g(x_0)`), (c) exact polynomial/rational degree rules at `±∞` and one-sided pole sign analysis `c/0±`, (d) trusted L'Hôpital step chain where both numerator and denominator vanish/diverge and every derivative step passes `DerivativeCheck`, (e) exact elementary remarkable limits (`sin(u)/u -> 1`, `(1-cos(u))/u^2 -> 1/2`, `tan(u)/u -> 1`, `(e^u-1)/u -> 1`, `ln(1+u)/u -> 1`, `(1+a/x)^(bx) -> e^(ab)`). All other limits verified via sequence evaluation are strictly tagged `Confidence::Numeric`!
  - `DefiniteIntegralCheck`:
    - **Structural interior-singularity scanner (mandatory before FTC)**: extracts every denominator `D(x)`, `ln`/`log` argument, even-root radicand, and `tan`/`sec`/`cot`/`csc` argument in `integrand`. For polynomial denominators `D(x)`, runs exact `verify/sturm.rs` real-root counting on `(min(a,b), max(a,b))` — ANY real root (including even-order poles like `1/x^2` on `[-1, 1]`!) immediately rejects with `VerifyFailure::DefiniteIntegralDiscontinuity`! Non-polynomial denominators / trig poles are checked via exact periodic pole check (`cos(kx)=0`/`sin(kx)=0`) plus dense 64-point blowup scanning. Cauchy Principal Value across interior poles (e.g. `∫_{-1}^1 1/x dx`) is explicitly out of scope and rejected!
    - Proper finite `[a, b]`: `Proved` iff backed by a `Proved` antiderivative `F`, structural continuity passes, `trig_equiv(F(b) - F(a), val)` holds, AND adaptive Gauss-Legendre quadrature agrees within `1e-5 * (1 + |val|)`. Otherwise `Numeric` if quadrature confirms `val` and no discontinuity exists.
    - Improper integrals (`±∞` or endpoint singularity): verified via `AntiderivativeCheck` for `F` + `LimitCheck` at the improper endpoint(s). If either endpoint limit certifies `Diverges`, the improper integral certifies `Answer::Diverges`; `Confidence` is the minimum strength of `F` and the endpoint limits (explicit fold, NEVER `min()` on `Ord`!).
  - `AreaCheck`: independently locates all real zeros on `(a, b)` via `verify/sturm.rs` (for polynomials) or exact `n*pi/k` enumeration (for `sin(kx)`/`cos(kx)`), returning `OutOfScope("area_zeros_not_isolated")` for other transcendental zeros; verifies each sub-interval magnitude via `DefiniteIntegralCheck` and cross-checks total area against adaptive quadrature of `|f(x)|`.
- `eval_real(expr: &Expr, env: &BTreeMap<SymbolId, f64>) -> Option<f64>`: evaluates all `Int`/`Rat`/`MathConst`/`Pow`/`Mul`/`Add`/`Func` in `f64`, strictly rejecting NaN, non-finite results, division by `< 1e-12`, even root of negative, `ln`/`log` of `<= 0`, `asin`/`acos` outside `[-1, 1]`, `acosh` `< 1`, `atanh` outside `(-1, 1)`.
- **Domain-adaptive deterministic antiderivative sampler (`Confidence::Numeric`)**:
  - Draws from a fixed ordered deterministic multi-band candidate list spanning sub-unit `(-0.91, 0.91)`, unit-neighborhood `[-4.3, 4.3]`, positive `[0.13, 12.7]`, and shifted bands `[10.1, 50.7]`, `[-50.7, -10.1]` (irrational golden-ratio offsets avoiding integers and multiples of `pi/2`), skipping out-of-domain points until collecting 24 valid samples (handling `asin(x)`, `ln(x-10)`, `sqrt(x-10)` cleanly!).
  - At every valid sample where `|f(x)| <= 1e7`, verifies `|F'(x) - f(x)| <= 1e-8 * (1 + |f(x)|)` AND central difference `(F(x+h)-F(x-h))/(2h)` agrees within `1e-4 * (1 + |f(x)|)`.
  - Fails closed (`NumericCheckFailed`) if fewer than 10 valid samples exist; rejects (`AntiderivativeMismatch`) on any single disagreeing sample!
- **Directional limit sequence check (`Confidence::Numeric`)**:
  - Uses bounded offsets `h_k = 10^{-2}, 10^{-3}, 10^{-4}, 10^{-5}, 10^{-6}` (avoiding `f64` catastrophic cancellation at `10^{-8}`) scaled by `max(1.0, |x_0|)` for finite `x_0`, or `±10^k` (`k = 1..=6`) for `±∞`, using a Cauchy-style tail convergence check (not strict monotonicity, so `x*sin(1/x) -> 0` passes!).

### 3.4 M3 Domain Guards (`verify/domain_check.rs`)
Extends `function_required` for `BaseSet::Real`:
- `Tan(u) | Sec(u)` -> `NonZero(cos(u))` (when `u` contains a variable or evaluates to `cos(u) = 0`)
- `Cot(u) | Csc(u)` -> `NonZero(sin(u))`
- `Asin(u) | Acos(u)` -> `NonNegative(1 - u^2)`
- `Acosh(u)` -> `NonNegative(u - 1)`
- `Atanh(u)` -> `Positive(1 - u^2)`
- `Sign(u)` -> total on `R` (differentiating `abs(u)` adds `NonZero(u)` guard on the step!)

---

## 4. Solver Algorithms & YAML Rules

- **Rules**: Add ~22 YAML rules across `rules/trig/`, `rules/derivatives/`, `rules/limits/`, `rules/integrals/`, `rules/area/` (all validated by `RuleRegistry::builtin()` with positive, negative, and domain-boundary test matrices + RU/EN `explanations.json` entries!).
- **Differentiation (`engine/deriv.rs`)**: Step-by-step didactic breakdown (sum rule -> per-term power/product/quotient/chain/table -> simplify -> higher-order iteration), every step verified by `DerivativeCheck` (`Confidence::Proved`).
- **Limits (`engine/limits.rs`, `engine/taylor.rs`)**:
  1. Direct continuous evaluation (`LimitDirect`).
  2. Rational/algebraic cancellation & conjugate rationalization (`LimitAlgebraic`).
  3. Polynomial/rational at `±inf` (divide by highest power) & one-sided `c/0±` infinite limits (`LimitDirect`/`LimitAlgebraic`).
  4. Remarkable limits & truncated formal Taylor series up to order 8 (`LimitTaylor` — handles `sin(x)/x`, `(1-cos(x))/x^2`, `(e^x-1-x)/x^2`, `(tan(x)-sin(x))/x^3`, `(1+a/x)^(bx) -> e^(ab)`!).
  5. L'Hopital's rule (`0/0` and `∞/∞`, capped at `MAX_LHOPITAL_STEPS = 4`, emitting each differentiated ratio step with `DerivativeCheck` + `LimitCheck`!).
- **Indefinite Integrals (`engine/integrate.rs`, `engine/integrate_parts.rs`, `engine/integrate_frac.rs`)**:
  1. Linearity & constant-multiple extraction.
  2. Table integrals (`x^n`, `1/x -> ln|x|`, `e^x`, `a^x`, `sin`, `cos`, `sec^2`, `csc^2`, `1/(x^2+a^2)`, `1/sqrt(a^2-x^2)`, `sinh`, `cosh`, `tan`, `cot`).
  3. Linear substitution `f(a*x + b)` and general u-substitution `h(g(x)) * g'(x)` (candidate subexpressions `g(x)` from arguments of `Func`/`Pow`/denominators, checking `integrand / g'(x)` is a rational/table expression in `g(x)`!).
  4. Integration by parts (LIATE ordering: Log > InverseTrig > Algebraic poly > Trig > Exponential, max depth 4, plus cyclic solver for `e^(ax)*sin(bx)` and `e^(ax)*cos(bx)`!).
  5. Rational partial fractions: Euclidean polynomial division `P/Q = poly + R/Q`, factor `Q` via `poly::factor::factor_unipoly`; if any irreducible factor has degree `>= 3` (e.g. `x^4 + 1`), return `Unsupported::OutOfScope("irreducible_denominator_degree_gt_2")`; for linear `(x - r)^m` and irreducible quadratic `(x^2 + px + q)` factors, solve the exact rational coefficient system via `engine::systems::rref` and integrate every term (`ln|x-r|`, `(x-r)^(1-k)/(1-k)`, `ln(x^2+px+q)`, `atan(...)`)!
  6. Basic trig integrals (`sin^2(x)`, `cos^2(x)`, odd powers `sin^3(x)`, `cos^3(x)`, `sin(ax)cos(bx)`).
  - Always emits `Answer::Antiderivative { expr, var, constant }` verified by `AntiderivativeCheck`!
- **Definite, Improper, EvalBar & Area (`engine/definite.rs`, `engine/area.rs`)**:
  - `EvalBar`: direct `F(upper) - F(lower)`.
  - Proper definite integral: find antiderivative `F`, verify continuity on `[a, b]` (structural Sturm pole scan + domain checks), evaluate `F(b) - F(a)`.
  - Improper integral (`a = -inf`, `b = +inf`, or pole at `a` or `b`): evaluate via `Limit` (`lim_{t -> b-} F(t) - lim_{t -> a+} F(t)`), returning `Answer::Expr(val)` or `Answer::Diverges { kind }`. Interior poles (including CPV `∫_{-1}^1 1/x dx`) are rejected cleanly as divergent/discontinuous.
  - Iterated double integral (`Integral { body: Integral { .. }, .. }`): restricted to **constant rectangular bounds** in M3 (variable bounds return `Unsupported::OutOfScope("iterated_variable_bounds: M4")`); integrates inner wrt inner variable first, then outer, verifying each stage cleanly!
  - Area under curve (`opts.area_mode() == true`): find all real zeros of `f` inside `(a, b)` (polynomial via `poly::factor` + rational/quadratic roots verified by Sturm; `sin(kx)`/`cos(kx)` exact zeros `n*pi/k` inside `(a, b)`; other transcendental zeros -> `OutOfScope("area_zeros_not_isolated")`), partition `[a, b]`, evaluate `|∫_{z_i}^{z_{i+1}} f(x) dx|` on each piece, sum exact magnitudes!

---

## 5. Task Breakdown (`M3-01` .. `M3-12`)

```text
M3-01 (Cross-Crate M3 Contract & IR Promotions) [Review]
 ├──> M3-02 (Canon: Exact Trig, Hyperbolic & Degrees)
 ├──> M3-03 (Verify Pt1: Independent diff + trig_equiv + domain_check) [Review]
 │     └──> M3-04 (Verify Pt2: numeric_eval + numeric_interval + calc_verify) [Review]
 └──> M3-05 (Rule DSL M3 Extensions + RU/EN Catalog Keys)
       ▼
       ├──> M3-06 (Symbolic Differentiation Engine + YAML Rules) [Review]
       ├──> M3-07 (Limits + Taylor Series + L'Hopital Engine + YAML Rules) [Review]
       ├──> M3-08 (Indefinite Integrals: Table, u-Sub, By-Parts, Partial Fractions) [Review]
       └──> M3-09 (Definite, Improper, EvalBar, Iterated & Area Under Curves) [Review]
             ▼
             M3-10 (CLI --area/--deriv-order, math-steps M3 RU/EN, math-ffi M3 DTOs) [Review]
             ├──> M3-11 (10,000 Randomized Integrand Fuzz & Adversarial Soundness Gate) [Review]
             └──> M3-12 (SymPy 1.14.0 M3 Oracle >=250 cases, Benches, Docs, Tag v0.3.0)
```

| Task | Scope & Key Deliverables | Min Tests | Blind Review | Definition of Done |
|---|---|---|---|---|
| **`M3-01`** | Atomic M3 cross-crate contract (`ast/{expr,ids,domain,types,report,convert,ord}.rs` + mechanical stubs across all 4 crates + `inputs_144.json` corpus test updates + keyword-table assertion). | 35 | **Yes** | All 4 crates compile cleanly; round-trip tests pass for trig, `±inf`, `Deriv`, `Limit`, `Integral`, `EvalBar`; `make ci` 0 warnings. |
| **`M3-02`** | `canon/trig.rs` + `canon/normalize.rs` wiring: exact special angles, degrees->radians, parity, inverse trig/hyperbolic, `sign(c)`. | 45 | No | Exactness & idempotence tests pass (including composed degree/radian args); poles (`tan(pi/2)`) remain unreduced; `make ci` 0 warnings. |
| **`M3-03`** | Independent `verify/{diff,trig_equiv}.rs` + M3 `verify/domain_check.rs` guards. | 55 | **Yes** | `verify/diff` exact on all elementary functions; `trig_equiv` proves `sin^2+cos^2=1`, `tan=sin/cos`, `sec^2=1+tan^2`; 0 forbidden imports; `make ci` 0 warnings. |
| **`M3-04`** | Independent `verify/{numeric_eval,numeric_interval,calc_verify}.rs` + `verify/{obligations,solution}.rs` dispatch + strict `FalseProvedDowngrade` + structural Sturm interior-pole rejection. | 60 | **Yes** | Adversarial suite rejects wrong derivative, wrong antiderivative, bogus `Proved` on `Numeric`, FTC across pole `∫_{-1}^1 1/x^2 dx`, wrong limit, bad area partition; `make ci` 0 warnings. |
| **`M3-05`** | Rule DSL M3 extensions (`rules/{schema,pattern,registry}.rs`, `KNOWN_KERNELS`) + RU/EN `explanations.json` keys for all M3 rules/methods/phases. | 25 | No | All M3 rules validate; `catalog_audit` passes; `make ci` 0 warnings. |
| **`M3-06`** | `engine/deriv.rs` + YAML rules under `rules/derivatives/` + `rules/trig/` (1st & higher-order `n<=6`, `prime`, `d/dx`, `|x|'`, `f(x)^g(x)`). | 55 | **Yes** | All derivatives corpus cases + product/quotient/chain/higher-order 100% `Proved`; `make ci` 0 warnings. |
| **`M3-07`** | `engine/{limits,taylor}.rs` + YAML rules under `rules/limits/` (direct, algebraic, `±inf`, one-sided, remarkable, Taylor order<=8, L'Hopital<=4, DNE). | 55 | **Yes** | All limits corpus cases + indeterminate `0/0`, `∞/∞`, `1^∞`, one-sided poles, Taylor verified; `make ci` 0 warnings. |
| **`M3-08`** | `engine/{integrate,integrate_parts,integrate_frac}.rs` + YAML rules under `rules/integrals/` (table, linearity, linear/general u-sub, by-parts + cyclic, partial fractions, basic trig). | 65 | **Yes** | All indefinite integral corpus cases + composite integrals verified via `AntiderivativeCheck`; `make ci` 0 warnings. |
| **`M3-09`** | `engine/{definite,area}.rs` + YAML rules (FTC + Sturm pole scan, `EvalBar`, improper `±inf` & endpoint singularity, rectangular iterated double integral, geometric area splitting at real zeros). | 55 | **Yes** | `∫_0^2 x^2`, `∫_0^pi sin x`, `∫_1^2 1/x`, `∫_1^inf 1/x^2=1`, `∫_0^1 1/sqrt(x)=2`, `∫_1^inf 1/x -> Diverges`, `∫_{-1}^1 1/x^2` rejected, `∫_0^1 ∫_0^2 x*y^2 dy dx = 4/3`, area `∫_{-1}^1 x^3=1/2`, `∫_0^{2pi} sin x=4` verified; `make ci` 0 warnings. |
| **`M3-10`** | CLI (`--area`, `--deriv-order`, M3 `--method`, M3 text/JSON), `math-steps` M3 RU/EN rendering & audit (explicit `Numeric` badge never rendered as proved!), `math-ffi` M3 DTOs (`area_mode`, `deriv_order`, `confidence`). | 45 | **Yes** | End-to-end CLI/steps/FFI tests pass in EN & RU; `Numeric` never renders as proved/доказано; M1+M2 snapshots unchanged; `make ci` 0 warnings. |
| **`M3-11`** | **10,000 randomized integrand verification & adversarial soundness suite** (`tests/m3_integrand_fuzz.rs`, `<= 15 s`) + M3 acceptance tests. | 25 | **Yes** | 10,000 seeded integrand checks + `>= 2,000` mutations pass with **0 panics**, **0 false `Proved` labels**, and **>= 99% mutation rejection**; `make ci` 0 warnings. |
| **`M3-12`** | Offline SymPy 1.14.0 M3 oracle (`m3_corpus.json >= 250` cases across 7 topics, `>= 98%` agreement), M3 Criterion benchmarks (`<= 30 ms`), `docs/{RULES,known-gaps}.md`, `CHANGELOG.md` `v0.3.0`. | 20 | No | M1 101/101 + M2 412/412 + M3 `>= 98%` SymPy agreement (0 unexplained), all benches `<= budget`, RSS `<= 30 MiB`, `make ci && make oracle && make bench && make deny` green -> tag `v0.3.0`. |

---

## 6. Verification Risk Register (M3)

| Risk | Affected Feature | Mitigation |
|---|---|---|
| **False `Confidence::Proved` on unproved antiderivative/limit** | Integrals, limits | `verify_step` rejects any `Step` claiming `Proved` when only `Numeric` succeeded (`VerifyFailure::FalseProvedDowngrade`); 10,000-case randomized integrand test explicitly audits zero false `Proved`. |
| **FTC applied blindly across an interior pole (`∫_{-1}^1 1/x^2 dx = -2`)** | Definite integrals | `DefiniteIntegralCheck` structurally checks denominator zeros on `[a, b]` via `verify/sturm.rs` + trig/log/root domain boundaries (not just grid sampling!) and rejects with `DefiniteIntegralDiscontinuity`. |
| **Missing constant of integration or symbol collision (`C` already in integrand)** | Indefinite integrals | `Answer::Antiderivative` separates principal `F(x)` from `constant` (`C`, or `C1`/`C2` if `C` is free in input). |
| **L'Hopital infinite loop (`e^x / e^x` or oscillating `sin/cos`)** | Limits | Hard `MAX_LHOPITAL_STEPS = 4` cap + deterministic `BTreeSet<Expr>` cycle guard (using `Expr`'s pinned `Ord`) + Taylor series fallback. |
| **Trig branch cuts (`sqrt(sin^2(x))` != `sin(x)`, `atan(tan(x))` != `x`)** | Canon & verifier | Never fold `sqrt(u^2) -> u` (always `abs(u)`) or `asin(sin(x)) -> x`; domain guards enforce principal domains on `asin`/`acos`/`acosh`/`atanh`. |
| **Partial-fraction or by-parts expression blowup** | Integration | Explicit `MAX_INTEGRATION_DEPTH = 6`, `MAX_POLY_DEGREE = 8`, `MAX_EXPR_NODES = 4_096` caps return `Unsupported::OutOfScope(...)` without panic. |
