# Changelog

All notable changes to this project will be documented in this file.

The format is based on [Keep a Changelog](https://keepachangelog.com/en/1.1.0/),
and this project adheres to [Semantic Versioning](https://semver.org/spec/v2.0.0.html).

## [Unreleased]

Broad solver, independent TCB verification, and LaTeX/editor parser expansions
across algebra, trigonometry, single-variable calculus, linear algebra, ODEs,
power series, and Laplace transforms (no premature `v4.3.0` tag; `ROADMAP.md`
release criteria remain unchanged).

### Added
- **Foundations, Exact Real Comparison & Domain Assumptions (`math-core`, `math-cert`, `app/shared`)**:
  - Added exact real comparison `compare_real(a, b)` with independent TCB
    verification (`verify/compare_verify.rs`, exact quadratic surds, root-power
    lifting, sign-preserving radical squaring) and `math-cert` closed-interval
    conformance tests (`compare_conformance.rs`).
  - Added system-carried domain assumptions (`system(expr, a >= 0, b <= 0, ...)`)
    with independent TCB sign-fact replay (`verify/system_assumptions_verify.rs`)
    and trailing-assumption parsing in `LatexAssumptionsNormalizer.kt`.
  - Extended `eval_at` to higher-order derivatives, trigonometric/pi points,
    and bare expressions (`verify/derivative_point.rs`).
- **Algebra, Inequalities, Nonlinear Systems & Trigonometry (`math-core`, `app/shared`)**:
  - Added surd-coefficient quadratics, inequality unions (`union_ineq`),
    3-row parametric inequality systems, general parametric quadratic and
    parametric absolute-value inequalities, linear-elimination inequality
    systems, different-base and extended exponential/logarithmic inequalities,
    multi-absolute-value equations, algebraic-logarithmic reductions, power-log
    surd roots, strictly monotone equations, and sum-of-squares quadratic
    equations — each paired with an independent TCB verifier.
  - Added 2×2 nonlinear resultant, homogeneous, absolute-linear, and
    transcendental/exponential-logarithmic system solvers and verifiers.
  - Added projective `(sin(u), cos(u))` univariate polynomial (`trig_sc_poly`),
    quarter-pi square, and affine-shifted trigonometric equation solvers and
    TCB verifiers; auto-analyzed non-conic `y = f(x)` definitions while keeping
    degree `<= 2` polynomials on `NeedsAssumption` for FFI action hints.
- **Calculus, Linear Algebra, ODEs, Series & Laplace (`math-core`, `app/shared`)**:
  - Added ExpLog, one-sided, reciprocal-substitution L'Hôpital, and
    dominant-asymptotic limit solvers with fail-closed TCB verifiers
    (`verify/limit_log_pow.rs`, `verify/limit_log_pow_inf.rs`,
    `verify/limit_asym_dom_conj.rs`), 2nd-order implicit differentiation,
    point inverse-trig/hyperbolic derivatives, and extended table/substitution
    and embedded definite integral rules.
  - Lifted 1-parameter linear systems to 4×4 (including fraction-free `UniPoly`
    RREF for identically singular systems with independent minor-rank & Farkas
    inconsistency certification), auto-detected 2×2 trig-coefficient linear
    systems, extended `XA = AX` matrix equations to 4×4, and upgraded QR
    Gram-Schmidt to exact rational orthogonalization with canonical basis
    completion.
  - Flattened nested `Mul` trees in direct and convolution Laplace solvers and
    TCB verifiers (including zero-slope `e^(0*t)` shifts), collapsed nested
    prime derivatives to orders 3–4, defaulted autonomous `x(t)` ODEs to
    independent variable `t`, upgraded ODE order-reduction quadrature to full
    antiderivatives, extended power series to multi-linear/Bertrand endpoints,
    stride-2 `QuadSurd` radii, and rational-base Cauchy root limits, and added
    plain Greek identifier support in `TextToAstParser.kt`.

### Fixed
- **Display & Parser Hardening**:
  - Fixed `Expr::Display` denominator parenthesization for `a / (1/x)` and
    implicit function argument parenthesization in `HeadGroupAnalyzer.kt`.
  - Rejected unparsed LaTeX floor/ceiling/ellipsis macro symbols (`lfloor`,
    `rfloor`, `lceil`, `rceil`, `ldots`) in `api::solve_with_report` so they
    are never treated as symbolic variables.
- **TCB & Regression Hardening**:
  - Fixed `limits_asym.rs` `e^{c/x}` asymptotic exponent bug and restored
    iterated-integral `SubProof` domain parity with `calc_verify_iterated*`.
  - Scoped `verify::trig_homogeneous::requires_product` to degree `<= 4`
    `tan(x)` polynomials, recognized `OdeStepKind::Separate` divisors in
    `verify::detail::domain::guard_required`, required `Conclusion` +
    `before == after` + `multiplicity == 1` in `verify::monotone_eq_verify`,
    scoped `verify::system_assumptions_verify::check_under_assumptions`
    strictly to non-`Integral`/non-`Rel` `System` problems, guarded fallback
    solvers against explicit `deriv_order`/`area`/`method`/`analysis_mode`
    options, and preferred exponent `u`-substitution over whole exponentials.

### Verified Gates
- `make ci` (`fmt`, `clippy --workspace --all-targets -- -D warnings`,
  `check_modularity.sh`, full workspace tests including `math-cert` v1
  conformance & live Lean 4.24.0 equivalence, `seedgen`, `matrix-check`): **PASS**.
- `make oracle` (offline SymPy 1.14.0 differential oracle): **12,991 / 12,991**
  (**100%**, `0` disagreements).
- Desktop / Kotlin: `:shared:checkKotlinModularity :shared:desktopTest`: **PASS**.
- Eight-language Desktop replay (`check_bilingual.py --all-locales`):
  **1,408 / 1,408** (`176 / 176` across `en, ru, es, fr, de, ar, zh-Hans, pt-BR`,
  `0` lints).

## [4.2.0] - 2026-12-20

Micro-TCB & Lean 4 formal verification milestone, expanded interactive 2D
visualization suite (25 native plots), and broad algebra/calculus/linear-algebra
solver and step upgrades across all eight offline locales.

### Added
- **Isolated Micro-TCB & Lean 4 Proof Suite (`math-cert`, `formal/lean/`, `docs/CERTIFICATES.md`)**:
  - Expanded standalone `math-cert` checker (zero dependency on `math-core` or
    solver heuristics) to cover all **46 / 46** `Obligation` families across
    exact rational/polynomial/integer/Gaussian subclasses, strictly enforcing
    `Completeness::SoundOnly` on `ImplicationStepQ` and `SubstCheckQ`.
  - Added deterministic Lean 4 proof-certificate exporter and live Rust vs
    Lean 4.24.0 differential accept + mutation-reject suites covering **44 / 44**
    routes.
  - Authored **91** self-contained Lean 4 formal soundness and mathematical
    proof modules (`formal/lean/*.lean`, zero external packages, zero `sorry`,
    zero compiler warnings, standard Lean 4 axioms only). Direct Rust-to-theorem
    implementation proofs remain `0 / 46` (scheduled for `v5.4.0`).
  - Added certified exact rational interval arithmetic (`ClosedRatInterval`),
    monotone root-isolation box checking, 7 Kani bounded model-checking
    harnesses, explicit 1 MiB / depth-64 JSON duplicate-key guard, and
    adversarial boundary tests (`tcb_adversarial_boundaries.rs`).
- **25 Native Interactive 2D Visualizations (`math-ffi`, `app/shared`)**:
  - Step-linked bidirectional navigation (`step_index`, `open` exclusion holes,
    reset/double-tap viewport & slider snapshot restoration, tactile haptics,
    reduced-motion support, and Arabic RTL isolation) across equations
    (including radical, exponential, and logarithmic), cancellations,
    inequalities & systems, parametric root-count/system/inequality sliders,
    unit-circle trig, conics, derivatives with tangent slider, higher
    derivatives, implicit curves, limits, antiderivatives, Riemann sums,
    definite/area & improper integrals, Taylor sliders, finite sums, power
    series & partial sums, ODE direction fields & phase portraits, 2D gradient
    fields, Laplace plots, 2×2 matrix det/inverse/linear-map/LU/QR/rank/subspace/eigen
    plots, 2D vectors with addition parallelogram & subtraction triangle guides,
    Argand root polygons, and binomial PMF/CDF plots.
- **Mathematical Coverage Extensions (`math-core`, `math-steps`)**:
  - Added verified solvers for nth-root radical inequalities/equations,
    fractional-power polynomial equations, higher-degree binomial/trinomial
    power inequalities, variable-base log/exp inequalities, cotangent/double-angle/half-angle/power/auxiliary/factored
    trig inequalities, shifted-factorial rational simplification, higher-order
    $1^\infty$/log-difference limits, higher-order Leibniz/partial-fraction
    derivatives, and underdetermined indexed linear systems.

### Verified Release Gates
- `make ci` (fmt, clippy `--workspace --all-targets -- -D warnings`,
  modularity `<= 500 LOC`, full workspace tests with live Lean 4.24.0,
  `seedgen`, `docs/TOPIC-COVERAGE.md` up-to-date): **PASS**.
- Lean 4.24.0 clean-room compilation: **90 + 1 modules**, `0` errors, `0`
  compiler warnings, `0` `sorryAx`.
- Desktop / Kotlin: `:shared:checkKotlinModularity :shared:desktopTest --rerun`
  (**25** native 2D visualizations in headless Skia gallery): **PASS**.
- Eight-language Desktop replay (`check_bilingual.py --all-locales`):
  **1,728 / 1,728** runs passed (**1,408** archive + **320** frozen, `0`
  step lints) across `en, ru, es, fr, de, ar, zh-Hans, pt-BR`.

## [4.1.0] - 2026-12-20

Certificate contract, trust boundary, frozen positive/negative conformance
cases, and eight-language walkthrough closure.

### Added
- **v1 Proof-Certificate Contract (`docs/CERTIFICATES.md`, `crates/math-cert`)**:
  - Versioned claim, domain, assumption, witness, and completeness schema with
    frozen positive and negative conformance tests rejecting unknown versions,
    duplicate JSON keys, noncanonical rationals, altered claims, and incomplete
    substitution-only witnesses.
- **Step-Linked Algebra & Inequality Graphs (`math-ffi`, `app/shared`)**:
  - Verified equation roots, domain-exclusion open holes after rational
    cancellation, inequality intervals/rays, and bidirectional step links.

### Fixed
- **Eight-Language Pedagogical Derivations (`math-core`, `math-steps`, `app/shared`)**:
  - Exposed explicit partial-fraction coefficient systems, ODE initial-value
    constant solves, area interior-zero splits, polynomial division steps,
    matrix elimination multipliers, series convergence conditions, and
    RTL-safe operation arrows across all eight locales (`release_rubric.py --all-locales`
    passing on all 1,408 Stage D records with `C1 = 5`, `C2/C3/C5 >= 4`, domain
    and locale means `>= 4.5`, and `0` unresolved P0/P1 findings).

## [3.0.0] - 2026-12-08

Major release consolidating the `v2.1.0` → `v2.7.0` Zero-Gap Tutor Steps, Broad
Math Coverage, TeX-Grade 2D Editor, and Interactive 2D Graphing milestones with
hardened formal TCB proofs and 12,768-case SymPy 1.14.0 differential verification.

### Added
- **12,768-Case Offline SymPy 1.14.0 Differential Gate (`math-oracle`, `seedgen`)**:
  - Added `--seed` offset support on `seedgen --export-corpus` (`export_stratified_corpus_offset`)
    and deterministic `v3_scale_corpus.json` (`4,913` disjoint cases at offsets
    `10_000` and `20_000`) plus `crates/math-oracle/tests/v3_scale_oracle.rs`.
  - Achieved **12,768 / 12,768 (100.0%)** exact symbolic agreement with SymPy
    1.14.0 (`0` disagreements across all 8 oracle suites).
- **Expanded Kani Bounded Model Checking (`math-core`, `docs/VERIFICATION-KANI.md`)**:
  - Extracted pure TCB decision gates in `verify/tcb_gates_v3.rs` wired directly
    into production verifiers (`trig_eq_verify`, `nonlinear_sys_verify`,
    `calc_verify_ext`, `laplace_table`, `decomp_verify`).
  - Added 7 new Kani harnesses in `kani_proofs/v3_tcb_proofs.rs`, fixed the loop
    unwind bound in `compositional_m3_proofs.rs`, and verified **32 / 32** Kani
    0.68.0 / CBMC 6.11.0 harnesses with `0` failures.

### Fixed
- **ODE IVP Equilibrium Exclusion (`math-core`, `seedgen`)**:
  - Cleared stale `excluded_values` in `engine/ode_ivp_solve.rs` when a first-order
    Cauchy IVP selects a valid singular equilibrium solution (such as `y = 0` for
    `y' = -k*y, y(0) = 0`), backed by regression test `ivp_first_singular_equilibrium_clears_excluded_value`
    and updated `m4_ode_first_ivp` planted truth.

### Verified Release Gates
- `make ci` (fmt, clippy `-D warnings`, modularity `<= 500 LOC`, full workspace
  tests, `matrix-check`): **PASS**.
- `make seedgen-audit`: **72/72 (100%)** methods hit, **145** active families,
  **0** hard/oracle/diversity/latency violations, 5,000-seed sweep **PASS**,
  **98.5%** (`3,091/3,139`) adversarial mutation kill rate.
- Real-world coverage: **2,636 active clean-room cases** across **189 subtopics**
  (`0` active failures, `0` overdue xfails, `0` granularity/teleport violations),
  **346 RU+EN `insta` golden walkthroughs**, **1,049/1,050 (99.9%, 0.0% teleports)**
  on the unfiltered real-problem benchmark.
- Fuzzing & UI: parser/protocol/M3/M4 fuzz & metamorphic suites **PASS**,
  `app/rust-bridge` **8/8 PASS**, Gradle `:shared:checkKotlinModularity` and
  `:shared:desktopTest` (including TeX typography/caret & 4-type 2D plot Skia
  galleries and live native-bridge rendering) **PASS**.

## [2.7.0] - 2026-12-08

Interactive 2D Graphing & Visual Geometry: deterministic fixed-point micro-unit
`PlotDataDto` payloads in `math-ffi` and hand-crafted Compose Multiplatform 2D
Canvas visualization in `app/shared` across Function Analysis, Conic Sections,
Definite Integrals / Area, and the Complex Argand Plane.

### Added
- **Deterministic 2D Plot Layer (`math-ffi`)**:
  - Added `dto_plot.rs`, `plot_builder.rs`, `plot_conic.rs`, and `plot_argand.rs`
    generating integer micro-unit (`1e-6`, `NaN`-free, `Eq`-comparable) `PlotDataDto`
    payloads attached optionally to `SolveResponse::plot` (`skip_serializing_if = "Option::is_none"`
    and omitted on `preview_only` requests).
  - Supports pole-split function curves with vertical/horizontal/oblique asymptotes
    and labeled extrema/intercepts/inflections; equal-aspect conics (circle, ellipse,
    parabola, hyperbola) with foci/vertices/asymptotes/directrix; signed definite-area
    shaded polygons with exact zero-crossing splits; and equal-aspect Argand vectors
    with modulus circles, argument arcs, and complex roots.
  - Added 6 end-to-end FFI contract tests in `crates/math-ffi/tests/plot_contract.rs`.
- **Hand-Crafted Interactive 2D Compose Canvas Plotter (`app/shared`)**:
  - Added `PlotDto.kt`, `PlotViewport.kt` (bounded zoom/pan, `1:1` equal-aspect lock,
    1-2-5 scientific grid steps), `PlotCanvasPrimitives.kt` (grid, axes + arrowheads,
    shaded polygons, exact circles, dashed asymptotes/directrices, discontinuity-safe
    curves, Argand vectors + argument arcs, clamped pill markers), and
    `InteractivePlotView.kt` (Material 3 card with pinch-zoom, drag-pan, double-tap
    reset, and `-` / `+` / `Reset` controls), integrated directly into `StepsScreen.kt`.
  - Added `InteractivePlotGalleryTest.kt` covering viewport geometry invariants,
    backward-compatible JSON serialization, headless Skia visual gallery renders
    across all 4 plot types in Light/Dark + EN/RU, and live end-to-end native
    `librustmath_bridge.so` solve-to-Canvas rendering.

## [2.6.0] - 2026-12-08

Higher Mathematics Pack: Cauchy-Euler ODEs, 3rd/4th-order constant-coefficient
linear ODEs, variation of parameters, 2×2 linear ODE systems, direct & inverse
Laplace transforms, `M^-1` matrix-inverse exponent fix, LU/QR/Gram-Schmidt/
nullspace/column-space decompositions, and +480 verified clean-room real-world
corpus cases (surpassing 2,500 active cases and 180 subtopics).

### Added
- **Extended ODEs, 2×2 ODE Systems & Laplace Transforms (`math-core`, `math-steps`, `math-oracle`, `seedgen`)**:
  - Raised `MAX_ODE_ORDER` to 4 and added step-by-step solvers for Cauchy-Euler
    equidimensional equations (`ode_cauchy_euler`, distinct/repeated/complex
    roots + IVPs), 3rd/4th-order constant-coefficient linear ODEs (`ode_higher`),
    variation of parameters (`ode_variation`), and 2×2 linear ODE systems
    (`ode_system`, `ode_system_eigen`, `ode_system_ivp` — real, repeated,
    defective, scalar, and complex eigenvalues + IVPs).
  - Added direct & inverse Laplace transforms (`FuncKind::{Laplace, InvLaplace}`,
    `MethodId::{LaplaceTransform, InverseLaplace}`, `m4_laplace`, `m4_laplace_inv`)
    supporting linearity, frequency shift `e^{at} f(t)`, `t^n` differentiation
    shift, partial fractions, and completing the square.
  - Added independent TCB verifiers `verify::ode_system_verify` (checking
    symbolic derivatives, IVPs, unknown-variable rejection, and mandatory
    integration constants on homogeneous systems) and `verify::laplace_verify` +
    `verify::laplace_table` (closed exact transform table verified forward and
    reverse, rejecting unsupported functions and accumulating multi-factor
    exponentials/powers safely), plus 5 verified YAML rules, RU+EN templates &
    theory cards, and `seedgen` families.
- **Matrix Inverse Exponent Fix & Linear Algebra Decompositions (`math-core`, `math-steps`, `math-oracle`, `seedgen`)**:
  - Fixed `matrix.rs` negative-integer folding so `{mat(...)^-1}` routes cleanly
    through `MethodId::MatrixInverse`.
  - Added `FuncKind::{Lu, Qr, Nullspace, Colspace}`, `DecompKind`,
    `MethodId::{MatrixLu, MatrixQr, MatrixSubspace}`, `m4_matrix_decomp` (LU
    with partial pivoting, exact Gram-Schmidt/QR, nullspace and column-space
    bases via RREF), and clean matrix/system text rendering in
    `math-steps::render_answer_text`.
  - Added independent TCB verifier `verify::decomp_verify` checking `step.after`
    directly (`P*A == L*U`, `Q^T*Q == I`, `Q*R == A`, `A*v == 0` with column
    dimension `width`, linear independence, and `step.args` consistency), 4
    verified YAML rules, RU+EN templates & theory cards, and `seedgen` families.
- **Real-World Coverage & Differential Oracle Expansion (`seedgen`, `math-steps`, `math-oracle`)**:
  - Added stage `v2.6.0 / V26` with **+480 active verified cases** across **24
    new subtopics** (**2,636 active cases / 189 subtopics**, `0` active
    failures, `0` overdue xfails, `0` granularity violations), regenerated
    `docs/TOPIC-COVERAGE.md`, added 24 RU+EN golden walkthrough snapshots
    (`realworld_walkthroughs_v26`), and verified **7,855/7,855** offline SymPy
    1.14.0 differential oracle agreement (**2,684/2,684** real-world cases).

## [2.5.0] - 2026-12-08

Calculus & Multivariable Analysis Pack: implicit and logarithmic
differentiation, multivariable gradient vectors, standalone Taylor and
Maclaurin polynomial expansion, trigonometric/Weierstrass/rationalizing
integral substitutions, iterated triple definite integrals, and +480 verified
clean-room real-world corpus cases.

### Added
- **Implicit/Logarithmic Differentiation, Gradient & Standalone Taylor (`math-core`, `math-steps`, `math-oracle`, `seedgen`)**:
  - Added `FuncKind::{Grad, Taylor}`, `MethodId::{DerivImplicit, TaylorExpand}`,
    `Obligation::{ImplicitDerivCheck, GradientCheck, TaylorCheck}`, and
    `PhaseId::TaylorExpand`.
  - Added step-by-step solvers (`m3_deriv_implicit`, `m3_deriv_ext`,
    `m3_taylor_cmd`) for implicit curves (`F(x, y) = G(x, y)`), logarithmic
    differentiation of `f(x)^{g(x)}` (with verified nested sub-proof),
    2D/3D multivariable gradients (`grad(f, x, y[, z])`), and standalone
    `taylor(f, x, x0, n)` / `maclaurin(f, x, n)` expansions via `taylor::series_at`.
  - Added independent TCB verifiers in `verify::calc_verify_ext` checking
    `H_x + H_y * y' == 0` with `H_y != 0`, componentwise `DerivativeCheck` with
    combined confidence for gradients, and both `P^(n+1)(x) == 0` (rejecting
    non-polynomial forgeries) and `P^(k)(x0) == f^(k)(x0)` for all `k = 0..=n`.
  - Added 3 verified YAML rules (`deriv_implicit`, `deriv_grad`, `taylor_expand`),
    RU+EN templates & theory cards, and `seedgen` families (`LADDER_VERSION = 13`).
- **Trigonometric, Weierstrass & Rationalizing Integral Substitutions + Triple Integrals (`math-core`)**:
  - Added `integrate_trig_sub` covering `sqrt(a^2 - u^2)`, `sqrt(u^2 + a^2)`,
    `sqrt(u^2 - a^2)`, `(a^2 +- u^2)^(3/2)`, and `1/(u^2 + a^2)^2` with linear
    shifts and completing-the-square normalization.
  - Added `integrate_weierstrass` covering tangent half-angle substitution
    `t = tan(u/2)` for `1/(a*sin + b*cos + c)` and rationalizing `u = sqrt(ax + b)`
    substitutions — all verified unchanged by `Obligation::AntiderivativeCheck`.
  - Generalized `definite.rs` recursive innermost-first reduction to arbitrary
    iterated definite integrals including triple integrals.
- **Real-World Coverage & Differential Oracle Expansion (`seedgen`, `math-steps`, `math-oracle`)**:
  - Added stage `v2.5.0 / V25` with **+480 active verified cases** across **24
    new subtopics** (**2,156 active cases / 165 subtopics**, `0` active
    failures, `0` overdue xfails, `0` granularity violations), regenerated
    `docs/TOPIC-COVERAGE.md`, added 24 RU+EN golden walkthrough snapshots
    (`realworld_walkthroughs_v25`), and verified **7,377/7,377** offline SymPy
    1.14.0 differential oracle agreement (**2,204/2,204** real-world cases).

## [2.4.0] - 2026-12-08

Advanced Algebra & Nonlinear Systems Pack: multi-solution 2×2 and 3×3 nonlinear
systems with independent tuple verification, biquadratic & reciprocal/palindromic
degree-4 polynomials, cubic/multi-base exponentials, irrational logarithmic
verification, interval-solution absolute-value equations, extended inequalities,
and +420 verified clean-room real-world corpus cases.

### Added
- **Multi-Solution Nonlinear Systems (`math-core`, `math-steps`, `math-oracle`, `seedgen`)**:
  - Added `Answer::SolutionTuples`, `MethodId::SystemNonlinear`,
    `Obligation::NonlinearSystemProof`, and `VerifyFailure::NonlinearTupleMismatch`.
  - Added step-by-step nonlinear system solvers (`m2_sys_nonlinear`,
    `m2_sys_nonlinear_forms`) covering circle+line, parabola+line, symmetric
    (`x + y = s, x*y = p` and `x^2 + y^2 = a, x*y = b`), difference-of-squares,
    identical-quadratic elimination, fractional systems with non-zero guards,
    3×3 linear+quadratic systems, irrational `QuadSurd` tuples, tangent
    double-root systems, and no-real-solution proofs.
  - Added independent TCB verifier `verify::nonlinear_sys_verify` substituting
    every constant tuple simultaneously into every original equation (rejecting
    corrupted, symbolic, or duplicate tuples and proving no-solution claims
    strictly without rubber-stamping), 4 verified YAML rules, RU+EN templates &
    theory cards, `render_tuples` rendering, and a `seedgen` family
    (`LADDER_VERSION = 12`).
- **Special Quartics, Extended Exponentials/Logarithms & Inequalities (`math-core`)**:
  - Added `m2_poly_special` solving biquadratic and reciprocal/palindromic &
    skew-palindromic degree-4 equations with exact `QuadSurd` roots.
  - Extended exponential equations (`transcendental_eq`) to cubic/degree-4
    substitutions (`8^x - k*2^x + ...`), degenerate common-factor forms
    (`4^x - 2^x = 0`), and different-base `a^(px+q) = b^(rx+s)`, backed by
    exact `b^(k*log_b(u)) = u^k` and affine-log normal-form verification in
    `verify::exact_eval_power`.
  - Extended logarithmic equations (`log_eq`) with base-change normalization
    (`log_4(x) + log_2(x) = 3`) and exact positive-`QuadSurd` log-sum
    verification (`log_b(u) + log_b(v) = log_b(u*v)`).
  - Added interval-solution absolute-value equations (`|x - 1| + |x + 2| = 3 -> [-2, 1]`)
    and empty-sum no-solution certification in `verify::ineq_verify` / `solution_sym`.
  - Extended inequalities to nested absolute values (`||x - 1| - 2| <= 3`),
    radical linear-RHS forms (`sqrt(x + 2) > x`), and fractional-base logs
    (`0 < b < 1`).
- **Real-World Coverage & Differential Oracle Expansion (`seedgen`, `math-steps`, `math-oracle`)**:
  - Added stage `v2.4.0 / V24` with **+420 active verified cases** across **20
    new subtopics** (**1,676 active cases / 141 subtopics**, `0` active
    failures, `0` overdue xfails, `0` granularity violations), regenerated
    `docs/TOPIC-COVERAGE.md`, added 24 RU+EN golden walkthrough snapshots
    (`realworld_walkthroughs_v24`), and verified **6,888/6,888** offline SymPy
    1.14.0 differential oracle agreement (**1,724/1,724** real-world cases).

## [2.3.0] - 2026-12-08

School & Exam Mathematics Coverage Pack: percentages, number theory (`gcd`,
`lcm`, `mod`, prime factorization), radical rationalization & nested denesting,
trigonometric equations & inequalities with verified periodic solutions,
1-variable inequality systems, extended literal formulas, standalone polynomial
long division, and +490 verified clean-room real-world corpus cases.

### Added
- **Arithmetic, Number Theory & Radical Simplification (`math-core`, `math-steps`, `app/shared`)**:
  - Added `FuncKind::{Percent, Gcd, Lcm, Mod, PrimeFactor}`, `UnaryOp::Percent`
    (synced across Rust & Kotlin display/LaTeX DTOs), Euclidean `gcd`/`lcm`,
    Euclidean `mod`, bounded prime factorization (`<= 10^12`), nested radical
    denesting, and binomial conjugate rationalization.
  - Added independent exact-integer verifier `verify::number_theory`
    (`Obligation::NumberTheoryCheck`) and 6 verified YAML rules with RU+EN
    templates and "Why?" theory cards.
- **Trigonometric Equations & Inequalities (`math-core`, `math-steps`, `math-oracle`, `seedgen`)**:
  - Added `Answer::PeriodicSet`, `Answer::PeriodicIntervalSet`, `PeriodicFamily`,
    `PeriodicInterval`, `MethodId::{TrigEquation, TrigInequality}`, and
    `Obligation::{TrigEquationProof, TrigInequalityProof}`.
  - Added step-by-step solvers for basic `sin`/`cos`/`tan`/`cot(kx + b) = a`,
    quadratic-in-trig (with Pythagorean normalization), homogeneous
    `a*sin + b*cos = 0`, auxiliary-angle `a*sin + b*cos = c`, `NoSolution`, and
    basic trigonometric inequalities, backed by independent TCB verification in
    `verify::trig_eq_verify`, 6 verified YAML rules, periodic span rendering,
    and a `seedgen` family (`LADDER_VERSION = 9`).
- **Systems of Inequalities, Literal Formulas & Polynomial Long Division (`math-core`, `math-steps`)**:
  - Added 1-variable inequality systems (`MethodId::InequalitySystem`,
    `Obligation::InequalitySystemProof`, independent TCB verifier
    `verify::ineq_sys_verify`) with intersected sign-chart domains.
  - Extended literal "solve for variable" formulas to handle `pi`/`e` positive
    constants, rational denominator clearing with non-zero guards, and
    single-radical squaring with non-negative guards.
  - Added standalone polynomial long division (`FuncKind::PolyDiv`, `polydiv`)
    producing quotient and remainder steps, plus 4 verified YAML rules with
    RU+EN templates and theory cards.
- **Real-World Coverage & Differential Oracle Expansion (`seedgen`, `math-steps`, `math-oracle`)**:
  - Expanded clean-room real-world corpora by **+490 active verified cases**
    across **22 new subtopics** (**1,256 active cases / 122 subtopics**, `0`
    active failures, `0` overdue xfails, `0` step-granularity violations),
    regenerated `docs/TOPIC-COVERAGE.md`, added 24 RU+EN golden walkthrough
    snapshots (`realworld_walkthroughs_v23`), and verified **6,429/6,429**
    SymPy 1.14.0 differential oracle agreement (`1,304/1,304` real-world
    multi-method checks).

## [2.2.0] - 2026-12-08

Universal verified step-expansion engine (`eval_chain`), textbook presentation
ordering, zero-teleport M1–M4 granularity pass, automated Step-Granularity CI
Gate in `seedgen`, and 3-level UI step detail selector (`Brief / Standard / Detailed`).

### Added
- **Universal Verified Step-Expansion Infrastructure (`math-core`, `math-steps`)**:
  - Added `engine::eval_chain` (`subst_eval_chain`, `arith_eval_chain`) producing
    stepwise substitution and arithmetic reduction chains (`formula -> substituted -> powers/roots -> products -> sums/fractions -> final`)
    with anti-oscillation display deduplication.
  - Updated `display_ast::order` and `ast::expr_display` to textbook polynomial
    and algebraic presentation order (descending degree, positive leading terms,
    rational-before-radical constant order, proper product sign parity) and
    populated meaningful derived `summary_spans` on `Conclusion` steps
    (`a = ..., b = ..., c = ...`, `D = 1 > 0 (2 real roots)`).
- **Zero-Teleport Granularity Across M1–M4 Solvers (`math-core`, `math-steps`)**:
  - **M1 Quadratics**: integer non-monic factoring `(2x + 1)(x - 2) = 0`, 3
    verified split-middle-term/grouping/factoring substeps, 3 verified
    completing-the-square substeps, accurate `divide_leading_coeff` rule
    titles, and full numeric substitution chains for discriminant `D` and roots
    `x_1, x_2`.
  - **M2 Equations & Linear Systems**: verified multi-step radical squaring
    substeps (`m2_radical_steps`), nested `SubProof(ReducedEquation)` on
    radical and rational equations before domain/extraneous root filtering, and
    2×2/3×3 Cramer determinant cofactor and ratio-division arithmetic chains.
  - **M3 Calculus & M4 Advanced**: stepwise FTC definite-integral endpoint
    chains, direct-limit substitution chains, 2×2/3×3 determinant cofactor
    chains, complex polar modulus and `i^2 = -1` arithmetic chains, vector dot
    and norm chains, and factorial/choose/permutation product chains (`n <= 8`).
- **Step-Granularity CI Gate & 3-Level UI Detail Switcher (`seedgen`, `app/shared`)**:
  - Added `tools/seedgen/src/eval_granularity.rs` rejecting collapsed
    formula-to-scalar chains, short 2×2/3×3 determinant chains, and missing
    composite M1/M2 substeps across all active real-world corpus cases and
    alternatives.
  - Added **Brief / Standard / Detailed** step-verbosity control in
    `StepsScreen` and Settings (`AppPersistence` schema `6 -> 7`).

## [2.1.0] - 2026-12-08

TeX-grade 2D formula typography, `MathAxis`-strict caret overhaul, native mixed
fractions end-to-end across editor, keyboard, and Rust core, and a 30+ formula
headless Skia visual & caret-geometry regression gallery.

### Added
- **Native Mixed Fractions End-to-End (`math-core`, `math-steps`, `math-ffi`, `app/shared`)**:
  - Added `FuncKind::Mixed` (`{mfrac({w},{n},{d})}`), `DisplayNodeKind::Mixed`
    (variant #23 across Rust & Kotlin DTOs + LaTeX exporter), verified
    `arith_mixed_to_improper` rule (101 rules & 101 verified theory cards) with
    a full 4-element intermediate calculation chain
    `2 1/3 -> (2*3 + 1)/3 -> (6 + 1)/3 -> 7/3`, proper negative mixed-number
    handling (`-2 1/3 = -7/3`), and mixed-fraction support inside arithmetic and
    equations.
  - Added `SolveRequest.mixed_answers` (`RenderOpts.mixed_answers`) and a
    Settings toggle (`AppPersistence` schema `5 -> 6`) formatting improper
    rational answers as mixed numbers (`2 1/3`, `-2 1/3`) on demand.
  - Added `MathNode.MixedFraction` (3 slots: `whole`, `num`, `den`) with smart
    preceding-integer promotion, 2D slot navigation & graceful backspace
    unwrapping, `KeyId.MIXED_FRACTION` on the Functions sheet and Fraction
    long-press popup, and `MixedFractionEditorTest.kt`.
- **TeX-Grade Math Typography & Vector Glyphs (`app/shared`)**:
  - Bundled MIT-licensed Computer Modern / KaTeX math fonts (`KaTeX_Main-*`,
    `KaTeX_Math-Italic`, shared between Android assets and Desktop resources)
    with italic math variables/Greek letters, upright digits/functions/operators,
    and TeX binary vs unary sign spacing.
  - Added `TexVectorGlyphs.kt`: tapered filled TeX crescent parentheses, TeX
    curly braces, weighted TeX radical `sqrt`, vector integral `∫`,
    `ScriptAttachLayout`, `OperatorWithLimitsLayout` (`lim` and `Σ` centered on
    `MathAxis`), `EvalBarAxisLayout`, and depth-scaled fractions in
    `DisplayFormulaView`.
- **Caret Overhaul & Skia Visual Gallery (`app/shared`)**:
  - Rewrote `buildRowCaretAnchors` in `FormulaRowView.kt` strictly around
    `MathAxis` so main-row carets never float into adjacent `Sup` scripts or
    sink into `Sub` scripts, synchronized geometry updates atomically, and added
    `TexTypographyAndCaretGalleryTest.kt` verifying 30+ nested formulas and
    exact caret-axis geometry in headless Skia.

## [2.0.0] - 2026-12-07

Complete verified human-steps release: semantic AST diff highlighting with
diagonal cancellation strikethrough, Tutor Focus Mode polish, "Open in Editor",
deterministic Unicode/Markdown/LaTeX solution export, lossless 22-node display
gate, and full M1–M5 quality verification.

### Added
- **Semantic AST Diff Highlighting (`math-core::display_ast::diff`, `math-steps`,
  `app/shared`)**:
  - Added `DiffRole::{Substituted, Cancelled}` and recursive `annotate_step_diff`
    wired into `math-steps::render` for every `StepKind::Transform` (top-level
    and nested substeps), handling multiset `Add`/`Mul` cancellation, common
    fraction factor cancellation, non-cancellation fraction evaluation,
    substitution-role tagging, and cell-level `Matrix` row-operation diffs.
  - Updated `DisplayFormulaView.kt` to paint role tints behind glyphs and render
    a crisp diagonal error-tinted strikethrough over `CANCELLED` terms via
    `Modifier.drawWithContent`, verified with pixel-level headless Skia tests
    (`DiffHighlightRenderTest.kt`).
- **Tutor Focus Mode, "Open in Editor", Multi-Format Export & Lossless Display Gate
  (`math-ffi`, `app/shared`)**:
  - Added `SolveResponse.editor_protocol` (Rust + Kotlin DTOs) echoing
    `request.protocol_input` on success and error responses, paired with
    `RustMathController.openInEditor` (guarded parse + `resetSolverModes()`) and
    a top-bar action in `StepsScreen.kt`.
  - Added `LinearProgressIndicator` in `FocusModeView.kt` and localized
    `"From:"` / `"Из:"` context headers above `beforeDisplay` in `StepCardView.kt`.
  - Added deterministic `SolutionExporter` and `LatexDisplayFormatter` exporting
    any solved method to **Unicode**, **Markdown**, and **LaTeX** across all 22
    `DisplayNodeKindDto` variants, exposed via an Export dropdown menu in
    `StepsScreen.kt`.
  - Removed all `TextToAstParser.parseForDisplay` calls on solver outputs across
    `LiveResultCard.kt`, `StepCardView.kt`, `StepsScreen.kt`, and `WhySheet.kt`,
    and added `LosslessDisplayGateTest.kt` verifying headless Skia rendering and
    LaTeX export of all 22 `DisplayNodeKindDto` variants in EN and RU.

### Fixed
- **Separable ODE Reciprocal & Exponential Divisors (`math-core::verify`, `engine`)**:
  - Extended `verify/ode_step_linear.rs::constant_roots` to recognize reciprocal
    (`base^(-k)`) and exponential (`e^(...)`) separable divisors as having zero
    finite roots (and canonicalized `f`, `g`, `inv_g` in `m4_ode_steps.rs`),
    fixing `dy/dx = -x/y` multi-step verification and bringing `m4_oracle` to
    **353/353** SymPy 1.14.0 agreement.

### Verified
- `make ci` (`fmt`, `clippy -D warnings`, `check_modularity.sh` 0 warnings,
  workspace tests, `make matrix-check --stage v2.0.0`): **PASS**.
- `make oracle` (SymPy 1.14.0): **6,019 / 6,019 (100.0%)** agreement across
  `m1_oracle` (101/101), `m2_oracle` (412/412), `m3_oracle` (260/260),
  `m4_oracle` (353/353), `m5_stratified_oracle` (3,792/3,792),
  `realworld_oracle` (881/881), and `seedgen_oracle` (220/220).
- `make seedgen-audit`: **60/60** methods hit, **80/100** rules hit
  (`unlisted = 0`, `stale_allow = 0`), **98.0%** mutation kill rate
  (`2,634/2,688`), and `0` latency violations (all tiers `p99 <= 5.9 ms`).
- Compose Multiplatform & JNI bridge: `app/rust-bridge` **8/8** contract tests +
  release `librustmath_bridge.so`, Gradle `:shared:checkKotlinModularity` +
  `:shared:desktopTest` **BUILD SUCCESSFUL**.

## [1.7.0] - 2026-12-07

Textbook-grade M4 advanced mathematics (ODEs, matrices/vectors, complex numbers,
combinatorics, finite sums, infinite/power series, conics, function analysis),
server-driven action picker & collapsible analysis accordion, global TCB
`NoOpTransform` ban & unconditional `steps[0].before` anchoring, and 100% M1–M4
Steps-First Real-World QA coverage (92/92 in-scope subtopics).

### Added
- **Compositional M4 Verifiers & Global TCB Hardening (`math-core::verify`)**:
  `OdeStepKind::{Algebraic, IntegratingFactor, Separate, IntegrateBothSides,
  ExpLift, CharPolyHomogeneous, Superposition}`, `Obligation::OdeStep`,
  `Obligation::SumStep`, bound `OdeCheck` relation checking, cross-step
  singular-solution completeness audit, `prior_bindings` propagation inside
  `verify_steps_at_depth` (`SubProof`), bound-index filtering in `Sum` domain
  checks, geometric-coefficient & shifted-endpoint power-series certificates,
  global `VerifyFailure::NoOpTransform` ban on `StepKind::Transform`,
  unconditional `steps[0].before` anchoring across all 60 methods, and
  non-commutative matrix product preservation in `chain_equiv.rs`.
- **Multi-Step ODE Solvers (`m4_ode_steps.rs`, `m4_ode_second_steps.rs`)**:
  per-class `ode::named_kernel` dispatch draining all 5 ODE rules from
  `RULE_ZERO_HIT_ALLOWLIST`, evaluated `IntegrateBothSides` + `ExpLift` for
  separable ODEs, integrating-factor traces for linear ODEs, exact/homogeneous/
  Bernoulli traces, verified quadratic-solver `SubProof(OdeCharPoly)`,
  `Superposition` for forced 2nd-order ODEs, and `SubProof(OdeIvp)` for IVPs
  (including uncanonicalized negative/rational initial conditions).
- **Multi-Step Matrix, Vector & Advanced M4 Solvers (`m4_matrix_*.rs`,
  `m4_complex_steps.rs`, `m4_series_conic_steps.rs`)**: cellwise matrix
  arithmetic, 2x2/3x3 cofactor determinant expansion, Gauss-Jordan matrix
  inverse (`AugmentIdentity` → `RowOp` → `[I | A⁻¹] → A⁻¹` including `A^(-1)`
  power form) with augmented dividers on both step sides and readable `[[...]]`
  plain-text matrix summaries, row-reduction rank, `SubProof(EigenCharPoly)`,
  expanded vector dot/cross/norm, multi-step complex add/sub/mul/div/polar/
  quadratic roots, split factorial vs choose/perm kernels draining
  `comb_choose_perm_eval` from `RULE_ZERO_HIT_ALLOWLIST`, binomial expansion,
  `SumStep` finite sums, `SubProof(SeriesTestLimit)` convergence & power-series
  radius/interval traces, conic invariants & completing the square, and
  `y = f(x)` dependent-target resolution in `functions.rs` + `oracle_m4.py`.
- **Server-Driven Action Picker & Collapsible Sections (`math-ffi`, `app/shared`)**:
  expanded `available_actions` chips (matrix inverse/rank/eigen/det, binomial
  expansion `2..=12`, function analysis, conic classification, polar form,
  complex roots) on both success and `NeedsAssumption` responses, plus the
  collapsible Compose Multiplatform `StructuredSectionsView` accordion with 8
  FFI contract tests and 4 headless Skia UI tests.
- **M4 Real-World Corpus & Golden Walkthroughs (`seedgen`, `math-steps`)**:
  clean-room `tools/seedgen/corpora/realworld_m4.json` (**201 active cases**
  across all **22/22 M4 subtopics**, `0` xfail `<= v1.7.0`, 3 `v2.1+` OOS
  guards), `families/m4_extra.rs` (`LADDER_VERSION = 8`), regenerated
  `m5_stratified_corpus.json` (**3,792/3,792** SymPy 1.14.0), **881/881**
  `realworld_oracle` SymPy 1.14.0 agreement, `docs/TOPIC-COVERAGE.md` synced to
  `--stage v1.7.0`, and **80 new RU+EN M4 golden walkthrough snapshots** (250
  total M1–M4 walkthroughs, zero churn in M1–M3).

## [1.6.0] - 2026-12-07

Textbook-grade M3 calculus (compositional step verifiers, multi-step
derivatives/limits/integrals/areas, multi-method limit & integral cascades, and
symbolic trigonometric identities) with 100% M3 Steps-First Real-World QA
coverage.

### Added
- **Compositional M3 Verifiers & TCB Hardening (`math-core::verify`)**:
  `IntegralSubst::{Forward, Backward}`, `LimitStepKind::{Algebraic, LHopital,
  Subst, ExpLogLift}`, and `Obligation::{TrigIdentity, DerivStep, IntegralStep,
  AntiderivativeBackSubst, LimitStep, FtcEvalBar}` with independent verifiers
  (`verify/calc_step*.rs`, `verify/domain_check_{imply,const}.rs`,
  `verify/trig_equiv_{identities,radicals}.rs`, `verify/limit_infinity_class.rs`),
  fail-closed obligation fallbacks, cross-multiplied radical equivalence
  (`conjugate_poly_equiv`), exact asymptotic infinity dominance, recursive
  substitution unfolding, Kani compositional proofs, and adversarial soundness
  gates (`verify_v16_{gates,soundness}.rs`).
- **Textbook M3 Trig Identities & Multi-Step Derivatives (`m3_trig.rs`, `m3_deriv.rs`)**:
  atomic multi-step `commit_outcome` with full `CommitSnapshot` rollback,
  `deriv_rules::differentiate -> Result<(Expr, Vec<Constraint>), Unsupported>`,
  symbolic Pythagorean/parity/cofunction/double-angle identities with pole
  guards, exact special/inverse/reciprocal trig with zero no-ops, recursive
  linearity/product/quotient/chain differentiation, and higher-order derivatives
  with `SubProof(HigherOrderDeriv)`.
- **Multi-Step Limits & Multi-Method Limit Cascades (`m3_limit_{steps,forms}.rs`)**:
  removed pre-canonicalization in `classifier_m3.rs`, anchored all 4 limit
  methods, enabled full `Proved` multi-method cascades across `LimitAlgebraic`,
  `LimitLHopital`, and `LimitTaylor` (`preview_only = false`), factor-cancel
  `0/0`, conjugate radicals, highest-power `∞/∞`, multi-round L'Hôpital
  (`e^x/x² → +∞`), `1^∞` `ExpLogLift`, and finite Taylor expansions with
  `IndeterminateForm` lines.
- **Multi-Step Integrals, Area Splits & Multi-Method Integral Cascades (`m3_int_steps.rs`, `m3_def_area_steps.rs`)**:
  anchored all 7 integral/area methods, enabled full `Proved` multi-method
  cascades across `IntegralSubstitution`, `IntegralByParts`, and
  `IntegralPartialFractions`, forward/back `u`-substitution, strict IBP with
  `SubProof(IntegralRemainder)` and cyclic `sin(ax)·cos(ax)` / `e^(ax)·sin(bx)`,
  partial fractions with `SubProof(PartialFracSystem)`, definite/improper FTC
  (`SubProof(DefinitePrimitive)` → `FtcEvalBar` with unshifted user-facing
  primitives), iterated double integrals, and area splitting at rational,
  trigonometric, and irrational zeros.
- **M3 Steps-First Real-World QA Gate (`100%` M1–M3 Coverage)**:
  **216 active clean-room M3 cases** across **24/24 M3 subtopics** (`0` xfails,
  28 multi-method limit/integral rubrics), **680/680** multi-method SymPy 1.14.0
  agreement (`realworld_oracle`), 3 new M3 `seedgen` families
  (`m3_extra.rs`, `LADDER_VERSION = 7`, **3,789/3,789** M5 SymPy agreement),
  **110 RU+EN `insta` M3 golden walkthroughs**
  (`realworld_walkthroughs_m3_{deriv,limit,int}.rs`), and synced
  `docs/TOPIC-COVERAGE.md` (`make matrix-check` at `--stage v1.6.0`).

## [1.5.0] - 2026-12-07

Textbook-grade M2 algebra (equations, expressions, inequalities with verified
`SignChart`, parametric `ParametricTree` case splits, and 5-method `Ax = b`
linear systems), 1D Compose Multiplatform `NumberLineSignChartView` Canvas, and
100% M2 Steps-First Real-World QA coverage.

### Added
- **Matrix Step & M2 Verifier Gates (`math-core::verify`)**:
  `MatrixStepKind::{AugmentIdentity, AugmentSystem, RowOp, ExtractSystem}` and
  `Obligation::MatrixStep` with `verify/matrix_step.rs` (exact `Rat` RREF fast
  path up to width 10), `[I | A⁻¹] → A⁻¹` inverse verification in
  `matrix_verify.rs`, exact same-base constant-log verification
  (`domain_filter_log.rs`), constructive `NonZero`/`NonNegative` symbolic
  guards, signed rational-exponent logarithms with bounded factorization,
  two-radical empty-set certification (`two_sqrt_equation_empty`),
  parameter-assumption coverage (`sym_covers` + `violated_constraint`), and
  strict `before = substituted` parametric branch chaining.
- **Textbook M2 Equations, Expressions, Inequalities & Parametric Solvers**:
  `collect_domain` migrated to `Conclusion + DomainGuards` (including
  `InequalitySignChart` and `ExponentialEqStandard`), `RootChecks` with LHS/RHS
  evaluations, two-radical difference isolation (`m2_radical_filter.rs`),
  multi-step higher-degree polynomial factorization with `ZeroProduct` case
  splits (`m2_higher_poly.rs`), scaled & quadratic-in-`b^x` exponential solving,
  sound negative-RHS `AbsSplit`, `CaseSplit(ParametricTree)` across all 3
  parametric builders, and verified `StepDetail::SignChart` (`m2_sign_chart.rs`).
- **5-Method Textbook Linear Systems in `Ax = b` Form**:
  clean `Ax = b` standard-form normalization (`systems_methods.rs`,
  `m2_sys_steps.rs`, `m2_sys_proof.rs`) with distinct verified steps for
  `SystemGaussian` (`MatrixStep` RREF + augmented matrix dividers in
  `math-steps`), `SystemSubstitution` & `SystemElimination`
  (`SubProof(SystemEliminated)`), `SystemCramer` (`CalcKind::Det`), and
  `SystemMatrixInverse` (`SubProof(SystemMatrixInv)`).
- **1D Sign-Chart Canvas & M2 Detail UI (`app/shared`)**:
  topologically spaced vector `NumberLineSignChartView.kt`, localized
  `RootCheckView.kt`, `ConditionalBranchesView.kt`, recursive `CaseSplitBody`
  depth guards in `StepCardView.kt`, RU/EN labels in `UiStrings.kt`, and 6
  headless Skia tests (`M2StepDetailRenderTest.kt`).
- **M2 Steps-First Real-World QA Gate (`100%` M2 Coverage)**:
  **224 active clean-room M2 cases** across **28/28 M2 subtopics** (`0` xfails,
  including 16 full 5-method linear system rubrics), **430/430** multi-method
  SymPy 1.14.0 agreement (`realworld_oracle`), 3 new M2 `seedgen` families
  (`LADDER_VERSION = 6`, **3,789/3,789** M5 SymPy agreement), **40 RU+EN `insta`
  M2 golden walkthroughs** (`realworld_walkthroughs_m2_{eq,ineq,sys}.rs`), and
  synced `docs/TOPIC-COVERAGE.md` (`make matrix-check` at `--stage v1.5.0`).

## [1.4.0] - 2026-12-07

Structured verified `StepDetail` and recursive `substeps` end-to-end, hardened
TCB/verifier gates, textbook-grade M1 algebra (arithmetic, linear, and 4-method
quadratics with zero visual no-ops), and 100% M1 Steps-First Real-World QA
coverage.

### Added
- **Solve-Preserving Conversion & Structured `StepDetail` (`math-core::ast`)**:
  `to_expr_for_solve` across all solver entry points keeping reducible and
  negative-denominator integer fractions open for step-by-step reduction,
  `ast/phase.rs` (`ApplyVieta`, `CompleteSquare`), normative `ast/detail.rs`
  (`StepDetail`, `SubProof`, `CaseSplit`, `CalcLine`, `DomainGuardItem`,
  `RootCheckItem`, `SignInterval`), `Step.{detail, substeps}`, and recursive
  `StepReport::{passed, effective_confidence}`.
- **Independent Detail & Hardened TCB Verifier (`math-core::verify`)**:
  `verify/chain_equiv.rs`, `verify/detail/{mod,calc,domain,subproof,cases,roots,sign_chart}.rs`
  with threaded `prior_bindings`, step-0 anchoring on M1 textbook methods,
  two-tier `StepKind::Conclusion` gate, recursive `Opaque` rejection, constant-exponent
  `domain_check` hardening, 1D `check_root_isolation`, and expanded Kani TCB gates.
- **Textbook M1 Engine & 4-Method Quadratics (`58 → 60` methods, `96 → 100` rules)**:
  `runner_commit.rs` with visual no-op rejection, `flatten_assoc`, `matcher.rs`
  bounded n-ary search (`MAX_NARY_VISITS`), textbook arithmetic fraction/LCM/root
  chains (`steps_m1_arith.rs`, `steps_m1_m2.rs`), 7-rule linear solver (`m1_linear*.rs`),
  and 4-method quadratic engine (`m1_quad*.rs`: `QuadraticFactoring` with
  `CaseSplit(ZeroProduct)` + `FactorBranch`, `QuadraticFormula`, `QuadraticVieta`,
  `QuadraticCompletingSquare`), 4 new YAML rules, and 4 verified RU/EN theory cards.
- **End-to-End Detail Rendering, FFI Wiring & M1 QA Gate**:
  `math-steps` (`card_detail.rs`, `render_step_detail.rs`, fail-closed catalog
  with `linear_isolate`), `math-ffi` (`api_map_detail.rs`), recursive
  `seedgen` AST witness/no-op/variable-leak/rule-coverage walkers, **125 active
  clean-room M1 cases** across **18/18 M1 subtopics** (`0` xfails), **153/153**
  multi-method SymPy 1.14.0 agreement, **20 RU+EN `insta` golden walkthroughs**,
  5 new M1 `seedgen` families (`LADDER_VERSION = 5`), and synced
  `docs/TOPIC-COVERAGE.md`.

## [1.3.0] - 2026-12-07

Frozen FFI DTO v2, Presentation-Only Display AST (`display_ast`), Lossless 2D
`DisplayFormulaView` / `TextSpansView` rendering, Progressive Disclosure UX,
Honest "Why?" Theory Cards, and Steps-First Real-World QA Matrix infrastructure.

### Added
- **Presentation-Only Display AST (`math-core::display_ast`)**: 22 struct-only
  `DisplayNodeKind` variants with `#[serde(tag = "k")]`, textbook ordering,
  numeric root sorting with big-integer fallback, `EndpointDto`/`IntervalItemDto`,
  and modularity guards keeping `display_ast` out of `verify/`.
- **Single-Pass Verification & Preview Fast Path**: `StepKind::{Transform, Conclusion}`,
  `Confidence::combine`, `Opts::with_preview_only`, `Solution.alternative_eligible_count`,
  `AlternativeReport`, `solve_with_report`, and tightened `check_answer` /
  `implication_closure`.
- **Didactic Render v2 (`math-steps`)**: `TextSpan`, `PropertySection`,
  `ConditionalBranchCard`, `render_solution_with_report`, `render_preview_with_report`,
  honest `Numeric` confidence labels, deduplicated `theory_cards`, and 2D
  `formula_spans` + verified non-degenerate examples across all 96 theory cards.
- **Frozen FFI DTO v2 (`math-ffi` & Kotlin `app/shared`)**: `DisplayAstDto`,
  `StepDetailDto`, isolated `FfiJson`, `available_actions` hints, `AppPersistence`
  schema v5 (`expandAllSubstepsByDefault`), and `:shared:checkKotlinModularity`.
- **Read-Only 2D Math Renderer & Progressive Disclosure UI**: shared read-only
  layout primitives (`MatrixDelimitedGrid`, `SystemDelimitedStack`,
  `HeadWithSubscriptLayout`), `DisplayFormulaView` covering all 22 display node
  variants, `TextSpansView`, decomposed `RustMathController` (`SolverModeController`
  + `LiveSolveCoordinator` with 8-entry LRU and preview-to-full upgrade),
  decomposed `StepsScreen` (`StepCardView`, `FocusModeView`, `WhySheet`), and
  expandable substeps/details settings toggle.
- **Steps-First Real-World QA & Coverage Matrix**: rubric evaluator,
  `tools/seedgen/corpora/topic_matrix.json` (100 subtopics), auto-generated
  `docs/TOPIC-COVERAGE.md` (`make matrix-check` wired into `make ci`), and
  multi-method SymPy 1.14.0 oracle harness (`crates/math-oracle/tests/realworld_oracle.rs`).

### Changed
- Pruned 2,957 unused stub entries from `crates/math-steps/data/explanations.json`,
  leaving 244 live verified RU/EN explanation keys.
- Hid internal `rule_id` identifiers from the user-facing `WhySheet` footer.

## [1.2.0] - 2026-12-06

2D Formula Editor & Math Keyboard Redesign across the Compose Multiplatform
Android/Desktop application, backed by a cross-language Rust↔Kotlin protocol
contract and a 1,200-session editor fuzz suite.

### Added
- **Cross-Language Protocol Contract (`protocol_contract.json`)**: 64-case
  shared corpus validated on both Rust (`math-core`) and Kotlin (`shared`)
  covering fractions, radicals, trig powers/inverses, derivatives, integrals,
  limits, summations, binomials, matrices, piecewise/systems, and ODE/IVP
  notation.
- **Zero-Jitter 2D Formula Canvas & Hit-Testing**: `CaretMap` Voronoi touch
  hit-testing, hysteresis `FormulaFontScaler`, smooth caret viewport
  auto-scroll, overlay-only selection/caret chrome with zero layout shift, and
  redesigned `LiveResultCard`.
- **3-Sheet Zero-Dead-Zone Math Keyboard (`123` / `ƒ` / `abc`)**: constant
  height across sheets, flick-up shortcuts, press-slide-release popups, a 40dp
  contextual top strip, 2D `◀ ↕ ▶` caret trackpad, accelerating Backspace, and
  contextual `⏎`.
- **Structured Formula AST v2 & 3-Pass Mathematical Layout**: `Sup`/`Sub`,
  unified `Root`/`IntegralNode`, `Binom`, `MatrixNode`, cached `RowAnalyzer`,
  fluid and ghost parentheses, inline canvas `+` pills for matrix/system
  expansion, and fail-closed v1-to-v2 persistence migration.
- **Prefix Heads & Scoped Notation**: `FuncHead`, `DerivHead`, `LimitHead`, and
  `SigmaHead` with implicit argument capture, `sin²`/`sin⁻¹` head powers,
  mirrored `dⁿ/dxⁿ` notation, ODE/IVP scope resolution, scoped `e`/`i`, and
  localized RU/EN mathematical function notation (`tg`/`ctg`/`arctg`).
- **Smart Input, Backspace Table, Hardware Keys & Smart Paste**: relation
  auto-exit, ephemeral linear slots with outer-paren stripping, two-sided smart
  operator replacement, complete structured Backspace rules, hardware auto-names
  with AltGr guard, collapsible hardware key strip, and structured smart paste.
- **Balanced Selection, Atomic `MoveRange`, Smart Undo & Benchmarks**: always-
  balanced selection with teardrop touch handles and desktop mouse drag-select,
  font-scale-aware floating action bar, atomic `MoveRange` drag-and-drop with
  stationary long-press guard, Smart Undo coalescing, a 45-case
  `EditCostBenchmarkTest` suite, and a 1,200-session randomized editor fuzz
  suite (~60,000 commands) enforcing strict Undo and caret invariants.

### Fixed
- **Single-Flight Live Solve & Serialization**: eliminated stale-response races
  during rapid editing and fixed 15 protocol serialization edge cases across
  Rust and Kotlin.

### Changed
- Workspace and bridge crate versions bumped to `1.2.0`; Android release
  metadata bumped to `versionCode = 4`, `versionName = "1.2.0"`.

## [1.1.0] - 2026-12-06

Post-v1.0 Formal TCB Hardening: bounded model checking with Kani 0.68.0 /
CBMC 6.11.0 scoped strictly to the compact `math-core` Trusted Computing Base
(23/23 harnesses `VERIFICATION:- SUCCESSFUL`, zero runtime dependencies added).

### Added
- **Kani TCB Proof Suite (`crates/math-core/src/kani_proofs/`)** compiled only
  under `#[cfg(kani)]` with zero runtime overhead:
  - `ord_proofs.rs` (5 harnesses): total-order axioms (reflexivity,
    antisymmetry, transitivity, `PartialOrd`/`Eq` consistency) on `Expr::Int`
    leaves, depth-2 `Rel`/`Limit` composites, cross-rank ordering, and
    injective rank mapping across all 19 `Expr` variants.
  - `parser_proofs.rs` (7 harnesses): panic-freedom, UTF-8 boundary validity,
    and strict forward progress for `lexer::scan_token`, `split_number_prefix`,
    pairwise-disjoint token classifiers (`is_number`/`is_identifier`/`is_greek_command`),
    `infix::precedence`/`operator_type`, and full-`usize` `MAX_PARSE_DEPTH`
    enforcement.
  - `domain_proofs.rs` (4 harnesses): `Interval::bounds_valid` infinity
    rejection across all 16 bound combinations, `Domain` constraint-implication
    lattice soundness (reflexivity, transitivity, pole-exclusion preservation),
    domain-extension monotonicity, and constructor invariants.
  - `verify_proofs.rs` (7 harnesses): `EqScale` zero-factor and unguarded
    symbol rejection, `RootIsolation` structural shape and bounded-integer
    linear/quadratic Vieta soundness, `NoSolutionProof` constant-identity,
    base-set, and quadratic-discriminant soundness, `calc_gate` anti-downgrade,
    and `Opaque` rejection.
- **Compact TCB Gate Module (`crates/math-core/src/verify/tcb_gates.rs`)**:
  centralizes the core obligation decision predicates invoked directly by
  `verify/obligations.rs` and `verify/solution_sym.rs`.
- **`make kani` target** and **`docs/VERIFICATION-KANI.md`** proof catalog.

### Fixed
- **Zero-multiplicity root loophole in quadratic Vieta (`verify/tcb_gates.rs`)**:
  `check_quadratic_vieta` now explicitly rejects any `Root` entry with
  `multiplicity == 0` via `root_isolation_shape_ok`, pinned by both Kani and an
  adversarial regression test in `crates/math-core/tests/verify_adversarial.rs`.
- **Allocation-free lexer scanner & byte-loop number check**: extracted
  `lexer::scan_token` without `core::fmt` or Boyer-Moore substring search and
  simplified `keywords::is_number` to a direct byte scan.

### Changed
- Workspace and bridge crate versions bumped to `1.1.0`; Android release
  metadata bumped to `versionCode = 3`, `versionName = "1.1.0"`.
- Added `[workspace.lints.rust] unexpected_cfgs` allowlist for `cfg(kani)`.

## [1.0.0] - 2026-12-06

Milestone 5 release quality: textbook-grade intermediate steps, precedence-aware
rendering, a 3,201-key RU/EN catalog, a verified "Why?" card for every built-in
rule, metamorphic and fuzz evidence, and a 5,136-case offline SymPy 1.14.0
differential gate. No mathematics, rules, IR nodes, methods, obligations,
locales, seedgen families, or tiers were added.

### Added
- **M5-01 — Precedence-aware display.** `Expr::Display` is split into
  `ast/expr_display.rs` and `ast/expr_display/{prec,factors,calc,m4}.rs`.
  Subtraction renders as ` - |term|`, additive product factors are
  parenthesized (`(x - 3)(x - 2)`), juxtaposition is used only where
  unambiguous, and powers, radicals, complex values, matrices, and ODE calls
  stay parser-round-trip safe. Pinned by a 303-case exact golden corpus and
  display round-trip tests.
- **M5-02 — Theory-card contract.** New `math-steps` `TheoryCard` /
  `TheoryCatalog` with strict deserialization, duplicate and unknown-rule
  rejection, exact `ARGn` parity, and a direct rule-match + `verify_step`
  micro-example check. Cards are embedded at compile time; `StepCard` gains
  additive `why: Option<TheoryCard>` and `StepCardDto` gains
  `serde(default) why: Option<TheoryCardDto>`.
- **M5-03 / M5-04 — Textbook step depth.** Explicit coefficient,
  discriminant, formula, common-denominator, sign-chart, system-elimination,
  calculus, matrix, conic, series, function, and ODE rewrites across all
  M1–M4 solvers and alternative methods. Every new step carries an existing
  obligation and passes independent verification; final answers are unchanged.
- **M5-05 — Catalog and theory content.** 3,201 RU/EN explanation keys with
  exact arity and placeholder parity, plus 96 theory cards (one per built-in
  rule) with verified micro-examples.
- **M5-06 — FFI and UI wiring.** `TheoryCardDto` round-trips through
  `math-ffi`; the Compose Multiplatform Android/Desktop UI renders localized
  RU/EN "Why?" cards with a step-text fallback.
- **M5-07 — Metamorphic suite.** More than 1,500 property comparisons across
  all 58 methods (equation scaling, term/row reordering, `A * A^-1 = I`, FTC
  round-trip, variable renaming, sign flip, scalar factors) at 100% pass.
- **M5-08 — Parser and keyboard fuzzing.** New non-workspace `fuzz/` crate
  with `parse_protocol`, `protocol_to_expr`, `keyboard_lexer_infix`, and
  `display_roundtrip` targets; a 545-input deterministic regression corpus;
  a 10,000,000-execution release campaign with zero panics, overflows, hangs,
  or budget bypasses; 70,000 M4 fuzz cases and 10,000 M3 integrand checks.
- **M5-09 — Oracle and seedgen audit.** 3,790 stratified M5 cases added to the
  existing 1,346 M1–M4 and seedgen cases for a 5,136-case corpus at 100%
  SymPy 1.14.0 agreement with zero unexplained disagreements.
  `make seedgen-audit` reports 58/58 method coverage, 98.2% mutation kill,
  zero open gaps, and an unchanged immutable `T0..T8` ladder.
- **M5-10 — Release documentation.** README, architecture, rules, known gaps,
  changelog, workspace/bridge versions, and the Android release metadata are
  updated for `v1.0.0` (`versionCode = 2`).

### Changed
- Workspace and bridge crate versions are `1.0.0`; the Android release build
  reports `versionName = "1.0.0"`.
- Display strings and snapshots may differ from `v0.4.0` in formatting only;
  `method_id`, `answer`, `verified`, and `confidence` are unchanged.

### Verified
- **AC-1**: 303-case display corpus exact, no `+ -`, no unparenthesized
  additive product factor, 100% parse round-trip.
- **AC-2**: depth sequences for 58/58 methods; every new step independently
  verified; no final-answer changes.
- **AC-3**: 3,201 catalog keys, exact RU/EN `ARGn` parity, 96/96 theory cards
  with verified micro-examples.
- **AC-4**: `TheoryCardDto` round-trip and RU/EN Why rendering with fallback.
- **AC-5**: 1,500+ metamorphic comparisons at 100% pass.
- **AC-6**: 10,000,000 fuzz executions, zero panics/overflows/budget bypasses,
  deterministic corpus green.
- **AC-7**: 5,136 oracle cases at 100% agreement, zero unexplained; the
  original 1,346 cases remain at 100%.
- **AC-8**: `make seedgen-audit` green at 58/58, zero open gaps, passing p99
  budgets, 98.2% mutation kill, unchanged `T0..T8` digest.
- **AC-9**: `make ci`, `make deny`, `make oracle` (5,136 cases), `make seedgen-audit`,
  `make bench`, zero-`.py` Android release-bundle verification, and full workspace +
  bridge + Compose Multiplatform desktop tests all pass with zero modularity warnings.

## [0.4.0] - 2026-12-06

Milestone 4 Rust core: advanced topics and differential equations (complex
numbers, combinatorics, matrices and vectors, finite sums and series, conics,
function properties with graph sampling, and first/second-order ODEs), with a
353-case offline SymPy 1.14.0 differential gate, M4 Criterion budgets, and the
additive `allow_complex` transition from the M1-M3 `complex_roots: M4` gate.

### Added
- Complex engine: exact rectangular arithmetic, `Re`/`Im`/`Conj`/`Arg`,
  special-angle polar/exponential certificates, and factorable complex
  polynomial roots over `C`.
- Combinatorics engine: bounded `factorial`, `choose`, `perm` and binomial
  expansion over the exact integer type.
- Matrix/vector engine: exact entry-wise arithmetic, determinant, inverse,
  rank, characteristic polynomial, eigenpairs for degree-`<= 2` characteristic
  factors, and vector dot/cross/norm.
- Sums/series engine: closed-form finite sums, telescoping and geometric sums,
  a convergence battery, and power-series radius plus endpoint-checked interval.
- Conic engine: `(\delta, \Delta)` invariant classification, completing the
  square, exact rotation handling, and center/foci/vertices/eccentricity/
  asymptotes/directrices extraction.
- Function-analysis engine: domain, intercepts, parity, asymptotes,
  critical/inflection points, extrema, and deterministic fixed-point graph
  sampling within `MAX_GRAPH_SAMPLES`.
- ODE engine: first-order separable/linear/Bernoulli/homogeneous/exact forms,
  constant-coefficient second-order equations with polynomial/exp/trig
  right-hand sides, initial-value application, and singular/excluded-value
  bookkeeping.
- Independent M4 verifier modules (`verify/{complex,comb,matrix,series,conic,
  func,ode}_verify*.rs`) and the 24 M4 YAML rules across seven packs.
- `math-oracle` M4 wire encoding for sums, matrices, determinants, function
  calls, combinatorics/complex functions and every M4 answer shape, plus a new
  `oracle_m4.py` symbolic comparator.
- 353-case M4 differential corpus (`complex` 49, `combinatorics` 53,
  `matrices_vectors` 63, `sums_series` 40, `conics` 41, `function_properties`
  42, `odes` 65) and the `m4_oracle` test gate (`>= 280` cases, `>= 40`/topic,
  `>= 98%` agreement, zero unexplained disagreements).
- `crates/math-core/benches/m4_budgets.rs` with representative M4 Criterion
  benchmarks and explicit `<= 30 ms` p99 budgets across all seven topics.
- `docs/RULES.md` now documents the 24 M4 rules; `docs/known-gaps.md` records
  the exact M4 non-goal reason strings; M1-M3 and seedgen oracle gates remain
  green.

### Changed
- `allow_complex` (CLI `--complex`) is now an additive behavioral transition:
  complex polynomial roots are returned instead of the former
  `complex_roots: M4` gate. `--polar` implies complex polar form without
  requiring `--complex`.

### Verified
- `cargo fmt --all -- --check`, `cargo clippy --workspace --all-targets --
  -D warnings`, `./tools/ci/check_modularity.sh`, `cargo test --workspace`,
  `cargo test -p math-oracle` (**M1 101/101, M2 412/412, M3 260/260,
  M4 353/353, seedgen 220/220 — zero unexplained disagreements**), and
  `cargo bench -p math-core --no-run` with M4 p99 budgets below `30 ms`.

## [0.3.0] - 2026-12-05

Milestone 3 Rust core: verified single-variable calculus (trigonometry,
derivatives, limits, indefinite/definite/improper/iterated integrals and area
under curves) with strict `Confidence::Numeric` honesty, a 10,000-integrand
fuzz & 2,400-mutation soundness gate, and 100% offline SymPy 1.14.0 agreement.

### Added
- Exact trigonometric, inverse-trigonometric, hyperbolic, degree and `sign`
  canonicalization across all 16 special quadrant angles, preserving poles and
  never applying domain-dropping folds.
- Independent M3 verifier (`verify/{diff,trig_equiv,trig_equiv_angles,domain_check_m3,numeric_eval,numeric_interval,numeric_scan,limit_infinity,calc_verify}.rs`):
  symbolic differentiation, exact circular/hyperbolic identity reduction,
  adaptive Gauss-Legendre quadrature, Sturm + IVT interior-singularity scanner,
  strict symbolic-only `Confidence::Proved` gating and `FalseProvedDowngrade`
  enforcement.
- Symbolic differentiation engine (1st..6th order, `derivation_diff`,
  `derivation_prime`, `derivation2_prime`, `--deriv-order`, logarithmic
  differentiation for `x^x`, exact `|x|` domain guard).
- Limits engine: direct domain-safe evaluation, algebraic factoring &
  rationalization, formal Taylor series expansion, exact L'Hopital rounds,
  asymptotic leading-term analysis at `±∞`, one-sided poles and `DoesNotExist`.
- Indefinite integration engine: table + linearity, linear & general
  u-substitution, LIATE integration by parts (including cyclic `e^(ax)*sin/cos`
  and trig powers), exact rational partial fractions (distinct/repeated linear
  and irreducible quadratics for both positive and negative discriminants),
  and deterministic `C`/`C1`/`C2` constant collision avoidance.
- Definite, improper, `EvalBar`, rectangular iterated double integrals and
  geometric area under curves (`--area` / `area_mode`, exact polynomial/surd
  and trig zero splitting).
- CLI `--area` and `--deriv-order <N>` flags, structured M3 JSON AST encoding,
  RU/EN localized `confidence_label` badges in `math-steps` (`Numerically
  checked` / `Проверено численно`, never claiming proof for `Numeric`), and
  backward-compatible M3 DTOs in `math-ffi`.
- Flagship soundness gate: 10,000 deterministic randomized integrands (**0
  panics**, **0 false `Confidence::Proved`** labels, 98.9% symbolically proved)
  and 2,400 categorized adversarial mutations + 50 interior-pole FTC attacks
  rejected at 100%.
- 260-case M3 calculus corpus and offline SymPy 1.14.0 comparator
  (`crates/math-oracle`), plus 5 M3 latency budgets (`325–611 µs` p99 vs `30 ms`
  limit; release binary peak RSS `5.73 MiB`).
- `docs/RULES.md` updated for all 72 built-in YAML rules across 14 packs and
  `docs/known-gaps.md` updated with M3 oracle results and scope boundaries.

### Verified
- `make ci` (0 clippy warnings, 0 modularity warnings, 2,347 workspace tests),
  `make oracle` (**M1 101/101, M2 412/412, M3 260/260 — 773/773 = 100%**
  SymPy 1.14.0 agreement, zero unexplained disagreements), `make bench`, and
  `make deny` all pass locally.

## [0.2.0] - 2026-12-05

Milestone 2 Rust core: the full exact solver surface for polynomials,
transcendental equations and inequalities, single-parameter case analysis and
linear systems, backed by an independent verifier and the M2 differential
oracle.

### Added
- Polynomial engine: expansion, common-factor and difference-of-squares
  factoring, rational-root factorisation and higher-degree factorable equations
  up to `MAX_POLY_DEGREE = 8`, with exact `Q(sqrt(d))` roots.
- Powers/roots/logs simplification and rational-expression rewriting.
- M2 equation solvers: rational (denominator clearing), radical (isolate and
  square), exponential (same base), logarithmic (exponentiate), absolute-value
  case split and higher-degree polynomial roots.
- Parametric equations for `ax^2 + bx + c = 0`, `x^2 + ax + 1 = 0`,
  solve-for-variable forms and general single-parameter linear/quadratic
  templates, emitted as flat, exhaustive `Conditional` branch trees.
- Inequality engine: linear isolation with direction flip, polynomial and
  rational sign charts, absolute-value and single-step transcendental splits,
  plus single-parameter parametric case analysis.
- Linear systems: exact 2×2 and 3×3 solving through Gaussian elimination,
  substitution, elimination, Cramer's rule and matrix inversion; the primary
  method is paired with four independently verified alternatives. Under-determined
  systems report canonical `free_vars`, inconsistent systems prove
  `NoSolution`, and single-parameter systems emit verified case splits.
- Independent verifier architecture with M2 obligations: `DomainFilter`,
  `IntervalSignProof`, `ParametricCaseSplit`, `SystemEquivStep`,
  `InequalityPreserved`, `ApplyInjective` and per-branch `BranchReport`s.
- CLI `--var`, `--vars` and `--method` options with M2 JSON/text rendering,
  RU/EN didactic catalogs in `math-steps` and M2 DTOs in `math-ffi`.
- 412-case M2 differential corpus and SymPy 1.14.0 comparator
  (`crates/math-oracle`).
- Hand-verified M2 acceptance suite (31 parametric, multi-method and
  determinism tests), M2 latency budgets (`<= 30 ms` p99) and a direct
  release-binary RSS check in `make bench`.
- `docs/RULES.md` now documents all 56 built-in rules across nine packs, the 16
  predicates, the six pattern functions and the M2 kernels.

### Changed
- `make bench` builds `math-core` in release mode first, then times the binary
  directly instead of timing `cargo run`.

### Verified
- `make ci` (format, clippy, modularity, workspace tests), `make oracle`
  (**M1 101/101** and **M2 412/412**, zero unexplained disagreements) and
  `make bench` pass locally.

## [0.1.0-m1-core] - 2026-12-04

Milestone 1 Rust core: exact arithmetic, linear and quadratic equations, two
verified quadratic methods, the 143-node wire AST, headless CLI, didactics and
the dev-only SymPy oracle.

### Added
- Exact `Int`/`Rat` arithmetic, canonical `Expr` IR, 143-node `CoreNode` wire AST,
  keyboard-protocol parser, declarative YAML rule DSL and independent `verify`.
- M1 rule packs for arithmetic/fractions, linear equations and quadratic
  equations (`QuadraticFormula` + `QuadraticFactoring`, irrational `Q(sqrt(d))`
  roots, double roots, real no-solution proofs).
- `math-core` headless CLI with deterministic JSON, `math-steps` RU/EN didactics
  and the thin `math-ffi` DTO contract.
- Dev-only `math-oracle` crate: isolated `uv` environment pinned to
  `sympy==1.14.0`, a 101-case curated M1 corpus and a single-batch differential
  bridge with exact symbolic comparison.
- `criterion` M1 latency benchmarks (`typing_parse_and_canon`, `solve_linear`,
  `solve_quadratic_factorable`, `solve_quadratic_irrational`) with explicit
  p99 budget checks, plus the `make bench` peak-RSS harness.
- `docs/known-gaps.md` documenting intentional M1 scope boundaries and the
  oracle result (**0 unexplained discrepancies on the M1 corpus**).

### Verified
- `make ci`, `make oracle` (100% SymPy 1.14.0 agreement) and `make bench`
  pass locally.

## [Unreleased]

### Added
- Initial repository structure, GNU GPL v3.0 license, roadmap, and local-first CI scaffold (`Makefile`, `tools/ci/check_modularity.sh`).
- Specification suite (`docs/PLAN.md`, `docs/ARCHITECTURE.md`, `docs/LICENSE-DECISION.md`) defining the M1 YAML rule DSL, independent verification semantics, normative core contract, and 15-task M1 Rust core breakdown.
