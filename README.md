# RustMath (`rustmath`) — `v3.0.0`

An offline, deterministic symbolic mathematics solver written in Rust, designed
to produce step-by-step solutions where **every step carries a machine-verified
obligation**.

## `v3.0.0` Release Highlights

- **Consolidation & Verification Hardening (`math-core`, `math-oracle`, `seedgen`)**:
  - **12,768 / 12,768 (100.0%)** offline SymPy 1.14.0 differential oracle
    agreement (`0` disagreements across `m1`, `m2`, `m3`, `m4`, `seedgen`,
    `m5_stratified`, `realworld`, and `v3_scale` stratified corpora), catching
    and fixing an ODE IVP equilibrium exclusion contradiction (`y' = -k*y, y(0) = 0`).
  - **32 / 32** Kani 0.68.0 / CBMC 6.11.0 bounded model-checking TCB proof
    harnesses passing (`0` failures), extended with production-wired gates in
    `verify::tcb_gates_v3` covering mixed fractions, Euclidean number theory,
    periodic trig solutions, nonlinear tuple completeness, Taylor excess-degree
    bounds, implicit `H_y != 0`, closed Laplace table whitelist, and matrix
    decomposition factor/label invariants (`docs/VERIFICATION-KANI.md`).
  - **Real-World Coverage & Step Quality**: **2,636 active verified clean-room
    cases** across **189 subtopics** (`0` failures, `0` overdue xfails, `0`
    step-teleport / canonical-order violations), **72 / 72 (100%)** solver
    methods covered, **98.5%** (`3,091 / 3,139`) adversarial mutation kill rate,
    **346 RU+EN `insta` golden walkthroughs**, **1,049 / 1,050 (99.9%, 0.0%
    teleports)** on the unfiltered real-problem benchmark, and zero `.py` files
    outside the dev-only `math-oracle` harness.
  - **Full `v2.1.0` → `v3.0.0` Capabilities**: TeX-grade 2D editor with bundled
    KaTeX fonts, `MathAxis` caret geometry, and native mixed fractions (`v2.1.0`);
    universal verified `eval_chain` step granularity and 3-level detail switcher
    (`v2.2.0`); School & Exam Pack (`v2.3.0`); Advanced Algebra & Nonlinear Systems
    (`v2.4.0`); Calculus & Multivariable Analysis (`v2.5.0`); Higher Mathematics
    ODEs, Laplace & Linear Algebra (`v2.6.0`); and Interactive 2D Compose Canvas
    graphing across Functions, Conics, Definite Areas, and the Argand Plane (`v2.7.0`).

## `v2.7.0` Release Highlights

- **Interactive 2D Graphing & Visual Geometry (`math-ffi`, `app/shared`)** —
  deterministic fixed-point micro-unit `PlotDataDto` (`dto_plot.rs`, `plot_builder.rs`,
  `plot_conic.rs`, `plot_argand.rs`) seamlessly attached to `SolveResponse` (omitted
  when `preview_only` or non-visual for 100% backward compatibility) and rendered
  by a hand-crafted Compose Multiplatform 2D Canvas (`PlotViewport.kt`,
  `PlotCanvasPrimitives.kt`, `InteractivePlotView.kt`) inside `StepsScreen`:
  - **Function Analysis**: pole-split continuous branches, dashed vertical/horizontal/oblique
    asymptotes, and labeled intercept, local extremum, and inflection markers.
  - **Conic Sections**: equal-aspect (`1:1`) circle, ellipse, parabola, and hyperbola
    curves with center, vertices, foci, directrix, and asymptotes.
  - **Definite Integrals & Geometric Area**: signed positive/negative shaded polygons
    with exact zero-crossing region splits (`AreaSplitZeros`) and split-zero markers.
  - **Complex Argand Plane**: equal-aspect origin vectors with arrowheads, modulus ring,
    principal argument arc, and complex-root markers.
  - **Interactive Gestures & Skia Gallery**: pinch-to-zoom, drag-to-pan, double-tap and
    button reset, clean 1-2-5 scientific grid ticks, plus deterministic headless Skia
    gallery and live native-bridge end-to-end tests across all 4 plot types in Light/Dark
    and EN/RU (`118/118` `math-ffi` tests, `8/8` `rust-bridge` tests, `:shared:desktopTest`
    passing).

## `v2.6.0` Release Highlights

- **Higher Mathematics Pack: ODEs, Laplace & Linear Algebra (`math-core`, `math-steps`, `math-oracle`)** —
  Cauchy-Euler equidimensional ODEs, 3rd/4th-order constant-coefficient linear
  ODEs, variation of parameters, 2×2 linear ODE systems (real/repeated/defective/
  complex eigenvalues + IVPs, verified by `verify::ode_system_verify`), direct
  and inverse Laplace transforms (`laplace`/`ilaplace`, verified by
  `verify::laplace_verify`), `M^-1` matrix-inverse exponent fix, and LU with
  pivoting, Gram-Schmidt/QR, nullspace, and column-space decompositions
  (verified directly against `step.after` by `verify::decomp_verify`).
- **Expanded Real-World QA & SymPy Differential Oracle (`seedgen`, `math-oracle`)** —
  **2,636 active verified clean-room cases** across **189 subtopics** (+480
  cases / +24 subtopics, `0` active failures, `0` overdue xfails, `0`
  granularity violations), **7,855/7,855** offline SymPy 1.14.0 oracle
  agreement (**2,684/2,684** real-world multi-method checks), **72/72** methods
  covered, and **346 RU+EN `insta` golden walkthroughs**.

## `v2.5.0` Release Highlights

- **Calculus & Multivariable Analysis Pack (`math-core`, `math-steps`, `math-oracle`)** —
  implicit differentiation (`MethodId::DerivImplicit`, `H_x + H_y * y' == 0`
  with `H_y != 0`), logarithmic differentiation sub-proofs for `f(x)^g(x)`,
  2D/3D multivariable gradients (`grad`), standalone `taylor`/`maclaurin`
  expansions (`MethodId::TaylorExpand`, verified with `P^(n+1)(x) == 0` and
  `P^(k)(x0) == f^(k)(x0)` in `verify::calc_verify_ext`), trigonometric/Weierstrass/
  rationalizing integral substitutions (`integrate_trig_sub`, `integrate_weierstrass`),
  and iterated triple definite integrals.
- **Expanded Real-World QA & SymPy Differential Oracle (`seedgen`, `math-oracle`)** —
  **2,156 active verified clean-room cases** across **165 subtopics** (+480
  cases / +24 subtopics, `0` active failures, `0` overdue xfails, `0`
  granularity violations), **7,377/7,377** offline SymPy 1.14.0 oracle
  agreement (**2,204/2,204** real-world multi-method checks), **66/66** methods
  covered, and **322 RU+EN `insta` golden walkthroughs**.

## `v2.4.0` Release Highlights

- **Advanced Algebra & Nonlinear Systems Pack (`math-core`, `math-steps`, `math-oracle`)** —
  multi-solution 2×2 and 3×3 nonlinear systems (`Answer::SolutionTuples`,
  `MethodId::SystemNonlinear`, independent TCB verifier
  `verify::nonlinear_sys_verify`, circle+line, parabola+line, symmetric,
  fractional, difference-of-squares, 3×3 triangular), biquadratic &
  reciprocal/palindromic degree-4 polynomials (`m2_poly_special`), cubic &
  multi-base exponentials, base-change & irrational-root logarithmic
  verification (`verify::exact_eval_power`), interval-solution absolute-value
  equations, and nested-abs / radical / fractional-base-log inequalities.
- **Expanded Real-World QA & SymPy Differential Oracle (`seedgen`, `math-oracle`)** —
  **1,676 active verified clean-room cases** across **141 subtopics** (+420
  cases / +20 subtopics, `0` active failures, `0` overdue xfails, `0`
  granularity violations), **6,888/6,888** offline SymPy 1.14.0 oracle
  agreement (**1,724/1,724** real-world multi-method checks), **64/64** methods
  covered, and **298 RU+EN `insta` golden walkthroughs**.

## `v2.3.0` Release Highlights

- **School & Exam Coverage Pack (`math-core`, `math-steps`, `math-oracle`, `app/shared`)** —
  percentages (`p%`, `UnaryOp::Percent`), Euclidean `gcd`/`lcm`/`mod` & prime
  factorization (`Obligation::NumberTheoryCheck`), nested radical denesting &
  binomial conjugate rationalization, trigonometric equations & inequalities
  with verified periodic solution families (`Answer::PeriodicSet`,
  `Answer::PeriodicIntervalSet`, `verify::trig_eq_verify`), 1-variable
  inequality systems (`MethodId::InequalitySystem`, `verify::ineq_sys_verify`),
  extended literal formulas (rational/radical/`pi` guards), and standalone
  polynomial long division (`polydiv`).
- **Expanded Real-World QA & SymPy Differential Oracle (`seedgen`, `math-oracle`)** —
  **1,256 active verified clean-room cases** across **122 subtopics** (+490
  cases / +22 subtopics, `0` active failures, `0` overdue xfails, `0`
  granularity violations), **6,429/6,429** offline SymPy 1.14.0 oracle
  agreement (**1,304/1,304** real-world multi-method checks), **63/63** methods
  covered, and **274 RU+EN `insta` golden walkthroughs**.

## `v2.2.0` Release Highlights

- **Zero-Teleport Granular Steps Across M1–M4 (`math-core`, `math-steps`)** —
  reusable verified `eval_chain` builder expanding symbolic formulas through
  substitution and exact arithmetic stages (`b^2 - 4ac`, quadratic roots,
  direct limits, FTC definite integrals, Cramer/matrix determinants, complex
  polar modulus & `i^2 = -1`, vector norms, combinatorics), verified
  split/group/factor and completing-the-square substeps, integer non-monic
  factors `(2x + 1)(x - 2) = 0`, multi-step radical squaring substeps with
  nested `SubProof(ReducedEquation)`, textbook display ordering, and derived
  `Conclusion` summaries.
- **Step-Granularity CI Gate & 3-Level UI Verbosity (`seedgen`, `app/shared`)** —
  automated granularity auditor in `seedgen` enforcing zero collapsed chains
  and zero missing composite substeps across all active corpora, plus a
  **Brief / Standard / Detailed** verbosity switcher in `StepsScreen` and
  Settings (`AppPersistence` schema v7).

## `v2.1.0` Release Highlights

- **TeX-Grade 2D Math Typography & Caret Overhaul (`app/shared`)** — bundled
  Computer Modern / KaTeX math fonts (shared between Android assets and Desktop
  resources), TeX binary vs unary operator spacing, tapered filled crescent
  parentheses and braces, weighted radicals, vector integrals, `MathAxis`-aligned
  `lim`/`Σ`/scripts/evaluation bars, `MathAxis`-strict caret anchors that never
  drift into `Sup`/`Sub` scripts, and a 30+ formula headless Skia visual &
  caret-geometry regression gallery.
- **Native Mixed Fractions End-to-End (`math-core`, `math-steps`, `math-ffi`, `app/shared`)** —
  `MathNode.MixedFraction` in the 2D editor and keyboard, verified
  `arith_mixed_to_improper` step with full intermediate chain
  (`2 1/3 -> (2*3 + 1)/3 -> (6 + 1)/3 -> 7/3`), `DisplayNodeKind::Mixed`
  (23 display node variants), and an optional mixed-fraction answer display
  setting (`SolveRequest.mixed_answers`).

## `v2.0.0` Release Overview

- **Semantic AST Diff Highlighting (`display_ast::diff`, `DisplayFormulaView`)** —
  deterministic structural diff annotator tagging `Added`, `Changed`,
  `Substituted`, and `Cancelled` nodes (including common-factor cancellation in
  fractions, multiset term matching, and cell-level matrix row operations),
  rendered in Compose Multiplatform with Material 3 tints and a diagonal
  `drawWithContent` cancellation strikethrough overlay verified at the pixel
  level in headless Skia.
- **Tutor Focus Mode, "Open in Editor", Multi-Format Export & Lossless Display Gate** —
  step-by-step Focus Mode with a linear progress indicator and localized
  `"From:"` / `"Из:"` transition headers; `"Open in Editor"` (`editor_protocol`
  round-trip with full solver-mode reset); deterministic **Unicode**,
  **Markdown**, and **LaTeX** solution export (`SolutionExporter` +
  `LatexDisplayFormatter` covering all 22 `DisplayNodeKindDto` variants); zero
  `TextToAstParser.parseForDisplay` calls on solver outputs anywhere in UI
  screens; and headless Skia render coverage across all 22 `DisplayNodeKindDto`
  variants in EN and RU.
- **100% M1–M4 Steps-First Real-World QA Gate (92/92 In-Scope Subtopics)** —
  **766 active clean-room cases** (**125 M1 + 224 M2 + 216 M3 + 201 M4**,
  **92/92 M1–M4 subtopics** with `0` xfails `<= v2.0.0` in
  [docs/TOPIC-COVERAGE.md](docs/TOPIC-COVERAGE.md)), **6,019/6,019** offline
  SymPy 1.14.0 agreement (**101 M1 + 412 M2 + 260 M3 + 353 M4 + 3,792 M5 + 881
  multi-method `realworld_oracle` + 220 `seedgen_oracle`**, `0` disagreements),
  **60/60** methods & **80/100** rules hit (`unlisted=0`, `stale_allow=0`,
  **98.0%** mutation kill rate, all tier `p99 <= 5.9 ms`), and **250 RU+EN
  `insta` golden walkthroughs** (20 M1 + 40 M2 + 110 M3 + 80 M4).
- **Compositional M4 Verifiers, Multi-Step M4 Solvers & Global TCB Invariants** —
  independent compositional obligations (`Obligation::OdeStep` across 7 kinds:
  `Algebraic`, `IntegratingFactor`, `Separate`, `IntegrateBothSides`, `ExpLift`,
  `CharPolyHomogeneous`, `Superposition`; `Obligation::SumStep`; hardened
  `OdeCheck` with cross-step singular-solution completeness audit), global
  `VerifyFailure::NoOpTransform` ban and unconditional `steps[0].before`
  anchoring across ALL M1–M4 methods (with non-commutative matrix product order
  in `chain_equiv`), multi-step 1st- and 2nd-order ODEs with verified
  `SubProof(OdeCharPoly)` (via the verified quadratic solver) and
  `SubProof(OdeIvp)`, multi-step Gauss-Jordan matrix inverses (`AugmentIdentity`
  → `RowOp` → `[I | A⁻¹] → A⁻¹` with dividers on both sides), matrix
  arithmetic/det/rank/eigen (`SubProof(EigenCharPoly)`), vector dot/cross/norm,
  complex arithmetic/polar/quadratic roots, split combinatorics/binomial
  derivations, finite sums (`SumStep`), infinite series convergence & power
  radius (`SubProof(SeriesTestLimit)`), conic invariants & completing the
  square, and `y = f(x)` function analysis.
- **Server-Driven Action Picker & Collapsible `structured_sections` Accordion** —
  server-driven `available_actions` chips across `ok = true` and
  `NeedsAssumption` (function analysis, conic classification, polar form,
  complex roots, matrix inverse/rank/eigen/det, binomial expansion), paired with
  the collapsible Compose Multiplatform `StructuredSectionsView` accordion.
- **100% M1–M4 Steps-First Real-World QA Gate (92/92 In-Scope Subtopics)** —
  **766 active clean-room cases** (**125 M1 + 224 M2 + 216 M3 + 201 M4**,
  **92/92 M1–M4 subtopics** with `0` xfails `<= v1.7.0` in
  [docs/TOPIC-COVERAGE.md](docs/TOPIC-COVERAGE.md)), **881/881** multi-method
  SymPy 1.14.0 agreement (`realworld_oracle`), **3,792/3,792** stratified M5
  oracle agreement (`LADDER_VERSION = 8`), **60/60** methods & **80/100** rules
  hit (`unlisted=0`, `stale_allow=0`), and **250 RU+EN `insta` golden
  walkthroughs** (20 M1 + 40 M2 + 110 M3 + 80 M4).
- **Compositional M3 Calculus Verifiers & Multi-Method Cascades** — independent
  compositional obligations (`Obligation::{TrigIdentity, DerivStep, IntegralStep,
  AntiderivativeBackSubst, LimitStep, FtcEvalBar}`), exact cross-multiplied
  radical equivalence, exact asymptotic infinity dominance, recursive
  `u`-substitution unfolding, atomic multi-step rollback, symbolic
  trigonometric identities with pole guards, multi-step derivatives
  (`SubProof(HigherOrderDeriv)`), multi-method indeterminate limits
  (`LimitAlgebraic` + `LimitLHopital` + `LimitTaylor`, `ExpLogLift`, multi-round
  L'Hôpital), multi-method indefinite integrals (`IntegralSubstitution` +
  `IntegralByParts` + `IntegralPartialFractions`, cyclic `sin(ax)·cos(ax)`),
  definite/improper FTC (`SubProof(DefinitePrimitive)` → `FtcEvalBar`), and
  zero-split areas.
- **M1–M3 Steps-First Real-World QA Gate (`100%` M1, M2 & M3 Coverage)** —
  **565 active clean-room cases** (**125 M1 + 224 M2 + 216 M3**, **70/70
  M1–M3 subtopics** with `0` xfails in [docs/TOPIC-COVERAGE.md](docs/TOPIC-COVERAGE.md),
  including 5-method linear system rubrics and multi-method limit/integral
  rubrics), **680/680** multi-method SymPy 1.14.0 agreement (`realworld_oracle`),
  **3,789/3,789** stratified M5 oracle agreement (`LADDER_VERSION = 7`), and
  **170 RU+EN `insta` golden walkthroughs** (20 M1 + 40 M2 + 110 M3).

- **Textbook M2 Equations, Expressions & Independent Verifier Hardening** —
  `Obligation::MatrixStep` (`AugmentIdentity`, `AugmentSystem`, `RowOp`,
  `ExtractSystem`) with fast exact `Rat` RREF and `[I | A⁻¹] → A⁻¹` inverse
  verification, exact same-base logarithmic root checks, constructive
  `NonZero`/`NonNegative` symbolic guards, `DomainGuards` conclusions,
  `RootChecks` with LHS/RHS evaluations on rational/radical/log equations,
  two-radical difference isolation and empty-set certification, higher-degree
  polynomial factorization with `ZeroProduct` case splits, scaled/quadratic
  exponentials, and sound `AbsSplit` branches.
- **Parametric Case Analysis & Verified Inequalities with 1D Sign-Chart Canvas** —
  strict `before = substituted` chaining across parametric linear/quadratic
  equations, inequalities, and systems with `CaseSplit(ParametricTree)` and
  parameter-assumption domain coverage (`sym_covers`); polynomial, rational,
  absolute-value, radical, and logarithmic inequalities emit verified
  `StepDetail::SignChart` (critical points, multiplicities, poles, strict
  interior test points) rendered via the 1D Compose Multiplatform Canvas
  `NumberLineSignChartView`, paired with `RootCheckView` and
  `ConditionalBranchesView`.
- **5-Method Textbook Linear Systems in `Ax = b` Form** — clean `Ax = b`
  normalization with zero visual no-ops and five independently verified methods
  (`SystemGaussian` step-by-step `MatrixStep` RREF with augmented dividers,
  `SystemSubstitution` & `SystemElimination` with `SubProof(SystemEliminated)`,
  `SystemCramer` with `CalcKind::Det`, and `SystemMatrixInverse` with
  `SubProof(SystemMatrixInv)`).
- **M1 + M2 Steps-First Real-World Algebra & Systems Foundation** —
  125 M1 + 224 M2 clean-room cases across 46/46 M1+M2 subtopics, 4-method
  quadratics, 5-method `Ax = b` linear systems, and verified `SignChart`
  inequalities rendered via Compose Multiplatform `NumberLineSignChartView`.
- **Presentation-Only Display AST (`display_ast`) & Lossless 2D UI Rendering** —
  22-variant tagged `DisplayNodeKind` IR in `math-core`, paired with Compose
  Multiplatform `DisplayFormulaView`, `TextSpansView`, Progressive Disclosure
  step accordions, `AppPersistence` v5, and **100/100** non-degenerate RU/EN
  "Why?" theory cards.
- **Redesigned 2D Formula Editor & 3-Sheet Keyboard (Compose Multiplatform)** —
  structured AST v2 editor (`Sup`/`Sub`, unified `Root`/`IntegralNode`, `Binom`,
  `MatrixNode`, prefix heads `FuncHead`/`DerivHead`/`LimitHead`/`SigmaHead`)
  with 3-pass mathematical layout, fluid and ghost parentheses, `CaretMap`
  Voronoi hit-testing, balanced selection handles, atomic `MoveRange`
  drag-and-drop, smart undo/paste, hardware keyboard support, and a 3-sheet
  keyboard (`123`/`ƒ`/`abc`).
- **Formal TCB Hardening (Kani / CBMC)** — bounded model-checking proofs scoped
  to the compact `math-core` Trusted Computing Base (`Expr::Ord`, parser depth
  budgets, `Domain`/`Interval` lattice, and `verify` obligation/detail/conclusion
  soundness gates). See [docs/VERIFICATION-KANI.md](docs/VERIFICATION-KANI.md).

- **60 solving methods** across arithmetic, algebra, calculus, and advanced
  topics (M1–M4), backed by **100 declarative rules** and **100 verified "Why?"
  theory cards** — one card per built-in rule.
- **279 live RU/EN explanation keys** with a strict `ARGn` arity audit: both
  locales are non-empty, placeholder sets match exactly, and every rule's
  declared arity equals its `explain_args` length.
- **Precedence-aware `Expr::Display`** with a **303-case golden corpus**:
  subtraction instead of `+ -`, parenthesized additive factors such as
  `(x - 3)(x - 2)`, safe juxtaposition, and parser round-trip safety.
- **Textbook-grade intermediate step depth** across all M1–M4 solvers:
  coefficient and discriminant identification, formula substitution,
  common-denominator fraction rewrites, inequality sign charts, system
  elimination, calculus rewrites, and M4 certificate steps.
- **6,019-problem offline differential oracle** against SymPy 1.14.0 at **100%
  agreement**: **3,792** stratified M5 cases, **1,126** curated M1–M4 cases,
  **881** multi-method real-world cases, and **220** seedgen cases, with
  **0 unexplained disagreements**.
- **10,000,000-execution parser and keyboard-protocol fuzzing campaign**
  (`fuzz/` plus a **545-input regression corpus**) with **0 panics**,
  **0 overflows**, and **0 resource-budget bypasses**; also **70,000** M4 fuzz
  cases, **10,000** M3 integrand checks, and **1,500+** metamorphic property
  comparisons across all 60 methods.
- **`make seedgen-audit`**: **60/60** methods hit, **98.0%** mutation kill rate,
  **0 open gaps**, and an immutable `T0..T8` difficulty ladder (`LADDER_VERSION = 8`).
- **Zero Python in the runtime**, `#![forbid(unsafe_code)]`, and a **Compose
  Multiplatform Android/Desktop UI** with localized "Why?" cards, smart
  parentheses, and alternative answer forms.

## Core Principles

- **100% Rust math engine** — zero Python in the runtime or Android release
  build, zero network calls, zero telemetry.
- **Verified steps only** — every rewrite step carries a formal `Obligation`
  checked by an independent `verify` pass. Unverified steps are never emitted;
  steps verified only numerically are explicitly tagged `Confidence::Numeric`.
- **Byte-for-byte determinism** — identical input always yields identical output
  regardless of rule order, threading, or locale.
- **Data-driven rule engine** — mathematical rewrite rules are declarative YAML
  specifications with mandatory positive, negative, and domain-boundary tests.
- **Zero library panics** — zero `unwrap`/`expect`/`panic` in library crates;
  unsupported inputs return `Unsupported` with a clear reason.

## Workspace Architecture

```text
crates/
  math-core/     # IR, keyboard parser, canonical forms, rule engine, verify, CLI,
                 # precedence-aware Display, parser fuzz regression corpus
  math-steps/    # Didactics: step cards, theory cards, alternative methods,
                 # RU/EN catalog (explanations.json, theory_cards.json)
  math-ffi/      # Thin DTO bridge, zero math logic
  math-oracle/   # Dev-only offline SymPy 1.14.0 differential harness (never shipped)
app/             # Compose Multiplatform frontend (Android + Desktop)
fuzz/            # Dev-only parser and keyboard-protocol fuzz harness (not in runtime workspace)
docs/            # Architecture, rule DSL, plan, known gaps, license decision
tools/ci/        # Local-first CI quality and modularity checks
tools/seedgen/   # Deterministic difficulty-ladder QA and audit tool
```

## Local Development & CI

```bash
make help            # list available local targets
make ci              # full local quality gate (fmt, clippy, modularity, tests)
make kani            # Kani bounded model checking on the math-core TCB
make modularity      # file LOC caps, panic/unsafe bans, crate boundaries
make oracle          # offline SymPy 1.14.0 differential corpus
make seedgen-audit   # coverage, mutation kill rate, and routing invariants
```

See [ROADMAP.md](ROADMAP.md) for milestone criteria and
[CHANGELOG.md](CHANGELOG.md) for release history.

## License

Licensed under the [GNU General Public License v3.0](LICENSE). See
`docs/LICENSE-DECISION.md` for dependency licensing rationale.
