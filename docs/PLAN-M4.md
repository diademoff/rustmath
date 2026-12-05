# RustMath — Milestone 4 (`v0.4.0` Advanced Topics & ODEs) Specification & Implementation Plan

## 1. Context, Scope & Acceptance Criteria

Milestone 4 (`v0.4.0`) extends the verified M1+M2+M3 Rust core (`v0.3.0`) across
seven advanced topics defined in `ROADMAP.md` §Milestone 4: complex numbers,
combinatorics, matrices and vectors, finite sums and series, conic sections,
function properties with graph sampling, and ordinary differential equations
(1st-order separable/linear/Bernoulli/homogeneous/exact; 2nd-order linear
constant-coefficient homogeneous plus polynomial/exp/trig right-hand sides;
initial-value problems with singular and excluded solutions).

All public Rust types, constructors, `VerificationContext`, `Confidence`,
`Obligation`, and `Report` definitions live normatively in
**`docs/ARCHITECTURE.md` (v0.5)**.

### 1.1 Hard Invariants & Zero-New-Dependencies Decision

1. **Zero Python in runtime**: `math-core`, `math-steps`, and `math-ffi` contain
   zero Python; `math-oracle` is dev/CI-only.
2. **Zero new dependencies**: M4 adds no crates. Matrices are `Expr::Matrix`
   over exact `num::{Int, Rat}` cells (no linear-algebra crate); combinatorics
   uses new `math_core::num::{Int::factorial, Int::choose, Int::perm}` helpers
   over the existing exact integer type; graph sampling uses a pure-Rust
   deterministic fixed-point evaluator with zero float-library calls.
3. **Strict M4 confidence discipline**: every M4 obligation verifies symbolically to
   `Confidence::Proved` or fails, except `SeriesCheck` which may downgrade to
   `Confidence::Numeric` ONLY when an underlying limit is `Numeric` (never
   emitting `Proved` on a numerically-checked limit).
4. **Determinism**: strictly `BTreeMap`/`BTreeSet`, pinned structural `Ord`
   (see §2), deterministic seeded fuzzing (pinned seeds, zero OS entropy),
   deterministic feature-centered graph lattice.
5. **Safety & explicit budgets** (single-sourced in
   `crates/math-core/src/ast/m4_types.rs`, each with a 1-line rationale):
   `MAX_MATRIX_DIM = 5`, `MAX_FACTORIAL_N = 500`, `MAX_BINOMIAL_EXP = 16`,
   `MAX_FINITE_SUM_DIRECT = 200`, `MAX_ODE_ORDER = 2`,
   `MAX_GRAPH_SAMPLES = 200` (total across segments). Any overflow returns
   structured `Unsupported::OutOfScope(...)` or
   `VerifyFailure::BudgetExceeded(...)`.
6. **Modularity**: soft cap 350 LOC, hard cap 500 LOC per `.rs` file
   (`tools/ci/check_modularity.sh` zero warnings), function length `<= 60 LOC`.
   `crates/math-core/src/ast/types.rs` stays within the soft cap; all new M4
   helper structs and enums live in `crates/math-core/src/ast/m4_types.rs`.
   `verify/` (recursively) is mechanically barred from importing `engine`,
   `rules`, `parser`, `poly::factor`, or any `canon` submodule other than
   `canon::{surd, interval}`; `verify/` combinatorics paths call only
   `math_core::num` helpers, never an external integer library directly.

### 1.2 Explicit Non-Goals & `docs/known-gaps.md` Rules

The following return `Unsupported::OutOfScope` with the exact reason string and
carry a `docs/known-gaps.md` entry:

| Excluded form | Reason string |
|---|---|
| Eigenproblem whose characteristic polynomial has an irreducible factor of degree `>= 3` | `"eigen_irreducible_charpoly_deg_gt_2"` |
| Polynomial root requiring an irreducible factor of degree `>= 3` over complex numbers | `"complex_irreducible_deg_gt_2"` |
| Rotated conic whose rotation angle is irrational (not exactly recoverable as `(cos t, sin t)`) | `"conic_irrational_rotation"` |
| 2nd-order ODE with non-constant coefficients | `"ode_variable_coefficients: M5"` |
| ODE systems, Laplace transforms, series solutions of ODEs | `"ode_systems_laplace_series: M5"` |
| Matrix dimensions outside `1..=5 x 1..=5`, nested matrices | `"matrix_dim_or_nesting"` |
| Factorial input `n > MAX_FACTORIAL_N`, binomial exponent `> MAX_BINOMIAL_EXP` | `"combinatorics_budget"` |
| Finite sum whose direct evaluation exceeds `MAX_FINITE_SUM_DIRECT` without closed form | `"sum_direct_budget"` |
| ODE order `> MAX_ODE_ORDER` | `"ode_order_budget"` |

### 1.3 Mandatory M4 Acceptance Criteria (`v0.4.0` Release Gate)

1. **70,000-case fuzz + adversarial gate** (see M4-12): `>= 10,000` seeded
   cases per each of 7 topics with pinned seeds; CI smoke subset `500/topic`;
   full suite on release runs. Enumerated 8-class M4 adversarial mutation gate
   at **100% rejection**, 0 panics, 0 false `Proved`.
2. **Differential oracle** (see M4-14): M4 corpus `>= 280` cases
   (`>= 40/topic`), `>= 98%` agreement with offline SymPy 1.14.0, zero
   unexplained disagreements; M1-M3 `773/773` regression gate on every merge.
3. **Performance**: desktop baseline Criterion benchmarks `<= 30 ms` p99 each;
   release binary peak RSS `<= 30 MiB`.
4. **Quality gates**: `make ci` (fmt, clippy `-D warnings`, zero modularity
   warnings, full workspace test suite green), independent blind review on
   contract, verifier, solver, fuzz, and seedgen tasks (see §5).

---

## 2. IR Promotions, Pinned `Ord`, Canon & Options

### 2.1 Promoted M4 Wire `CoreNodeType`s

All nodes already exist in `ALL_NODE_TYPES` (143 variants in
`crates/math-core/src/ast/node_type.rs`):

| Wire `CoreNodeType` | Typed `Expr` construction (`to_expr`) | Round-trip (`to_core_node`) |
|---|---|---|
| `SIGMA_DEFINITE` | `Expr::Sum { body, var, lower, upper }` (`[var, lower, upper, body]`) | `SIGMA_DEFINITE([var, lower, upper, body])` |
| `MATRIX` + `MATRIX_ROW` | `Expr::Matrix(rows)` (rectangular `1..=5 x 1..=5`) | `MATRIX([MATRIX_ROW...])` |
| `DETERMINANT`, `DETERMINANT2..5`, `DETERMINANT3_SARRUS` | `Expr::Det(inner)` | `DETERMINANT*([inner])` |
| `FUNCTION` / `EVALUATE_EXPRESSION` for unknown-function evaluation | `Expr::FuncCall { name, order, args }` (`order 0` for `y(a)`, `1` for `y'(a)`) | `FUNCTION` / `EVALUATE_EXPRESSION` |
| `IMAGINARY` empty (`imag({})` or 0 children) | `Expr::Const(MathConst::I)` | `IMAGINARY` |
| `IMAGINARY` non-empty (`imag({z})`) | `Expr::Func(FuncKind::Im, [z])` | `IMAGINARY([z])` |
| `FACTORIAL`, `CHOOSE`, `CHOOSE_LEFT_SUBSCRIPT_RIGHT_SUBSCRIPT`, `PARTIAL_PERMUTATION_LEFT_SUBSCRIPT_RIGHT_SUBSCRIPT`, `VARIATION` | `Expr::Func(Factorial \| Choose \| Perm, ...)` | matching wire node |
| `REAL`, `CONJUGATE` | `Expr::Func(Re \| Conj, [z])` | `REAL` / `CONJUGATE` |

`FuncCall` is strictly closed: it is emitted only for ODE function evaluations
and initial-value conditions such as `y(0) = 1` or `y'(0) = 2`.

### 2.2 Pinned `Ord` & Non-Commutative Canon Rules

Pinned variant rank (normative, see `docs/ARCHITECTURE.md` v0.5):

```text
Int(0) < Rat(1) < Const(2) < Symbol(3) < Pow(4) < Mul(5) < Add(6)
< Func(7) < Rel(8) < System(9) < Deriv(10) < Limit(11) < Integral(12)
< EvalBar(13) < Sum(14) < Matrix(15) < Det(16) < FuncCall(17) < Opaque(18)
```

`canon/` rules:

- `Matrix` cells are canonicalized element-wise; the matrix shape is validated
  (rectangular, `1..=5 x 1..=5`); nested `Matrix` inside any cell is rejected
  in both `to_expr` and `canon`.
- `Matrix` is **non-commutative inside `Mul`**: matrix factors are never
  flattened, reordered, or merged with scalar canonicalization across matrix
  boundaries. Scalar-matrix folding (`c * Matrix`) preserves factor order.
- `Det` of a 1x1 matrix reduces to the element; `Det` of a non-square matrix
  is rejected.
- `Sum` binds `var` in `body` only for `free_symbols()`; `FuncCall` free
  symbols are the union over `args` plus `name`.

### 2.3 `Opts` Decision & Conflict Matrix

- New field `analysis_mode: Option<AnalysisMode>` with
  `ConicSection | FunctionProperties | ComplexPolar` (default `None`).
- `allow_complex: bool` now enables complex arithmetic (default `false`);
  the M1-M3 `complex_roots: M4` gate is removed as an additive behavioral
  transition recorded in `CHANGELOG.md`. `--polar` implies complex polar form
  without requiring `--complex`.
- Full conflict matrix (every row returns `Unsupported::OutOfScope(...)`):
  `--area` + `--conic`, `--conic` + `--analyze`, ODE input + `--deriv-order`,
  `--area` or `--deriv-order` combined with any M4 analysis or ODE input, and
  `--method` forcing a method from a different topic than the classified
  problem.

### 2.4 `MethodId -> Answer -> Obligation` Table

Normative table lives in `docs/ARCHITECTURE.md` v0.5. Summary: `ComplexArith`
produces `Answer::Expr` via `ComplexIdentity { check_polar: false }` and
`ComplexPolar` produces `Answer::Complex` via `ComplexIdentity { check_polar: true }`; `ComplexPolyRoots` produces `RootSet` via
`Substitution` + `RootIsolation`; `CombinatoricsEval` and `BinomialExpansion`
produce `Expr` via `CombinatoricsCheck`; matrix and vector methods produce
`Expr` (or `Eigen`) via typed `MatrixCheck { kind }`; `SumFinite` produces
`Expr` via `SeriesCheck { FiniteDirect | Telescoping | GeometricSum }`;
`SeriesConvergence` and `SeriesRadius` produce `Answer::Series` via
`ConvergenceTest` and `PowerRadiusAndInterval`; `ConicClassify`,
`FunctionAnalyze`, `OdeFirstOrder`, and `OdeSecondOrder` produce their
dedicated answers via `ConicCheck`, `FunctionAnalysisCheck`, and
`OdeCheck { form }`.

---

## 3. Independent Verification Architecture (M4)

`verify/` stays strictly independent per `tools/ci/check_modularity.sh` and
reuses existing `verify::{diff, trig_equiv, calc_verify, sturm, eval}` plus
`canon::{surd, interval}` only.

New verifier modules (each within file-size caps):

- `verify/complex_verify.rs`: rectangular identity plus optional polar
  certificate (`modulus`, principal `argument` in `(-pi, pi]`, `polar`,
  `exponential`); polynomial roots substitute to zero with exact degree
  accounting.
- `verify/comb_verify.rs`: exact checks via
  `math_core::num::{Int::factorial, Int::choose, Int::perm}`; binomial
  expansion checked by coefficient-wise comparison. Never calls an external
  integer library directly.
- `verify/matrix_verify.rs`: arithmetic by exact entry-wise recomputation;
  determinant by expansion/Laplace recomputation; inverse by `A * A^-1 = I`;
  rank by canonical row-reduced rank; eigen by `char_poly` recomputation,
  `(A - λI) v = 0` per pair, eigenvector normalization, and sorted-order
  checks; dot/cross/norm by exact coordinate recomputation.
- `verify/series_verify.rs`: finite sums by direct evaluation or telescoping
  difference or geometric formula; convergence tests by the declared
  `SeriesTestKind`; radius verified as `radius == 1/L` with every finite
  interval endpoint substituted and tested. Never emits `Proved` when an
  underlying limit is `Numeric`.
- `verify/conic_verify.rs`: `(delta, Delta)` invariant kind check, rotation
  substitution back to the original `(x, y)` proportional polynomial identity,
  and verification of vertices, foci, eccentricity, and asymptotes.
- `verify/func_verify.rs`: domain, intercepts, parity, asymptotes,
  `f' = 0` critical points, `f'' = 0` inflection points, and graph-sample
  bound checks.
- `verify/ode_verify.rs`: explicit and particular forms by `y'`/`y''`
  substitution through `verify::diff` plus trig-equivalence (including
  `e^(a*x)*sin/cos(b*x)` products) and initial-value evaluation; implicit
  forms by `y' = -(dF/dx)/(dF/dy)` with `dF/dy != 0`; singular solutions by
  zero substitution; excluded values matched against divisor zeros.

---

## 4. Solver Algorithms & YAML Rules

- **Rules**: add ~28 YAML rules across 7 M4 packs (`rules/complex/`,
  `rules/combinatorics/`, `rules/matrices/`, `rules/series/`,
  `rules/conics/`, `rules/functions/`, `rules/odes/`), each validated by
  `RuleRegistry::builtin()` with positive, negative, and domain-boundary test
  matrices plus RU+EN `explanations.json` entries (**+~95 keys**).
- **Complex (`engine/complex.rs`)**: rectangular arithmetic, modulus/argument
  normalization, polar and exponential forms, quadratic and factorable
  higher-degree polynomial roots over complex numbers.
- **Combinatorics (`engine/combinatorics.rs`)**: exact factorial/choose/perm
  evaluation within budgets, binomial expansion up to `MAX_BINOMIAL_EXP`.
- **Matrices/vectors (`engine/matrix.rs`)**: exact addition, multiplication,
  determinant, inverse (adjugate/row reduction), rank, characteristic
  polynomial, eigenvalues and eigenvectors for factorable degree `<= 2`
  cases, dot/cross/norm for vectors.
- **Sums/series (`engine/series.rs`)**: finite closed forms (arithmetic,
  geometric, telescoping, polynomial sums), convergence battery
  (`nth-term`, ratio, root, alternating Leibniz, limit comparison, p-series,
  geometric, telescoping), radius and interval of convergence for power
  series.
- **Conics (`engine/conics.rs`)**: invariant classification with 2x2
  `delta` and 3x3 `Delta`, completing the square, exact rotation handling,
  center/foci/vertices/eccentricity/asymptotes/directrices extraction.
- **Function analysis (`engine/functions.rs`)**: domain, intercepts, parity,
  asymptotes, critical/inflection points, extrema, and deterministic
  fixed-point graph sampling within `MAX_GRAPH_SAMPLES`.
- **ODEs (`engine/ode.rs`, `engine/ode_second.rs`)**: 1st-order separable,
  linear (integrating factor), Bernoulli, homogeneous, and exact equations;
  2nd-order linear constant-coefficient homogeneous and polynomial/exp/trig
  right-hand sides (undetermined coefficients); initial-value application;
  singular and excluded-value bookkeeping with `Complete` only for linear
  1st-order and linear constant-coefficient 2nd-order problems.

---

## 5. Task Breakdown (`M4-01` .. `M4-14`)

Wave sharding rule: parallel waves never touch overlapping contract files.
Contract files (`crates/math-core/src/ast/*`, `crates/math-core/src/verify/*`
dispatch, `data/explanations.json` schema) are owned by exactly one task per
wave; later tasks integrate by appending new modules only.

```text
M4-01 (Cross-crate M4 contract: ast/m4_types.rs, ids, method_names, convert, ord) [Review]
 ├──> M4-02 (Canon: matrices, sums, determinants, func-calls, complex funcs)
 ├──> M4-03 (Verify Pt1: complex + combinatorics + matrix + vector) [Review]
 │     └──> M4-04 (Verify Pt2: series + conic + function + ODE) [Review]
 └──> M4-05 (Rule DSL M4 extensions + RU/EN catalog +95 keys)
       ▼
       ├──> M4-06 (Complex + combinatorics engines + YAML packs) [Review]
       ├──> M4-07 (Matrix/vector engine + YAML pack) [Review]
       ├──> M4-08 (Sums/series engine + YAML pack) [Review]
       ├──> M4-09 (Conics + function-analysis engines + YAML packs) [Review]
       └──> M4-10 (ODE 1st/2nd-order engines + YAML pack) [Review]
             ▼
             M4-11 (CLI --complex/--polar/--conic/--analyze/ODE flags, math-steps RU/EN, math-ffi DTOs) [Review]
             ├──> M4-12 (70,000-case fuzz + 8-class adversarial gate) [Review]
             └──> M4-13 (tools/seedgen Tier T7 + LADDER_VERSION 3) [Review]
                   └──> M4-14 (SymPy oracle >= 280, benches, docs, tag v0.4.0)
```

| Task | Scope & Key Deliverables | Min Tests | Blind Review | Definition of Done |
|---|---|---|---|---|
| **`M4-01`** | Atomic M4 contract: `ast/m4_types.rs` (budgets + all helper types), `ast/{expr,ids,domain,types,ord,method_names}.rs` extensions, wire `to_expr`/`to_core_node` for `SigmaDefinite`/`Matrix`/`Determinant*`/`Function`/`Imaginary`, corpus round-trip tests. | 45 | **Yes** | All crates compile; pinned `Ord` rank test passes; rectangular/nesting validation tests pass; `make ci` zero warnings. |
| **`M4-02`** | `canon/` M4 rules: element-wise matrix canon, non-commutative `Mul` handling, 1x1 `Det` fold, `Sum`/`FuncCall`/complex-func normalization, idempotence tests. | 40 | No | Idempotence + non-commutativity tests pass; `make ci` zero warnings. |
| **`M4-03`** | Independent `verify/{complex,comb,matrix}_verify.rs` + `num` combinatorics helpers + dispatch wiring. | 60 | **Yes** | Adversarial wrong-arithmetic/determinant/inverse/eigen/combinatorics cases rejected; zero forbidden imports; `make ci` zero warnings. |
| **`M4-04`** | Independent `verify/{series,conic,func,ode}_verify.rs` + `Obligation`/`VerifyFailure` dispatch. | 65 | **Yes** | Wrong sum/radius/endpoint, wrong conic kind/rotation, wrong parity/asymptote/extremum, wrong ODE residual/IVP, and `Numeric`-limit `Proved` forgery all rejected; `make ci` zero warnings. |
| **`M4-05`** | Rule DSL M4 extensions + RU/EN `explanations.json` delta (+~95 keys) + `catalog_audit`. | 20 | No | All M4 rules validate; arity audit passes; `make ci` zero warnings. |
| **`M4-06`** | `engine/complex.rs` + `engine/combinatorics.rs` + YAML packs (rectangular/polar, poly roots, factorial/choose/perm, binomial). | 55 | **Yes** | Corpus complex/combinatorics cases 100% `Proved`; `make ci` zero warnings. |
| **`M4-07`** | `engine/matrix.rs` + YAML pack (arith, det, inverse, rank, eigen, vectors). | 55 | **Yes** | All matrix/vector corpus cases verified incl. `A*A^-1=I`; `make ci` zero warnings. |
| **`M4-08`** | `engine/series.rs` + YAML pack (finite sums, convergence battery, radius/interval). | 55 | **Yes** | All sums/series corpus cases verified incl. endpoint checks; `make ci` zero warnings. |
| **`M4-09`** | `engine/conics.rs` + `engine/functions.rs` + YAML packs (invariants, rotation, analysis, sampling). | 60 | **Yes** | All conics/function corpus cases verified incl. rotation round-trip and sample bounds; `make ci` zero warnings. |
| **`M4-10`** | `engine/ode.rs` + `engine/ode_second.rs` + YAML pack (separable/linear/Bernoulli/homogeneous/exact, const-coeff 2nd-order, IVP, singular/excluded). | 65 | **Yes** | All ODE corpus cases verified; `Complete` only where licensed; `make ci` zero warnings. |
| **`M4-11`** | CLI (`--complex`, `--polar`, `--conic`, `--analyze`, ODE/`--method` flags, text/JSON), `math-steps` M4 RU/EN rendering, `math-ffi` M4 DTOs. | 40 | **Yes** | End-to-end CLI/steps/FFI tests pass in EN & RU; M1-M3 snapshots unchanged; `make ci` zero warnings. |
| **`M4-12`** | **70,000-case fuzz** (`>= 10,000` seeded cases x 7 topics, pinned seeds, CI smoke `500/topic`, full release run) **+ enumerated 8-class adversarial mutation gate at 100% rejection**. | 30 | **Yes** | 0 panics, 0 false `Proved`, 100% mutation rejection with per-class breakdown. |
| **`M4-13`** | `tools/seedgen` Tier `T7` (~28 M4 families covering 100% of 58 `MethodId`s, independent `PlantedTruth` obeying `check_modularity.sh`, `LADDER_VERSION = 3`, per-seed immutability regression for `T0..T6` & `T8` + new pinned digest). | 25 | **Yes** | Tier coverage 100%, immutability regression green, digest pinned. |
| **`M4-14`** | Offline SymPy 1.14.0 M4 oracle (`>= 280` cases, `>= 40`/topic, `>= 98%` agreement, explained divergences only, M1-M3 `773/773` gate every merge), Criterion benches (`<= 30 ms` p99, RSS `<= 30 MiB`), `docs/{RULES,known-gaps,PLAN}.md` + `CHANGELOG.md`, tag `v0.4.0`. | 15 | No | Oracle + bench + deny green; docs and changelog updated; tag `v0.4.0` created. |

---

## 6. Verification Risk Register (M4)

| Risk | Affected Feature | Mitigation |
|---|---|---|
| **False `Proved` on series with a numerically-checked limit** | Series convergence/radius | `SeriesCheck` inspects the underlying limit confidence and rejects `Proved` unless every limit is symbolic; fuzz gate asserts zero false `Proved`. |
| **Matrix commutativity bug (`A*B = B*A`)** | Matrix arithmetic | Non-commutative canon rule plus `MatrixCheck::Arithmetic` recomputation in fixed order; mutation gate flips factor order. |
| **Wrong eigenpair accepted** | Eigen solver | Independent `(A - λI)v = 0` check, `char_poly` recomputation, normalization and sort-order checks. |
| **Wrong conic kind or silently dropped rotation** | Conic classification | `(delta, Delta)` invariant check plus rotation substitution back to the original polynomial identity. |
| **Graph sample outside the true graph or across a pole** | Function analysis | `FunctionAnalysisCheck` re-evaluates deterministic fixed-point samples inside declared bounds and rejects cross-pole segments. |
| **Incomplete ODE completeness claim** | ODE solvers | `Complete` is licensed only for linear 1st-order and linear constant-coefficient 2nd-order; all nonlinear classes emit `SoundOnly`. |
| **Budget bypass (huge factorial, matrix, sum, or graph)** | All M4 solvers | Single-sourced constants in `m4_types.rs` enforced at parse, canon, solve, and verify layers with `OutOfScope` / `BudgetExceeded`. |
| **Seedgen solver coupling** | `tools/seedgen` T7 | Independent `PlantedTruth` only; `check_modularity.sh` seedgen gate plus immutability regression for earlier tiers. |
