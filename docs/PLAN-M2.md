# RustMath — Milestone 2 (`v0.2.0` Algebra) Specification & Implementation Plan

## 1. Context, Scope & Acceptance Criteria

Milestone 2 (`v0.2.0`) extends the verified M1 Rust core (`v0.1.0-m1-core`) across the algebra curriculum defined in `ROADMAP.md` §Milestone 2: univariate polynomials over `Q` (GCD, factorization), rational expressions (`together`/`cancel`), powers/roots/logarithms, algebraic and transcendental equations (higher-degree factorable/binomial polynomial, rational, radical, exponential, logarithmic, absolute value), inequalities (linear, polynomial/quadratic, rational, absolute value, single-step radical/exp/log), parametric equations and parametric inequalities with exact case analysis, and 2×2 / 3×3 linear systems with multiple verified methods and degenerate/parametric case handling.

All public Rust types, constructors, `VerificationContext`, and `Report` definitions live normatively in **`docs/ARCHITECTURE.md` (v0.3)**, which remains the sole source of truth for the `math-core` public contract.

### 1.1 Hard Invariants & Resource Budgets
1. **Zero Python in runtime**: `math-core`, `math-steps`, and `math-ffi` contain zero Python runtime; `math-oracle` is strictly dev/CI-only.
2. **Verified steps only**: Every step in `Solution::steps`, every `AlternativeSolution::steps`, and every `ConditionalBranch::steps` passes `verify_step`, and every completed `Solution` passes `verify(&Solution)` with `Confidence::Proved` (`Confidence::Numeric` remains unused in M2).
   - **Alternative-method failure policy** (matches M1 `engine/api.rs`): if an alternative fails verification or disagrees with the primary answer, that alternative is dropped cleanly; if primary fails, the first verified alternative is promoted; if every candidate fails, `solve` returns `Err(Unsupported::VerificationFailed { .. })`.
   - **Branch failure policy**: if any branch of an `Answer::Conditional` fails verification, the entire conditional candidate is rejected (`Unsupported::VerificationFailed`).
3. **Determinism**: Strictly `BTreeMap`/`BTreeSet`, pinned structural `Ord` on `Expr`/`Guard`/`Condition`, value-aware `cmp_endpoint` for real intervals, canonical RREF free-variable selection.
4. **Safety & explicit algorithmic budgets**:
   - `#![forbid(unsafe_code)]`, zero `unwrap`/`expect`/`panic` outside `#[cfg(test)]`.
   - `MAX_INT_BITS: u64 = 65_536` (`num/mod.rs`).
   - `MAX_PARSE_DEPTH: usize = 64` (`parser/mod.rs`).
   - `MAX_EXPR_DEPTH: usize = 128` (`ast/convert.rs` & `canon/mod.rs`).
   - `MAX_EXPR_NODES: usize = 4_096` (`ast/expr.rs`, prevents term-count blowup in parametric substitution & determinant expansion; overflow returns `Unsupported::OutOfScope("expr_node_budget_exceeded")`, or `VerifyFailure::BudgetExceeded("expr_node_budget_exceeded")` inside `verify`).
   - `MAX_POLY_DEGREE: u32 = 8` (matches M1 `engine/classifier.rs` coefficient extraction cap; applies to univariate target polynomials and single-parameter system determinants; M1 solved degree `<= 2`, M2 extends solving to degree `<= 8`).
   - Rational Root Theorem budget (`poly/factor.rs`): denominators of rational coefficients are cleared first to a primitive `IntPoly`; candidate `p/q` enumeration is capped directly at `MAX_RRT_CANDIDATES: usize = 1_024` (with `|leading|, |const| <= 10^9`); overflow returns `Unsupported::OutOfScope("factor_budget_exceeded")`.
   - `MAX_CONDITIONAL_BRANCHES: usize = 16` (`ast/conditional.rs`, sufficient for all M2 parametric linear/quadratic equations/inequalities and single-parameter 2×2/3×3 systems; overflow returns `Unsupported::OutOfScope("conditional_branch_budget")`).
5. **Modularity**: Soft cap 350 LOC, hard cap 500 LOC per `.rs` file (`tools/ci/check_modularity.sh` zero warnings), function length <= 60 LOC (`clippy.toml`).

### 1.2 Mandatory M2 Acceptance Criteria (`v0.2.0` Desktop Release Gate)
1. **Differential Oracle (`make oracle`, offline SymPy 1.14.0)**:
   - M1 regression suite (`crates/math-oracle/fixtures/m1_corpus.json`, 101 cases; M1-polish baseline = 735 workspace tests): **100%** agreement (0 regressions).
   - M2 non-parametric corpus (`crates/math-oracle/fixtures/m2_corpus.json`, 300+ cases across 15 topics with >= 20 cases per topic: (1) poly expand/factor, (2) rational exprs, (3) powers/roots/logs, (4) higher-degree poly eqs, (5) rational eqs, (6) radical eqs, (7) exp eqs, (8) log eqs, (9) abs eqs, (10) linear ineqs including `!=`, (11) poly/quad ineqs, (12) rational ineqs, (13) abs ineqs, (14) transcendental ineqs, (15) 2×2 & 3×3 numeric systems): **`>= 98%`** exact symbolic agreement (`agreed / total_m2_corpus >= 0.98`), with **0 unexplained disagreements**. An `Unsupported` response on an M2 corpus case counts as a disagreement unless explicitly justified and proved in `docs/known-gaps.md`.
   - Exact per-`Answer` comparison rules against SymPy:
     - `Answer::Expr(e)` -> `diff = simplify(rust - sympy)`; accept if `diff == 0` or `rust.equals(sympy) is True` under real/positive domain assumptions (tri-state `None` counts as disagreement, never silent pass).
     - `Answer::RootSet { roots, .. }` -> for numeric equations, exact real multiset equality using `Poly.roots()` (polynomials) or `solveset(..., S.Reals)` (non-polynomials); for solve-for-variable symbolic roots, symbolic equality against SymPy `solve(eq, var)`. `NoSolution { base_set: Real } <-> S.EmptySet`; unconstrained `Identity <-> S.Reals` (constrained `Identity(d)` checked against `S.Reals - excluded_domain(d)`).
     - `Answer::IntervalSet { var, intervals }` -> convert Rust intervals to SymPy `Union` of `Interval` objects and assert `rust_set.symmetric_difference(sympy_set) == S.EmptySet` (handles `Complement` for `!=`, `Union`, `Interval`, `S.Reals`, `S.EmptySet` uniformly!). Empty solution sets are ALWAYS emitted as `Answer::NoSolution { base_set: Real }`, NEVER `IntervalSet { intervals: [] }`; all-real inequality solutions are ALWAYS emitted as `Answer::IntervalSet { var, intervals: [Interval::all_reals()] }`.
     - `Answer::SystemSolution { assignments, free_vars, .. }` -> substitute `assignments` into every original equation and verify all residuals simplify to `0`, AND verify `free_vars` matches the canonical pivot/free-variable selection against SymPy `linsolve(eqs, sorted_unknowns)`!
2. **Hand-Verified Parametric & Multi-Method Acceptance Suite (`>= 25` hand-verified cases + 1 explicit witness tuple per measure-zero branch + 200 seeded deterministic random rational parameter tuples verifying exactly one branch fires and matches numeric `solve()`)**:
   - `a*x^2 + b*x + c = 0` (`target_var = x`, 3 parameters): exact **6-branch** mutually exclusive & exhaustive `Answer::Conditional`:
     1. `a = 0 ∧ b = 0 ∧ c = 0` -> `Answer::Identity(Domain::real())`
     2. `a = 0 ∧ b = 0 ∧ c != 0` -> `Answer::NoSolution { base_set: Real }`
     3. `a = 0 ∧ b != 0` (`NonZero(b)`) -> `Answer::RootSet { [-c/b (mult 1)], Complete }`
     4. `a != 0 ∧ b^2 - 4ac < 0` -> `Answer::NoSolution { base_set: Real }`
     5. `a != 0 ∧ b^2 - 4ac = 0` (`NonZero(a), Zero(b^2-4ac)`) -> `Answer::RootSet { [-b/(2a) (mult 2)], Complete }`
     6. `a != 0 ∧ b^2 - 4ac > 0` (`NonZero(a), Positive(b^2-4ac)`) -> `Answer::RootSet { [(-b - sqrt(D))/(2a), (-b + sqrt(D))/(2a)], Complete }`
   - `x^2 > a`, `x^2 >= a`, `x^2 < a`, `x^2 <= a` (`target_var = x`): exact **3-branch** `Answer::Conditional` over `a < 0`, `a = 0`, `a > 0` (using `NoSolution { base_set: Real }` where a branch is empty, e.g. `x^2 < a` for `a <= 0`, and `IntervalSet` otherwise!).
   - `a*x > b` (`target_var = x`): exact **4-branch** `Answer::Conditional`: `a > 0 -> (b/a, +inf)`, `a < 0 -> (-inf, b/a)`, `a = 0 ∧ b < 0 -> (-inf, +inf)`, `a = 0 ∧ b >= 0 -> NoSolution { base_set: Real }`.
   - `a*x + b >= 0` (`target_var = x`): exact **4-branch** `Answer::Conditional`: `a > 0 -> [-b/a, +inf)`, `a < 0 -> (-inf, -b/a]`, `a = 0 ∧ b >= 0 -> (-inf, +inf)`, `a = 0 ∧ b < 0 -> NoSolution { base_set: Real }`.
   - Solve-for-variable:
     - `2x + 3y = 6` (`target_var = y`) -> `RootSet { [2 - (2/3)x (mult 1)], Complete }`.
     - `a*y + b*x = c` (`target_var = y`) -> exact **3-branch** `Answer::Conditional`: `a != 0` (`NonZero(a)`) -> `RootSet { [(c - b*x)/a] }`; `a = 0 ∧ b*x - c = 0` -> `Answer::Identity(Domain::real())`; `a = 0 ∧ b*x - c != 0` -> `Answer::NoSolution { base_set: Real }`.
   - Multi-method systems (`ROADMAP.md` §Milestone 2): non-degenerate 2×2 and 3×3 numeric systems return primary (`SystemGaussian`) plus **4** verified alternatives (`SystemSubstitution`, `SystemElimination`, `SystemCramer`, `SystemMatrixInverse` — 5 total methods) all agreeing on the exact `SystemSolution`.
   - Degenerate & single-parameter systems:
     - `{x+y=2, 2x+2y=4}` -> `SystemSolution { assignments: {x: 2-y}, free_vars: [y] }`
     - `{x+y=1, x+y=2}` -> `NoSolution { base_set: Real }`
     - `{a*x+y=1, x+a*y=1}` (`system_vars = [x, y]`) -> exact **3-branch** `Answer::Conditional`: `a - 1 = 0` -> `SystemSolution { {x: 1-y}, free_vars: [y] }`; `a + 1 = 0` -> `NoSolution { base_set: Real }`; `a - 1 != 0 ∧ a + 1 != 0` -> `SystemSolution { {x: 1/(a+1), y: 1/(a+1)}, free_vars: [] }`.
3. **Desktop Performance Budgets (`make bench`, Criterion `--quick` + explicit 256-sample p99 assertions after 16 warmup iterations, matching M1 `m1_budgets.rs`)**:
   - Live typing parse + canon p99 `<= 20 ms`
   - Full quadratic `<= 5 ms`
   - Full 3×3 linear system (primary + 4 alternatives) `<= 30 ms`
   - Worst-case M2 micro-benchmarks (parametric 3×3, degree-6 RRT factoring, rational sign chart): each `<= 30 ms`
   - Release CLI binary peak RSS (`./target/release/math-core` compiled first, then timed directly via `/usr/bin/time -v`, NOT `cargo run`) `<= 30 MiB`
   *(On-device mobile re-verification is tracked separately per `ARCHITECTURE.md` and does NOT block release tag `v0.2.0`.)*
4. **Quality & Review Gates**:
   - `make ci` (fmt + clippy `-D warnings` + zero modularity warnings + `>= 1,100` passing tests verified via `cargo test --workspace --exclude math-oracle | awk '/test result:/ { sum += $4 } END { print sum; exit (sum < 1100) }'`).
   - `make deny` clean.
   - Independent blind diff-review (merge blocked until approved or all Blocker/Major findings resolved) on: `M2-01`, `M2-03`, `M2-05a`, `M2-05b`, `M2-08`, `M2-09`, `M2-10`, `M2-11`, `M2-12`, `M2-13a`, `M2-13b`.

---

## 2. IR Promotions, Canonical Function Forms & Semantics

### 2.1 Promoted M2 Wire `CoreNodeType`s (6 Existing Nodes in the 143-Node Contract)

All 6 nodes already exist in `ALL_NODE_TYPES` (143 variants in `ast/node_type.rs`) and are already parsed by `parser/keywords.rs`; M2 promotes them from `Expr::Opaque` to typed `Expr` in `ast/convert.rs`:

| Wire `CoreNodeType` | Typed `Expr` Construction (`to_expr`) | Canonical Normal Form (`canon`) | Wire Round-Trip (`to_core_node` on canonical `Expr`) |
|---|---|---|---|
| `ROOT` | `Expr::root(degree, radicand)` (`FuncKind::Root`, `[deg, rad]`) | `Root(2, x) -> Sqrt(x)`; `Root(n, a^n)` reduces for integer/rational `a` (odd `n` preserves sign, even `n` -> `Abs(a)`); irreducible `n >= 3` stays `Root(n, rad)` | `Sqrt(x) -> ROOT2([x])`; `Root(n, x)` (`n != 2`) -> `ROOT([n, x])` |
| `LN` | `Expr::ln(arg)` (`FuncKind::Ln`, `[arg]`) | `Ln(1) -> 0`, `Ln(Const(E)) -> 1`, `Ln(Pow(Const(E), k)) -> k` | `Ln(x) -> LN([x])` |
| `LOG10` | `Expr::log10(arg)` (`FuncKind::Log10`, `[arg]`) | `Log10(1) -> 0`, `Log10(10^k) -> k` | `Log10(x) -> LOG10([x])` |
| `LOG` | `Expr::log(arg, base)` (`FuncKind::Log`, `[arg, base]`) | `Log(x, Const(E)) -> Ln(x)`, `Log(x, 10) -> Log10(x)`, `Log(1, b) -> 0` (`b > 0, b != 1`), `Log(b^k, b) -> k` (`b > 0, b != 1`) | `Log(arg, base) -> LOG([arg, base])` |
| `EXP` | `Expr::pow(Expr::constant(MathConst::E), arg)` (no `FuncKind::Exp` duplicate!) | Standard power rules on `Pow(Const(E), arg)`: `e^0 -> 1`, `e^a * e^b -> e^(a+b)` | `Pow(Const(E), arg) -> POWER([CONSTANT("e"), arg])`; canonical round-trip `canon(to_expr(to_core_node(e))) == canon(e)` holds identically |
| `SYSTEM` | `Expr::system(children)` (`Expr::System(Vec<Expr>)`) | Each child canonicalized; non-equation validation is owned solely by `engine/classifier.rs` (`invalid_system`) | `System(eqs) -> SYSTEM(eqs)` |

*Notes*: All prose examples use arg-first `log(arg, base)` matching wire `LOG([arg, base])`. `MathConst::I` and `BaseSet::Complex` remain in the public contract from M1 and are unreachable in M2 (`allow_complex = true -> Unsupported::OutOfScope("complex_roots: M4")`).

### 2.2 Semantic Interval Ordering & Coalescing (`ast/interval.rs` + `canon/interval.rs`)
- `Interval::new(lower, upper)` (`ast/interval.rs`) enforces structural bound validity (`NegInf`/`PosInf` non-inclusive, `lower != PosInf`, `upper != NegInf`). Semantic ordering and coalescing live in `canon/interval.rs` (`cmp_endpoint`, `coalesce_intervals`) to avoid any `ast <-> canon` dependency cycle.
- `Answer::IntervalSet` invariant: `intervals` is non-empty (empty solution sets use `Answer::NoSolution { base_set: Real }`), strictly sorted by `cmp_endpoint`, disjoint, and coalesced.
- `coalesce_intervals` returns `Err(Unsupported::OutOfScope("unorderable_interval_endpoint"))` whenever `cmp_endpoint` returns `None`.
- Canonical M2 equation answers: `2^x = 5 -> Log(5, 2)`, `e^x = 3 -> Ln(3)`, `10^x = 7 -> Log10(7)`, `x^3 = 2 -> Root(3, 2)`, `x^4 = 2 -> {-Root(4, 2), Root(4, 2)}`, `x^4 = -2 -> NoSolution { base_set: Real }`, `x != 3 -> IntervalSet { (-inf, 3) ∪ (3, +inf) }`.
- Single-branch `Answer::Conditional` with an empty `Condition` MUST be collapsed to its bare inner `Answer` by `solve`. `ConditionalBranch::domain.constraints` MUST be a superset of the guards in `ConditionalBranch::condition`.
- `pub fn QuadSurd::cmp_real(&self, other: &Self) -> Result<Ordering, Unsupported>` compares `a1 + b1*sqrt(d1)` vs `a2 + b2*sqrt(d2)` for arbitrary `d1, d2 >= 1` by sign analysis and exact rational squaring (budget overflow returns `Err(Unsupported)`, NEVER panics or falls back to float).
- `pub fn cmp_endpoint(lhs: &Endpoint, rhs: &Endpoint, cond: &Condition) -> Option<Ordering>` supports the exact M2 endpoint set:
  1. `NegInf < Finite(_) < PosInf`.
  2. Arbitrary `Q(sqrt(d))` surds via `QuadSurd::cmp_real` (`Err` maps to `None`).
  3. Rational multiples of odd `n`-th roots `r * root(n, c)` (same odd `n`): compare `r^n * c` in exact `Rat`.
  4. Same-base log constants `ln(q1)` vs `ln(q2)`, `log10(q1)` vs `log10(q2)`, `log(q1, b)` vs `log(q2, b)` for positive `Rat` `q1, q2` (`b > 1` order-preserving, `0 < b < 1` reversed; surd/symbolic arguments return `None`).
  5. Parametric endpoints for M2 parametric inequalities (`±sqrt(a)` under `a > 0`, `b/a` vs `±inf`, `±sqrt(a - b)` under `a - b > 0`): derive sign of `rhs - lhs` directly from `cond` guards.
  6. Anything outside cases 1–5 returns `None` -> rejected cleanly.
- **`coalesce_intervals(intervals: Vec<Interval>, cond: &Condition) -> Result<Vec<Interval>, Unsupported>`**: accepts arbitrary (possibly unsorted or overlapping) non-empty intervals, sorts by `(lower.endpoint(), !lower.is_inclusive())` via `cmp_endpoint`, and merges consecutive `left`, `right` iff `cmp(left.upper(), right.lower()) == Greater` OR (`Equal` AND (`left.upper().is_inclusive() || right.lower().is_inclusive()`)). Thus `(-inf, 0) ∪ (0, +inf)` stays two disjoint intervals; `(-inf, 0) ∪ [0, +inf)` merges to `(-inf, +inf)`.

### 2.3 Canonical `Guard`, `Condition` & Flat `ConditionalBranch` (`ast/conditional.rs`)
- `Guard::from_rel(op: RelOp, lhs: Expr, rhs: Expr) -> Result<Self, Unsupported>` computes `diff = canon_expand(lhs - rhs)?`, converts polynomial `diff` to primitive integer-coefficient polynomial (multiplying by LCM of rational denominators, dividing by positive integer GCD content), and if the leading term (highest structural `Ord` monomial) has a negative coefficient, multiplies by `-1` and flips `op` (`< <-> >`, `<= <-> >=`; `=`, `!=` unchanged). Thus `(1/2)a - 1 != 0`, `2a - 4 != 0`, and `4 - 2a != 0` ALL canonicalize identically to `a - 2 != 0`!
- `Condition` stores `BTreeSet<Guard>`.
- `ConditionalBranch` stores `condition`, `steps: Vec<Step>` (branch-local), `answer: Box<Answer>` (MUST NOT be a nested `Answer::Conditional`), `domain`, and `confidence`. Branches in `Answer::Conditional` are flat leaves sorted deterministically by `branch.condition`.

### 2.4 Canonical Free-Variable Selection for Linear Systems
- Unknowns are ordered lexicographically by `SymbolId` (`x < y < z`).
- Exact rational RREF selects pivot columns `P` from left to right and non-pivot columns `F`. Bound variables = `{ vars[j] : j in P }`; `free_vars = [ vars[j] : j in F ]` (sorted).
- Consistent overdetermined systems (`eqs.len() > unknowns.len()`, capped at `eqs.len() <= 3`, e.g. 3×2) solve via `SystemGaussian` RREF -> unique `SystemSolution`, underdetermined `SystemSolution`, or `NoSolution { base_set: Real }`.

### 2.5 Normative Classification Precedence & Method->Phase Plan Table

#### Classification Precedence (`engine/classifier.rs`)
1. `Expr::Opaque` anywhere -> `Unsupported::OutOfScope("opaque_node_not_supported_in_m1")` (preserved unchanged for M1 snapshot stability).
2. `Opts::allow_complex() == true` -> `Unsupported::OutOfScope("complex_roots: M4")`.
3. `Expr::System(eqs)`:
   - `< 2` children or any non-`Rel(Eq, _, _)` child -> `Unsupported::OutOfScope("invalid_system")`.
   - Separate unknowns FIRST: if `opts.system_vars()` is `Some(vars)` (deduplicated, sorted; ignored on non-system inputs; any declared var absent from equations becomes a zero-column free variable), `unknowns = vars` and `params = free_symbols - unknowns`; else if `free_symbols.len() <= eqs.len()`, `unknowns = free_symbols` and `params = []`; else return `Unsupported::NeedsAssumption { reason: "parametric_system_specify_unknowns", symbols }`.
   - If `eqs.len() > 3 || unknowns.len() > 3 || unknowns.is_empty()` -> `Unsupported::OutOfScope("systems_over_3x3: M4")`.
   - If any equation is non-linear in `unknowns` -> `Unsupported::OutOfScope("nonlinear_systems: M4")`.
   - If `params.is_empty()` -> `ProblemKind::LinearSystem { vars: unknowns }`.
   - If `params.len() == 1` -> `ProblemKind::ParametricLinearSystem { vars: unknowns, param }`.
   - Else (`params.len() >= 2`) -> `Unsupported::OutOfScope("multi_param_system")`.
4. `Expr::Rel(op, lhs, rhs)`:
   - Resolve target: `opts.target_var()` if given; else if `free_symbols.len() == 1` infer it; else if `free_symbols.is_empty()` -> `LinearEq { var: None }` (for `Eq`) or `LinearIneq { var: None }` (for `op != Eq`); else `Unsupported::NeedsAssumption { reason: "multiple_variables_specify_target", symbols }`.
   - Parameters `free_symbols - {target}` non-empty (all non-target symbols are treated uniformly as symbolic parameters):
     - `op == Eq`: degree 1 or 2 in `target` with polynomial parameter coeffs (`1..=6` non-target symbols, covering `a*x^2+b*x+c=0` and `a*y+b*x=c` wrt `y`) -> `ProblemKind::ParametricEq`; else `Unsupported::OutOfScope("parametric_form_not_supported")`.
     - `op != Eq`: supported parametric templates (`a*x <op> b`, `a*x + b <op> c`, `x^2 <op> a`, `x^2 + b <op> a`) -> `ProblemKind::ParametricIneq`; else `Unsupported::OutOfScope("parametric_ineq_form_not_supported")`.
   - No parameters, `op != Eq`: ordered precedence: `AbsIneq` -> `TranscendentalIneq` (single-step radical/exp/log; mixed forms -> `"mixed_transcendental_equation"`) -> `RationalIneq` (variable in denominator) -> `PolyIneq` (deg `2..=8`) -> `LinearIneq`.
   - No parameters, `op == Eq`: ordered precedence: `AbsoluteEq` -> `LogarithmicEq` -> `ExponentialEq` -> `RadicalEq` -> `RationalEq` -> `HigherPolyEq` (deg `3..=8`) -> M1 `QuadraticEq` / `LinearEq`. Mixed forms (`x + 2^x = 5`, `2^x = x^2`) return `"mixed_transcendental_equation"`; multi-radical forms whose roots fall outside `Q(sqrt(d))` return `"nested_radicals"`.
5. Non-relational `Expr`:
   - Contains `Root`/`Ln`/`Log10`/`Log`/`Abs` or `Pow(Const(E), _)` -> `ProblemKind::PowersLogsExpr`
   - Contains division with variable in denominator -> `ProblemKind::RationalExpr`
   - Univariate polynomial with degree `2..=8` -> `ProblemKind::PolynomialExpr`
   - Else M1 `ProblemKind::Arithmetic`.

#### Normative `MethodId -> [PhaseId]` Plan Table

| `MethodId` | Ordered `PhaseId` Sequence |
|---|---|
| `PolyStandard` | `[NormalizeExpr, EvalExactArith, FinalCanonical]` |
| `PolyFactoring` | `[NormalizeExpr, FactorPolynomial, FinalCanonical]` |
| `RationalStandard` | `[CollectDomain, CombineFractions, ReduceFractions, FinalCanonical]` |
| `PowersLogsStandard` | `[CollectDomain, NormalizeExpr, SimplifyRadicals, ApplyLogRules, FinalCanonical]` |
| `HigherPolyRationalRoots` | `[NormalizeStandardForm, FactorPolynomial, ApplyInjective, ZeroProductSplit, VerifyAnswer]` |
| `RationalEqStandard` | `[CollectDomain, ClearDenominators, NormalizeStandardForm, FactorPolynomial, FilterDomainRoots]` |
| `RadicalEqIsolateSquare` | `[CollectDomain, IsolateRadical, RaiseBothSides, NormalizeStandardForm, FilterDomainRoots]` |
| `ExponentialEqStandard` | `[CollectDomain, SubstituteExponential, FactorPolynomial, AlignExpBase, ApplyInjective, NormalizeSides, FilterDomainRoots]` |
| `LogarithmicEqStandard` | `[CollectDomain, ApplyLogRules, ApplyInjective, NormalizeSides, FilterDomainRoots]` |
| `AbsoluteEqSplit` | `[IsolateAbs, SplitCases, FilterDomainRoots]` |
| `ParametricStandard` | `[NormalizeStandardForm, AnalyzeParameters]` |
| `InequalityLinear` | `[NormalizeSides, MoveVarsLeft, MoveConstsRight, CombineLikeTerms, DivideLeadingCoeff, BuildSignChart]` |
| `InequalitySignChart` | `[CollectDomain, NormalizeStandardForm, FactorPolynomial, BuildSignChart]` |
| `InequalityAbsSplit` | `[IsolateAbs, SplitCases, BuildSignChart]` |
| `InequalityTranscendental` | `[CollectDomain, IsolateRadical, RaiseBothSides, AlignExpBase, ApplyLogRules, BuildSignChart]` |
| `InequalityParametric` | `[NormalizeStandardForm, AnalyzeParameters]` |
| `SystemGaussian` | `[NormalizeSides, EliminateVariable, BackSubstitute, VerifyAnswer]` |
| `SystemSubstitution` | `[NormalizeSides, EliminateVariable, BackSubstitute, VerifyAnswer]` |
| `SystemElimination` | `[NormalizeSides, EliminateVariable, BackSubstitute, VerifyAnswer]` |
| `SystemCramer` | `[NormalizeSides, ComputeDeterminants, VerifyAnswer]` |
| `SystemMatrixInverse` | `[NormalizeSides, InvertMatrix, VerifyAnswer]` |
| `SystemParametric` | `[NormalizeSides, ComputeDeterminants, AnalyzeParameters]` |

*Candidate methods*: `LinearSystem` with `det(A) != 0` runs `[SystemGaussian, SystemSubstitution, SystemElimination, SystemCramer, SystemMatrixInverse]`; singular/non-square `LinearSystem` runs `[SystemGaussian]`; factorable `PolynomialExpr` runs `[PolyStandard, PolyFactoring]`; all other `ProblemKind`s map 1-to-1 to their dedicated `MethodId`.

---

## 3. Independent Verification & Trust Boundary (`verify/`)

### 3.1 Trust Boundary & Independent Procedures
- **Trusted exact arithmetic primitives** (pure algebra, zero heuristics): `num::{Int, Rat}`, `canon::surd::QuadSurd`, `canon::interval`, `poly::unipoly`, and `poly::multivar` (risk mitigated by dedicated algebraic property tests in `M2-02`).
- **Strictly forbidden inside `verify/`**: `poly::factor`, `rules`, `engine`, `canon::normalize`, `canon::eval` (deliverable in `M2-05a`: add grep guard to `tools/ci/check_modularity.sh` blocking `crate::(poly::factor|rules|engine|canon::(normalize|eval))` in non-test lines of `crates/math-core/src/verify/`!).
- **`verify` independently implements**:
  1. `verify/domain_check.rs`: private `is_total_expr` (no shared `canon::eval::is_total`), derives guards for negative integer powers (`d != 0`), fractional powers `x^(p/q)` with even `q` (`x >= 0`), `Sqrt(u)` / `Root(even, u)` (`u >= 0`), `Ln(u)` / `Log10(u)` (`u > 0`), `Log(u, b)` (`u > 0 ∧ b > 0 ∧ b - 1 != 0`). Extends `covers` so `Positive(g) => NonZero(g) ∧ NonNegative(g)` and `Negative(g) => NonZero(g)`.
  2. `verify/sturm.rs`: independent Sturm sequence real-root counter for `UniPoly` over `Q`. In `IntervalSignProof`, candidate critical points come from `IntervalSet` endpoints plus denominator poles/domain boundaries derived directly from `original_problem`; completeness is proved by checking that the count of distinct real polynomial roots among candidate points matches `sturm::real_root_count(poly)` (without calling `poly::factor`!), then evaluating the **original untouched inequality** at every boundary and exact interior cell sample point.
  3. `verify/eval.rs`: rational cross-multiplication (`P/Q == R/S` via `P*S - R*Q == 0` with guards), exact inverse identities (`Pow(Root(n, c), n) = c` requiring `c >= 0` for even `n`, `Pow(E, Ln(a)) = a` (`a > 0`), `Pow(10, Log10(a)) = a` (`a > 0`), `Pow(b, Log(a, b)) = a` (`a > 0, b > 0, b != 1`), `Ln(e^k) = k`, `Log10(10^k) = k`, `Log(b^k, b) = k`, `Abs(u^2) = u^2`), and **explicit parametric surd ring `SymQuadSurd`** (`A + B*s` where `A, B` are rational functions of `MultiPoly`, `s^2 = D` for the unique symbolic radicand `D` extracted from `Func(Sqrt, [D])`; multiple distinct symbolic radicands reject with `NonZeroResidual`; exact zero check reduces numerators modulo every `Constraint::Zero(g)`).
  4. **Symbolic completeness certificates for degree `<= 2` parametric branches**:
     - Linear `A*x + B = 0` under `NonZero(A)`: unique root `-B/A` proves `Completeness::Complete` (`RootIsolation { degree: 1 }`).
     - Quadratic `A*x^2 + B*x + C = 0` under `NonZero(A)`: `Negative(D)` proves `NoSolutionProof` (`4*A*f(x) = (2Ax+B)^2 - D > 0`); `Zero(D)` proves double root `-B/(2A)` modulo `Constraint::Zero(D)` (`RootIsolation { degree: 2 }`); `Positive(D)` proves Vieta sum/product in `SymQuadSurd` plus `r2 - r1 != 0` (`RootIsolation { degree: 2 }`).
     - Parametric quadratic inequalities (`x^2 <op> a`): `Negative(a) => x^2 - a > 0`; `Zero(a)` reduces to numeric `x^2 <op> 0`; `Positive(a)` factors `(x-s)(x+s)` with `-s < 0 < s` proved from `Positive(a)`.
  5. **`ImplicationStep` closure table** (`verify/solution.rs`): scan `steps` left-to-right; whenever `step[k].obligation == Obligation::ImplicationStep`, there MUST exist an index `m > k` whose obligation is `Obligation::DomainFilter` or `Obligation::NoSolutionProof` (for equations) OR `Obligation::IntervalSignProof` or `Obligation::NoSolutionProof` (for inequalities, since `IntervalSignProof` tests the original untouched inequality directly). Otherwise emit `VerifyFailure::UnfilteredImplication`. Any resource cap overflow inside `verify` emits `VerifyFailure::BudgetExceeded(code)`.
  6. `verify/solution.rs` & `verify/obligations.rs`: dispatch all 8 new M2 obligations, extend `NoSolutionProof` (range proofs for `a^u = c <= 0`, `|u| = c < 0`, `root(2k, u) = c < 0`, symbolic `Negative(D)`, always-false inequalities, inconsistent systems via independent RREF), extend `check_answer` for `IntervalSet`/`SystemSolution`/`Conditional`, and validate `Solution::target_vars` is non-empty for relational/system problems and a subset of `problem.free_symbols()`.

### 3.2 Parametric Partition Recognizer (`verify/param_verify.rs`)
Given flat leaf `branches` (rejecting any nested `Answer::Conditional`), `ParametricCaseSplit` reconstructs a complete mutually exclusive decision tree recursively over canonical `Guard`s:
1. Base case: 1 leaf with empty `Condition` -> valid.
2. Recursive step: find a canonical expression `g` present in every remaining leaf (or single-parameter constant-root set `{p - r_1 = 0, ..., p - r_k = 0}` plus complement `{p - r_1 != 0 ∧ ... ∧ p - r_k != 0}` where each `p - r_i` is canonical `Add([Symbol(p), Int/Rat(-r_i)])` with distinct constants `r_i`) matching one of the **four** complete split schemas:
   - Binary zero: `{g == 0}` vs `{g != 0}`
   - Ternary trichotomy: `{g < 0}` vs `{g == 0}` vs `{g > 0}`
   - Binary order: `{g <= 0}` vs `{g > 0}` or `{g < 0}` vs `{g >= 0}`
   - Finite constant-root split: `{p - r_1 == 0}`, ..., `{p - r_k == 0}` vs `{p - r_1 != 0 ∧ ... ∧ p - r_k != 0}`
   Partition leaves by matched guard, strip that guard from each sub-group, and recurse. If no valid split exists -> `VerifyFailure::ParametricPartitionIncomplete`.
3. Per-branch verification: for each branch `i`, use the parent `Solution::target_vars` as `VerificationContext::target_vars`, substitute single-parameter `p - r == 0` guards into `original_problem`, insert all guards into `branch_domain` (`== 0 -> Constraint::Zero(g)`, `!= 0 -> NonZero(g)`, `> 0 -> Positive(g)`, `>= 0 -> NonNegative(g)`, `< 0 -> Negative(g)`, `<= 0 -> NonNegative(-g)`), verify `branch.steps` and `branch.answer` (reducing residuals modulo `Constraint::Zero(g)`), and append `BranchReport { branch_index: i, .. }` to `Report::branch_reports`.

### 3.3 Exhaustive Out-of-Scope & NeedsAssumption Codes
- `OutOfScope`: `"opaque_node_not_supported_in_m1"`, `"complex_roots: M4"`, `"invalid_system"`, `"systems_over_3x3: M4"`, `"nonlinear_systems: M4"`, `"multi_param_system"`, `"det_irreducible_over_q"`, `"parametric_form_not_supported"`, `"parametric_ineq_form_not_supported"`, `"irreducible_high_degree_poly"`, `"factor_budget_exceeded"`, `"nested_radicals"`, `"mixed_transcendental_equation"`, `"conditional_branch_budget"`, `"expr_node_budget_exceeded"`.
- `NeedsAssumption`: `"multiple_variables_specify_target"`, `"parametric_system_specify_unknowns"`.

---

## 4. Module Ownership Map (Explicit Operations, Soft Cap 350 LOC)

- `crates/math-core/src/ast/`:
  - **Create**: `ids.rs` (moved `SymbolId`, `RuleId`, `TopicId`, `MethodId`, `PhaseId`, + `InjectiveKind`), `report.rs` (moved `VerifyFailure`, `StepReport`, `Report`, + `BranchReport`), `interval.rs`, `conditional.rs`
  - **Modify**: `mod.rs`, `expr.rs`, `types.rs`, `domain.rs`, `ord.rs`, `convert.rs`
- `crates/math-core/src/poly/`:
  - **Create**: `mod.rs`, `unipoly.rs` (trusted exact `UniPoly`), `multivar.rs` (trusted sparse `Q[vars]` polynomial for parametric coeffs/determinants/substitution), `factor.rs` (untrusted Yun/RRT/biquadratic/cubes), `rational.rs` (`together`/`cancel`)
- `crates/math-core/src/canon/`:
  - **Create**: `powers_logs.rs`, `interval.rs` (`cmp_endpoint`, `coalesce_intervals`)
  - **Modify**: `mod.rs`, `eval.rs`, `normalize.rs`, `surd.rs` (add `QuadSurd::cmp_real`)
- `crates/math-core/src/rules/`:
  - **Modify**: `mod.rs`, `schema.rs`, `registry.rs`, `pattern.rs`, `predicates.rs`
- `crates/math-core/src/engine/`:
  - **Create**: `alg_eq.rs`, `transcendental_eq.rs`, `parametric.rs`, `inequality.rs`, `ineq_extra.rs`, `systems.rs`, `systems_param.rs`
  - **Modify**: `mod.rs`, `api.rs`, `classifier.rs`, `plan.rs`, `runner.rs`, `kernels.rs`
- `crates/math-core/src/verify/`:
  - **Create**: `sturm.rs`, `ineq_verify.rs`, `domain_filter.rs`, `param_verify.rs`, `system_verify.rs`
  - **Modify**: `mod.rs`, `eval.rs`, `domain_check.rs`, `obligations.rs`, `solution.rs`
- `crates/math-core/rules/`:
  - **Create**: `polynomials/` (4 rules), `rational_expr/` (2 rules), `powers_logs/` (6 rules), `equations_m2/` (7 rules), `inequalities/` (6 rules), `systems/` (6 rules) = **31 YAML rules** (total 56 with M1).

---

## 5. Task Breakdown & Dependency Graph (`M2-01` .. `M2-15`, <= 4h per Task)

```text
M2-01 (Cross-Crate Contract) [Review]
 ├──> M2-02 (UniPoly + MultiPoly + QuadSurd::cmp_real + Interval cmp)
 │     ├──> M2-03 (Factoring + Rational together/cancel) [Review]
 │     └──> M2-05a (Verify Pt1: Domain/Eval/Sturm/Ineq/DomainFilter) [Review]
 │           └──> M2-05b (Verify Pt2: Parametric + Systems RREF) [Review]
 ├──> M2-04 (Canon: Powers/Roots/Logs/Abs)
 └──> M2-06 (Rule DSL + M2 Predicates + Kernels)
       ▼
       ├──> M2-07 (12 Expr Rules: Poly, Rational, Powers/Logs + Planner)
       ├──> M2-08 (Higher Poly, Rational, Radical Eqs) [Review]
       ├──> M2-09 (Exp, Log, Abs Eqs) [Review]
       ├──> M2-10 (Parametric Eqs + Solve-for-Var) [Review]
       ├──> M2-11 (Linear, Poly, Rational Ineqs) [Review]
       ├──> M2-12 (Abs, Transcendental, Parametric Ineqs) [Review]
       ├──> M2-13a (Numeric 2x2 & 3x3 Systems, 5 Methods) [Review]
       └──> M2-13b (Single-Param 2x2 & 3x3 Systems) [Review]
             ▼
             M2-14 (CLI --vars, math-steps RU/EN Catalog, math-ffi DTOs)
             └──> M2-15 (SymPy Oracle >=300 cases, Parametric Suite, Benches, Docs, Tag v0.2.0)
```

| Task | Est. | Scope & Key Deliverables | Min Tests | Blind Review | Definition of Done |
|---|---|---|---|---|---|
| **`M2-01`** | 3h | Atomic cross-crate contract: move `ast/ids.rs` & `ast/report.rs`, add `ast/{interval,conditional}.rs`, promote 6 M2 `CoreNode`s in `ast/convert.rs` + `ord.rs`, add `target_vars` to `Solution`/`AlternativeSolution`, `Constraint::{Negative, Zero}`, new `Answer`/`Obligation`/`VerifyFailure`/`TopicId`/`MethodId`/`PhaseId`/`Opts::system_vars`; add mechanical match stubs across `math-core`, `math-steps`, `math-ffi`, `math-oracle`; update `ast_roundtrip`/`inputs_144` dispositions. | 35 | **Yes** | All 4 crates compile cleanly; round-trip tests pass (`log(arg,base)`, `root(n,x)`, `exp(x)->e^x`, `system`); `make ci` passes with 0 warnings. |
| **`M2-02`** | 3h | Trusted `poly/unipoly.rs` (`add/sub/mul/div_rem/gcd`, `Expr<->UniPoly`, `MAX_POLY_DEGREE=8`), `poly/multivar.rs` (sparse `Q[vars]` + `MAX_EXPR_NODES`), `QuadSurd::cmp_real` (with precision-enclosure oracle test!), `cmp_endpoint` & `coalesce_intervals`. | 45 | No | Property tests for Euclidean div, GCD, `cmp_real` vs precision enclosure, punctured vs closed coalescing; `make ci` passes. |
| **`M2-03`** | 3h | `poly/factor.rs` (Yun square-free, primitive `IntPoly` RRT capped by `MAX_RRT_CANDIDATES = 1_024`, quadratic/biquadratic/diff-squares/cubes) + `poly/rational.rs` (`together`, `cancel` with domain guards). | 40 | **Yes** | Every factorization expands identically back to input; `cancel` emits exact denominator guards; `make ci` passes. |
| **`M2-04`** | 2.5h | `canon/powers_logs.rs` + `canon/{eval,normalize}.rs`: `Root(2,x)->Sqrt(x)`, `Log(x,e)->Ln(x)`, `Log(x,10)->Log10(x)`, exact `n`-th roots, exact log/exp identities, `abs(c)` & `abs(x^2)=x^2`, `0*ln(x)` NOT collapsed. | 35 | No | Exactness & idempotence tests pass; `make ci` passes. |
| **`M2-05a`** | 3.5h | Independent Verifier Pt1: `verify/domain_check.rs` (private `is_total_expr`, fractional powers, `Root`/`Ln`/`Log10`/`Log`, `Negative`/`Zero`), `verify/eval.rs` (rational cross-mul, exact root/log/exp inverses), `verify/sturm.rs`, `verify/ineq_verify.rs`, `verify/domain_filter.rs`, `verify/{obligations,solution}.rs` dispatch + `ImplicationStep` closure + `target_vars` validity check; add `verify/` import guard in `tools/ci/check_modularity.sh`. | 55 | **Yes** | Adversarial suite rejects missing log/even-root/fractional-power guards, wrong inequality flip, missing pole, unfiltered `ImplicationStep`, extraneous root, discarded valid root; `make ci` passes. |
| **`M2-05b`** | 3.5h | Independent Verifier Pt2: `verify/param_verify.rs` (recursive 4-schema partition recognizer, symbolic `Q(params)[sqrt(D)]` substitution modulo `Constraint::Zero`, per-branch verification into `Report::branch_reports`) + `verify/system_verify.rs` (`SystemEquivStep`, `SystemSubstitution`, independent exact rational RREF rank, system & transcendental `NoSolutionProof`). | 50 | **Yes** | Adversarial suite rejects incomplete/overlapping partitions, nested `Conditional`, bad branch step, wrong symbolic root, wrong system assignment/`free_vars`, bogus `NoSolution`; `make ci` passes. |
| **`M2-06`** | 2h | Rule DSL extensions (`rules/{mod,schema,registry,pattern,predicates}.rs`): M2 topics/methods/phases/obligations, 5 new predicates (`is_positive`, `is_negative`, `is_rational_expr`, `is_even_int`, `is_odd_int`), M2 pattern funcs (`ln/log/log10/root`), all M2 `KNOWN_KERNELS`. | 25 | No | Validation & predicate tests pass; unknown kernels rejected; `make ci` passes. |
| **`M2-07`** | 2.5h | 12 Expression YAML rules (`rules/polynomials/` 4 + `rules/rational_expr/` 2 + `rules/powers_logs/` 6) + planner/classifier wiring for `PolynomialExpr`, `RationalExpr`, `PowersLogsExpr`. | 45 | No | All 12 rule matrices pass; `solve()` + `verify()` pass; `make ci` passes. |
| **`M2-08`** | 3h | `engine/alg_eq.rs` + 3 YAML rules (`poly_higher_factor_roots`, `rational_eq_clear_denom`, `radical_eq_isolate_square`): higher-degree factored & binomial `x^n=c`, rational equations (pole filter), radical equations (extraneous root filter). | 45 | **Yes** | `x^3-6x^2+11x-6=0`, `x^4-5x^2+4=0`, `x^3=2`, `(x^2-1)/(x-1)=0`, `sqrt(x+1)=x-1`, `sqrt(x)=-1`, 100% `Proved`. |
| **`M2-09`** | 2.5h | `engine/transcendental_eq.rs` + 3 YAML rules (`exp_eq_same_base`, `log_eq_exponentiate`, `abs_eq_split_cases`): exp (`2^x=8`, `2^x=5`, `2^x=-1`, `4^x-3*2^x+2=0`), log (`log(x,2)=3`, `ln(x)=ln(3)`), abs (`abs(x)=3`, `abs(x-1)=2x-5`). | 45 | **Yes** | All exp/log/abs positive, negative, and extraneous-root cases 100% `Proved`. |
| **`M2-10`** | 3h | `engine/parametric.rs` + `param_eq_case_split.yaml`: 6-branch `ax^2+bx+c=0`, simplified `x^2+ax+1=0`, `2x+3y=6` wrt `y`, 3-branch `ay+bx=c` wrt `y`, plus 200-point randomized parameter-instantiation fuzz test. | 40 | **Yes** | Hand-verified parametric cases + 200-point instantiation fuzz test 100% `Proved`. |
| **`M2-11`** | 3h | `engine/inequality.rs` + 4 YAML rules (`ineq_linear_isolate`, `ineq_linear_flip_negative`, `ineq_poly_sign_chart`, `ineq_rational_sign_chart`): linear (`<,<=,>,>=,!=`), quadratic/poly, rational sign charts. | 50 | **Yes** | Linear, surd quadratic, double-root, always-true/false, rational open-pole inequalities 100% `Proved`. |
| **`M2-12`** | 3h | `engine/ineq_extra.rs` + 2 YAML rules (`ineq_abs_split`, `ineq_param_case_split`): abs, radical (`sqrt(x+1)<x-1`), exp/log, and parametric inequalities (3-branch `x^2>a`..`<=a`, 4-branch `ax>b` & `ax+b>=0`). | 45 | **Yes** | All abs, transcendental, and parametric inequality cases + instantiation fuzz 100% `Proved`. |
| **`M2-13a`** | 3h | `engine/systems.rs` + 5 YAML rules (`system_gaussian_rref`, `system_substitution`, `system_elimination`, `system_cramer`, `system_matrix_inverse`): numeric 2×2 & 3×3 systems (all 5 methods), degenerate RREF (`free_vars`, `NoSolution`), 3×2 overdetermined. | 50 | **Yes** | Unique 2×2/3×3 emit primary + 4 verified alternatives; degenerate & inconsistent systems 100% `Proved`. |
| **`M2-13b`** | 2.5h | `engine/systems_param.rs` + `system_parametric_split.yaml`: single-parameter 2×2 & 3×3 linear systems (rational roots of `det(A)(p)` over `Q[p]`; irreducible det -> `det_irreducible_over_q`). | 35 | **Yes** | `{ax+y=1, x+ay=1}` (3 branches) and parametric 3×3 systems + instantiation fuzz 100% `Proved`. |
| **`M2-14`** | 2.5h | CLI `--vars x,y`, JSON/text rendering for `IntervalSet`/`SystemSolution`/`Conditional`, RU+EN `explanations.json` for all 31 new rules + 22 methods + new kernels (strict `ARGn` audit), `math-ffi` M2 DTO rendering. | 45 | No | Zero missing RU/EN keys, 100% `ARGn` match, updated CLI snapshots & FFI tests; `make ci` passes. |
| **`M2-15`** | 3.5h | Offline SymPy 1.14.0 M2 oracle (`m2_corpus.json` `>= 300` cases, `>= 20`/topic, updated Python bridge using `symmetric_difference`/`Poly.roots()`/`linsolve`), M2 criterion benches (`3x3 <= 30ms`, parametric 3×3, deg-6 factor, sign chart), fix `Makefile` bench RSS to time compiled binary directly, update `docs/RULES.md`, `docs/known-gaps.md` (M1+M2), `CHANGELOG.md`. | 30 | No | M1 101/101 + M2 `>= 98%` SymPy agreement (0 unexplained), 100% parametric suite, `>= 1,100` tests via `awk` sum, benches <= budget, RSS <= 30 MiB, `make ci && make oracle && make bench && make deny` green -> tag `v0.2.0`. |

---

## 6. Verification Risk Register (M2)

| Risk | Affected Feature | Mitigation |
|---|---|---|
| **Extraneous roots from non-equivalent squaring or clearing denominators** | Radical & rational equations | `ImplicationStep` is rejected by `verify` unless closed by `DomainFilter` or `NoSolutionProof`; `DomainFilter` substitutes into the original untouched problem and proves every discarded candidate fails. |
| **Inequality sign-flip error on negative or symbolic factor** | Linear, rational, parametric inequalities | `InequalityPreserved` proves sign of `scale` from exact arithmetic or `Constraint::{Positive, Negative}`; unknown-sign symbolic factors cannot scale without `ParametricCaseSplit`. |
| **Missing pole or even-multiplicity root on sign chart** | Polynomial & rational inequalities (`(x-1)^2 > 0`, `(x-1)/(x+1) >= 0`) | `IntervalSignProof` independently verifies critical-point completeness via `verify/sturm.rs` (never calling `poly::factor`) and tests exact interior sample points in every elementary cell plus every boundary point. |
| **Incomplete or overlapping parametric branches** | `ax^2+bx+c=0`, `x^2 > a`, `a*x > b`, parametric systems | `ParametricCaseSplit` runs the deterministic 4-schema recursive tree recognizer over fully canonical `Guard`s, verifies every flat leaf's `steps` and `answer` modulo `Constraint::Zero`, and is additionally cross-checked by 200-point randomized parameter-instantiation tests. |
| **Structural vs real order mismatch in intervals** | Quadratic inequalities with `Int`/`Rat`/`QuadSurd` or parametric endpoints | Intervals use value-aware `cmp_endpoint` (`QuadSurd::cmp_real` + guard-aware parametric ordering), never structural `Expr::Ord`. |
| **Trusted exact polynomial primitive bug (`poly::{unipoly, multivar}`)** | Shared exact arithmetic between solver & verifier | Kept minimal (~250 LOC each, zero heuristics), audited by dedicated algebraic property tests (`a = q*b + r`, GCD divisibility, `M2-02`); `verify/` is mechanically barred by `check_modularity.sh` from importing `poly::factor`, `rules`, `engine`, `canon::normalize`, or `canon::eval`. |
| **Combinatorial blowup in factoring, determinant expansion, or substitution** | High-degree polynomials, parametric 3×3 systems | Explicit caps (`MAX_POLY_DEGREE = 8`, `MAX_RRT_CANDIDATES = 1_024`, `MAX_EXPR_NODES = 4_096`, `MAX_CONDITIONAL_BRANCHES = 16`, rational-root-only single-parameter systems) return structured `Unsupported::OutOfScope` without panic or OOM. |
