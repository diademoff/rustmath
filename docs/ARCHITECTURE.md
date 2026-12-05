# Architecture (v0.4 — Normative Contract, M1 + M2 + M3)

## System Overview

RustMath (`rustmath`) is an offline, deterministic symbolic math solver shipped as an Android application (Flutter UI + Rust native library). All mathematical parsing, rewriting, and verification execute exclusively inside Rust — zero Python runtime, zero network access, zero telemetry.

```text
┌─────────────────── Flutter App (app/) ───────────────────┐
│ Structural Editor & Keyboard -> Protocol / CoreNode JSON │
│ Step Screen / "Why?" / Graphs <- SolveResponse DTO       │
└───────────────────────────┬──────────────────────────────┘
                            │ flutter_rust_bridge (FFI, deferred to v0.1.0)
┌───────────────────────────▼──────────────────────────────┐
│ crates/math-ffi (cdylib + rlib, thin DTO glue, 0 math)   │
└───────────────────────────┬──────────────────────────────┘
                            │ Rust API
┌───────────────────────────▼──────────────────────────────┐
│ crates/math-steps (didactics, explanations.json RU+EN)   │
└───────────────────────────┬──────────────────────────────┘
                            │ Solution / Step / Report
┌───────────────────────────▼──────────────────────────────┐
│ crates/math-core (CoreNode, Expr IR, parser, canon,      │
│   exact poly, YAML rule engine, independent verify, CLI) │
└──────────────────────────────────────────────────────────┘

   [Dev / Local CI Only — NEVER compiled into release builds]
┌──────────────────────────────────────────────────────────┐
│ crates/math-oracle (offline SymPy 1.14.0 diff harness)   │
└──────────────────────────────────────────────────────────┘
```

## Crate Boundaries (Enforced by `tools/ci/check_modularity.sh`)

| Crate | Responsibility | Strictly Forbidden |
|---|---|---|
| `math-core` | 143-node `CoreNode` wire AST, keyboard protocol parser, exact `num::{Int, Rat}`, canonical `Expr`, exact univariate `poly`, embedded YAML rule registry & planner, independent `verify`, headless CLI (`--steps --json`) | UI screens, locale strings, `explanations.json`, HTTP/network, Flutter/FFI types, `unsafe`, `unwrap`/`expect`/`panic` outside tests |
| `math-steps` | Projects `Solution` + `RuleId` + `Step::args` into didactic `StepCard`s, loads & validates `data/explanations.json` (`default` EN + `ru`, `ARGn` arity) | Flutter types, solving/rewriting math logic, `unsafe`, `unwrap`/`expect`/`panic` outside tests |
| `math-ffi` | Thin `cdylib` + `rlib` DTO facade (`SolveRequest`, `SolveResponse`, `StepCardDto`, `VerifySummaryDto`, `Locale`) | Math logic, rule definitions, template parsing. Handwritten code is `#![forbid(unsafe_code)]`; if `flutter_rust_bridge` later generates `frb_generated.rs`, only that isolated generated file may allow `unsafe` if FRB requires it |
| `math-oracle` | Dev-only differential oracle against offline SymPy 1.14.0 (`uv` venv) and fuzzing runner; excluded from `cargo test --workspace` | Being listed as a dependency of any runtime crate or Android build |

---

## Normative Public Contract (`math-core`)

`docs/ARCHITECTURE.md` is the **single source of truth** for `math-core`'s public types across M1 and M2. All extensible public structs and enums carry `#[non_exhaustive]`; structs with `#[non_exhaustive]` provide `Default` and/or explicit constructors and getters so external crates (`math-steps`, `math-ffi`, CLI, tests) never depend on struct literals.

### Entry Points

```rust
pub fn parse_protocol(input: &str) -> Result<CoreNode, ParseError>;
pub fn to_expr(node: &CoreNode) -> Result<Expr, ParseError>;
pub fn to_core_node(expr: &Expr) -> CoreNode;
pub fn solve(input: &Expr, opts: &Opts) -> Result<Solution, Unsupported>;
pub fn verify(solution: &Solution) -> Report;
pub fn verify_step(ctx: &VerificationContext<'_>, step: &Step, step_index: usize) -> StepReport;
```

### Identifiers, Topics, Methods & Phases (M1 + M2 + M3)

```rust
/// Deterministic, name-derived variable identifier (UTF-8 sorted, zero global interner state).
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct SymbolId(String);

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct RuleId(String);

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[non_exhaustive]
pub enum TopicId {
    // M1
    Arithmetic,
    LinearEquations,
    QuadraticEquations,
    // M2
    Polynomials,
    RationalExpressions,
    PowersAndLogs,
    RationalEquations,
    RadicalEquations,
    ExponentialEquations,
    LogarithmicEquations,
    AbsoluteEquations,
    ParametricEquations,
    Inequalities,
    LinearSystems,
    // M3
    Trigonometry,
    Limits,
    Derivatives,
    Integrals,
    AreaUnderCurve,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[non_exhaustive]
pub enum MethodId {
    // M1
    ArithmeticStandard,
    LinearStandard,
    QuadraticFormula,
    QuadraticFactoring,
    // M2
    PolyStandard,
    PolyFactoring,
    RationalStandard,
    PowersLogsStandard,
    HigherPolyRationalRoots,
    RationalEqStandard,
    RadicalEqIsolateSquare,
    ExponentialEqStandard,
    LogarithmicEqStandard,
    AbsoluteEqSplit,
    ParametricStandard,
    InequalityLinear,
    InequalitySignChart,
    InequalityAbsSplit,
    InequalityTranscendental,
    InequalityParametric,
    SystemGaussian,
    SystemSubstitution,
    SystemElimination,
    SystemCramer,
    SystemMatrixInverse,
    SystemParametric,
    // M3
    TrigStandard,
    DerivStandard,
    DerivHigherOrder,
    LimitDirect,
    LimitAlgebraic,
    LimitLHopital,
    LimitTaylor,
    IntegralTable,
    IntegralSubstitution,
    IntegralByParts,
    IntegralPartialFractions,
    IntegralDefinite,
    IntegralImproper,
    AreaSplitZeros,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[non_exhaustive]
pub enum PhaseId {
    // M1
    NormalizeExpr,
    EvalExactArith,
    ReduceFractions,
    FinalCanonical,
    NormalizeSides,
    MoveVarsLeft,
    MoveConstsRight,
    CombineLikeTerms,
    DivideLeadingCoeff,
    NormalizeStandardForm,
    IdentifyCoeffs,
    ComputeDiscriminant,
    ApplyQuadraticFormula,
    SimplifyRadicals,
    FactorQuadratic,
    ZeroProductSplit,
    SolveLinearFactors,
    VerifyAnswer,
    // M2
    CollectDomain,
    CombineFractions,
    FactorPolynomial,
    ClearDenominators,
    IsolateRadical,
    RaiseBothSides,
    IsolateAbs,
    SplitCases,
    AlignExpBase,
    SubstituteExponential,
    ApplyLogRules,
    ApplyInjective,
    BuildSignChart,
    FilterDomainRoots,
    AnalyzeParameters,
    EliminateVariable,
    ComputeDeterminants,
    InvertMatrix,
    BackSubstitute,
    // M3
    TrigEvaluate,
    DifferentiateStep,
    LimitSubstitute,
    LimitSimplify,
    LimitApplyLHopital,
    LimitExpandSeries,
    IntegrateStep,
    IntegrateBackSub,
    IntegrateEvalBounds,
    SplitAtZeros,
}
```

### Canonical IR (`Expr`)

```rust
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[non_exhaustive]
pub enum MathConst {
    Pi,
    E,
    I,
    // M3
    Infinity, // +infinity; -infinity is Mul([-1, Const(Infinity)])
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[non_exhaustive]
pub enum FuncKind {
    // M1
    Sqrt,
    Abs,
    // M2 (CoreNodeType::Exp converts directly to Pow(Const(E), arg) in to_expr)
    Root,   // args: [degree, radicand]; Root(2, x) canonicalizes to Sqrt(x)
    Ln,     // args: [arg]; Log(x, E) canonicalizes to Ln(x)
    Log10,  // args: [arg]; Log(x, 10) canonicalizes to Log10(x)
    Log,    // args: [arg, base] (matches wire protocol log({arg},{base}))
    // M3 (CoreNodeType::Degree converts to arg * pi / 180 in to_expr)
    Sin, Cos, Tan, Cot, Sec, Csc,
    Asin, Acos, Atan, Acot, Asec, Acsc,
    Sinh, Cosh, Tanh, Coth, Sech, Csch,
    Asinh, Acosh, Atanh, Acoth, Asech, Acsch,
    Sign,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[non_exhaustive]
pub enum LimitDir {
    Both,
    Left,
    Right,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[non_exhaustive]
pub enum RelOp {
    Eq,
    Neq,
    Lt,
    Le,
    Gt,
    Ge,
}

/// Canonical algebraic & calculus IR for M1+M2+M3.
/// Pinned Ord variant rank:
///   Int(0) < Rat(1) < Const(2) < Symbol(3) < Pow(4) < Mul(5) < Add(6)
///   < Func(7) < Rel(8) < System(9) < Deriv(10) < Limit(11) < Integral(12)
///   < EvalBar(13) < Opaque(14)
/// M4 constructs (matrices, sets, intervals, series, ODE wrappers) stay `Opaque(CoreNode)`.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum Expr {
    Int(num::Int),
    Rat(num::Rat),
    Const(MathConst),
    Symbol(SymbolId),
    Pow(Box<Expr>, Box<Expr>),
    Mul(Vec<Expr>),
    Add(Vec<Expr>),
    Func(FuncKind, Vec<Expr>),
    Rel(RelOp, Box<Expr>, Box<Expr>),
    System(Vec<Expr>), // M2: ordered list of equation Expr::Rel(RelOp::Eq, _, _)
    // M3
    Deriv { body: Box<Expr>, var: Option<SymbolId>, order: u8 },
    Limit { body: Box<Expr>, var: Option<SymbolId>, point: Box<Expr>, dir: LimitDir },
    Integral { body: Box<Expr>, var: Option<SymbolId>, bounds: Option<(Box<Expr>, Box<Expr>)> },
    EvalBar { body: Box<Expr>, var: Option<SymbolId>, lower: Box<Expr>, upper: Box<Expr> },
    Opaque(CoreNode),
}
// Typed constructors prevent arg-order mistakes:
// Expr::root(degree, radicand), Expr::ln(arg), Expr::log10(arg), Expr::log(arg, base),
// Expr::system(equations), Expr::deriv(body, var, order), Expr::limit(body, var, point, dir),
// Expr::integral(body, var, bounds), Expr::eval_bar(body, var, lower, upper),
// Expr::infinity(), Expr::neg_infinity(), plus predicates is_pos_infinity() / is_neg_infinity().
```

### Options, Domain, Intervals & Parametric Conditions

```rust
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub struct Opts {
    target_var: Option<SymbolId>,
    system_vars: Option<Vec<SymbolId>>, // M2: explicit unknowns for parametric systems
    method: Option<MethodId>,
    max_steps: usize,        // default: 128 (per method)
    allow_complex: bool,     // default: false (M1-M3 real-only; true -> Unsupported::OutOfScope("complex_roots: M4"))
    area_mode: bool,         // M3: default false; true computes geometric area integral |f(x)| dx
    deriv_order: Option<u8>, // M3: default None; computes n-th derivative (1..=6) of a plain expression
}
// Constructors/setters: Opts::new(), Default::default(), with_target_var(...),
// with_system_vars(...), with_method(...), with_max_steps(...), with_allow_complex(...),
// with_area_mode(...), with_deriv_order(...), plus read getters.

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[non_exhaustive]
pub enum BaseSet {
    Real,
    Complex,
    Integer,
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
#[non_exhaustive]
pub enum Constraint {
    NonZero(Expr),
    NonNegative(Expr),
    Positive(Expr),
    Negative(Expr), // M2: proving negative inequality scale & parametric branches
    Zero(Expr),     // M2: polynomial equality guards (e.g. D = b^2 - 4ac = 0, b*x - c = 0)
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
#[non_exhaustive]
pub struct Domain {
    pub constraints: BTreeSet<Constraint>,
    pub base_set: BaseSet,
}

/// Real interval endpoint (M2). Semantic ordering uses `cmp_endpoint`, NOT structural Expr::Ord.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum Endpoint {
    NegInf,
    Finite(Expr),
    PosInf,
}

/// Interval bound (M2). Invariant enforced by constructors: NegInf/PosInf always have inclusive=false.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub struct Bound {
    endpoint: Endpoint,
    inclusive: bool,
}
// Constructors: Bound::neg_inf(), Bound::pos_inf(), Bound::open(Expr), Bound::closed(Expr)
// Getters: endpoint(&self) -> &Endpoint, is_inclusive(&self) -> bool

/// Canonical non-empty real interval (M2).
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub struct Interval {
    lower: Bound,
    upper: Bound,
}
// Constructors: Interval::new(lower, upper) -> Result<Self, Unsupported> (enforces structural infinity invariants),
//               Interval::all_reals(), Interval::point(Expr)
// Getters: lower(&self) -> &Bound, upper(&self) -> &Bound
// Semantic ordering & coalescing live in `canon::interval` (`cmp_endpoint`, `coalesce_intervals`) to avoid ast<->canon cycles.

/// Canonical relational guard `lhs <op> 0` (M2). Structural Ord is deterministic for BTreeSet.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
#[non_exhaustive]
pub struct Guard {
    op: RelOp,
    lhs: Expr, // canonicalized so RHS is always 0
}
// Constructors: Guard::from_rel(op: RelOp, lhs: Expr, rhs: Expr) -> Result<Self, Unsupported>,
//               Guard::zero(expr), Guard::non_zero(expr), Guard::positive(expr), Guard::negative(expr)
// Getters: op(&self) -> RelOp, lhs(&self) -> &Expr

/// Conjunction of canonical parameter guards (M2).
#[derive(Clone, Debug, Default, PartialEq, Eq, PartialOrd, Ord)]
#[non_exhaustive]
pub struct Condition {
    guards: BTreeSet<Guard>,
}
// Constructors: Condition::empty(), Condition::from_guards(impl IntoIterator<Item = Guard>)
// Getters: guards(&self) -> &BTreeSet<Guard>, is_empty(&self) -> bool
```

### Solutions, Steps, Obligations & Verification Reports

```rust
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
#[non_exhaustive]
pub enum Confidence {
    Proved,  // Symbolically verified on active Domain
    Numeric, // Reserved for M3+ deterministic interval checks; NEVER emitted as Proved
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum Completeness {
    Complete,  // Proven no roots/solutions lost or fabricated
    SoundOnly, // Every emitted root is verified; completeness not proved
}

#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub struct Root {
    pub expr: Expr,
    pub multiplicity: u8,
}

#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub struct ConditionalBranch {
    pub condition: Condition,
    pub steps: Vec<Step>,          // Branch-local steps verified under branch domain + condition
    pub answer: Box<Answer>,
    pub domain: Domain,
    pub confidence: Confidence,
}
// Constructor: ConditionalBranch::new(condition, steps, answer, domain, confidence)

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[non_exhaustive]
pub enum DivergenceKind {
    PosInfinity,
    NegInfinity,
    DoesNotExist,
}

#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum Answer {
    // M1
    Expr(Expr),
    RootSet { roots: Vec<Root>, completeness: Completeness },
    NoSolution { base_set: BaseSet },
    Identity(Domain),
    // M2
    IntervalSet { var: SymbolId, intervals: Vec<Interval> },
    SystemSolution {
        assignments: BTreeMap<SymbolId, Expr>,
        free_vars: Vec<SymbolId>,
        completeness: Completeness,
    },
    Conditional { branches: Vec<ConditionalBranch> },
    // M3
    Antiderivative {
        expr: Expr,         // Principal antiderivative F(x) without + C
        var: SymbolId,      // Integration variable
        constant: SymbolId, // Integration constant symbol (default "C", or "C1" on collision)
    },
    Diverges { kind: DivergenceKind },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
#[non_exhaustive]
pub enum InjectiveKind {
    ExpSameBase,
    ExpTakeLog,
    LogSameBase,
    LogLift,
    OddRoot,
}

#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum Obligation {
    // M1
    ExprIdentity,
    EqAddSub,
    EqScale { factor: Expr },
    Substitution,
    RootIsolation { degree: u8 },
    NoSolutionProof,
    IdentityProof,
    // M2
    InequalityPreserved { scale: Option<Expr>, flipped: bool },
    ImplicationStep,                          // Forward implication; Solution MUST close with DomainFilter or NoSolutionProof
    ApplyInjective { kind: InjectiveKind },
    DomainFilter { discarded: Vec<Expr> },    // Certifies kept roots + rejected extraneous/pole candidates against original problem
    IntervalSignProof,                        // Certifies Answer::IntervalSet via critical points + exact interior sample points
    ParametricCaseSplit,                      // Certifies Answer::Conditional partition completeness + every branch
    SystemEquivStep,                          // Certifies row/substitution equivalence on Expr::System
    SystemSubstitution,                       // Certifies Answer::SystemSolution residual == 0 + canonical RREF rank
    // M3
    DerivativeCheck,                          // Independent verify::diff proves d/dx(before) == after (Proved)
    AntiderivativeCheck,                      // Independent verify::diff proves F'(x) == f(x) (Proved) or interval check (Numeric)
    LimitCheck,                               // Symbolic limit proof (Proved) or directional sequence check (Numeric)
    DefiniteIntegralCheck,                    // FTC + continuity scan + exact bounds (Proved) or Gauss-Legendre check (Numeric)
    AreaCheck,                                // Partition at all real zeros on (a,b) + sum of |sub-integrals|
}

#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub struct Step {
    pub rule: RuleId,
    pub before: Expr,
    pub after: Expr,
    pub obligation: Obligation,
    pub confidence: Confidence,
    pub args: Vec<Expr>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub struct AlternativeSolution {
    pub method: MethodId,
    pub target_vars: Vec<SymbolId>, // M2: explicit unknowns (empty for expressions, 1 for eq/ineq, k for systems)
    pub steps: Vec<Step>,
    pub answer: Answer,
    pub domain: Domain,
    pub confidence: Confidence,
}

#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub struct Solution {
    pub problem: Expr,
    pub method: MethodId,
    pub target_vars: Vec<SymbolId>, // M2: explicit unknowns so verify(&Solution) is self-contained
    pub steps: Vec<Step>,
    pub answer: Answer,
    pub alternatives: Vec<AlternativeSolution>,
    pub domain: Domain,
    pub confidence: Confidence,
}

/// Verification context passed to `verify_step` (constructed from Solution/Branch inside `verify`).
#[derive(Debug)]
pub struct VerificationContext<'a> {
    pub original_problem: &'a Expr,
    pub target_var: Option<&'a SymbolId>,   // Primary target (for single-var problems; first of target_vars)
    pub target_vars: &'a [SymbolId],        // Full ordered unknown list (M2 systems & parametric)
    pub active_domain: &'a Domain,
    pub answer: Option<&'a Answer>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum VerifyFailure {
    // M1
    NonZeroResidual,
    MissingDomainGuard(Constraint),
    FactorNotProvablyNonZero(Expr),
    InvalidRoot(Expr),
    VietaMismatch,
    StepChainBroken { index: usize },
    OpaqueNotVerifiable,
    NoSolutionUnproved,
    IdentityUnproved,
    // M2
    InequalityDirectionInvalid,
    IntervalSignMismatch,
    UnfilteredImplication,
    ExtraneousRootKept(Expr),
    ValidRootDiscarded(Expr),
    ParametricPartitionIncomplete,
    ParametricBranchInvalid { branch_index: usize },
    SystemResidualNonZero { equation_index: usize },
    SystemRankMismatch,
    BudgetExceeded(&'static str),
    // M3
    DerivativeMismatch,
    AntiderivativeMismatch,
    LimitMismatch,
    DefiniteIntegralDiscontinuity,
    DefiniteIntegralMismatch,
    AreaPartitionIncomplete,
    NumericCheckFailed,
    FalseProvedDowngrade,
}

#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub struct StepReport {
    pub step_index: usize,
    pub rule: RuleId,
    pub confidence: Option<Confidence>,
    pub failure: Option<VerifyFailure>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub struct BranchReport {
    pub branch_index: usize,
    pub step_reports: Vec<StepReport>,
    pub cross_step_failures: Vec<VerifyFailure>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub struct Report {
    pub step_reports: Vec<StepReport>,
    pub branch_reports: Vec<BranchReport>, // M2: populated when Answer::Conditional is verified
    pub cross_step_failures: Vec<VerifyFailure>,
}
// Report::passed(&self) checks step_reports, branch_reports, and cross_step_failures are all error-free.
// Report::overall_confidence(&self) -> Option<Confidence>: returns Some(Proved) iff passed() and all steps
// (top-level + branches) have Some(Proved); Some(Numeric) iff passed() and at least one step has Some(Numeric)
// with zero failures (explicit fold, never min()/max()); None otherwise.
```

---

## Engineering Invariants

1. **Determinism**: Byte-for-byte identical output for identical input across platforms, thread counts, and locales. Strictly `BTreeMap`/`BTreeSet`, pinned structural `Ord` on `Expr`/`Guard`/`Condition`, value-aware `cmp_endpoint` for intervals, name-derived `SymbolId`.
2. **Verified steps only**: Every step passes `verify_step(&VerificationContext, &Step, index)` before entering `Solution::steps` (or `ConditionalBranch::steps`), and every completed `Solution` passes `verify(&Solution)`. `verify` independently derives required domain side conditions and never calls `rules`, `engine`, or `poly::factor`.
3. **Modularity**: Soft cap 350 LOC, hard cap 500 LOC per `.rs` file (`tools/ci/check_modularity.sh`); function length <= 60 LOC (`clippy.toml`: `too-many-lines-threshold = 60`).
4. **Performance budgets**:
   - **Desktop baseline (`make bench`, enforced in M1 & M2)**: live typing parse + simplify p99 <= 20 ms; full quadratic <= 5 ms; full 3×3 linear system (primary + alternatives) <= 30 ms; CLI cold start <= 50 ms; release binary peak RSS <= 30 MiB.
   - **On-device Android (`v0.1.0`..`v1.0.0`)**: full budgets re-verified on physical Android device.
