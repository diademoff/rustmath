# Architecture (v0.5 — Normative Contract, M1 + M2 + M3 + M4 + M5)

## System Overview

RustMath (`rustmath`) is an offline, deterministic symbolic math solver shipped as a Compose Multiplatform application for Android and Desktop over a Rust native library. All mathematical parsing, rewriting, and verification execute exclusively inside Rust — zero Python runtime, zero network access, zero telemetry.

```text
┌──────────── Compose Multiplatform App (app/) ────────────┐
│ Structural Editor & Keyboard -> Protocol / CoreNode JSON │
│ Step Screen / "Why?" / Graphs <- SolveResponse DTO       │
└───────────────────────────┬──────────────────────────────┘
                            │ JNI bridge (app/rust-bridge)
┌───────────────────────────▼──────────────────────────────┐
│ crates/math-ffi (cdylib + rlib, thin DTO glue, 0 math)   │
└───────────────────────────┬──────────────────────────────┘
                            │ Rust API
┌───────────────────────────▼──────────────────────────────┐
│ crates/math-steps (didactics, explanations.json +        │
│   theory_cards.json, RU+EN step and "Why?" text)          │
└───────────────────────────┬──────────────────────────────┘
                            │ Solution / Step / Report
┌───────────────────────────▼──────────────────────────────┐
│ crates/math-core (CoreNode, Expr IR, parser, canon,      │
│   exact poly, YAML rule engine, independent verify, CLI, │
│   precedence-aware Display)                              │
└──────────────────────────────────────────────────────────┘

   [Dev / Local CI Only — NEVER compiled into release builds]
┌──────────────────────────────────────────────────────────┐
│ crates/math-oracle (5,136-case SymPy 1.14.0 harness)     │
│ fuzz/ (parser and keyboard-protocol campaign harness)    │
└──────────────────────────────────────────────────────────┘
```

## Crate Boundaries (Enforced by `tools/ci/check_modularity.sh`)

| Crate | Responsibility | Strictly Forbidden |
|---|---|---|
| `math-core` | 143-node `CoreNode` wire AST, keyboard protocol parser, exact `num::{Int, Rat}`, canonical `Expr`, exact univariate `poly`, embedded YAML rule registry & planner, independent `verify`, headless CLI (`--steps --json`) | UI screens, locale strings, `explanations.json`, HTTP/network, UI/FFI types, `unsafe`, `unwrap`/`expect`/`panic` outside tests |
| `math-steps` | Projects `Solution` + `RuleId` + `Step::args` into didactic `StepCard`s, loads & validates `data/explanations.json` (`default` EN + `ru`, `ARGn` arity) and `data/theory_cards.json` (96 verified "Why?" cards) | UI types, solving/rewriting math logic, `unsafe`, `unwrap`/`expect`/`panic` outside tests |
| `math-ffi` | Thin `cdylib` + `rlib` DTO facade (`SolveRequest`, `SolveResponse`, `StepCardDto`, `TheoryCardDto`, `VerifySummaryDto`, `Locale`) | Math logic, rule definitions, template parsing. Handwritten code is `#![forbid(unsafe_code)]` |
| `math-oracle` | Dev-only differential oracle against offline SymPy 1.14.0 (`uv` venv) with a 5,136-case corpus; excluded from `cargo test --workspace` | Being listed as a dependency of any runtime crate or Android build |
| `fuzz/` | Dev-only `cargo-fuzz` harness for protocol parsing, conversion, keyboard lexing, and display round-trips; excluded from the workspace | Runtime dependencies, release builds, or library math logic |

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

### Identifiers, Topics, Methods & Phases (M1 + M2 + M3 + M4)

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
    // M4
    ComplexNumbers,
    Combinatorics,
    MatricesVectors,
    Series,
    ConicSections,
    FunctionProperties,
    DiffEquations,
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
    // M4 (total 58 entries in ast/method_names.rs)
    ComplexArith,
    ComplexPolar,
    ComplexPolyRoots,
    CombinatoricsEval,
    BinomialExpansion,
    MatrixArith,
    MatrixDet,
    MatrixInverse,
    MatrixRank,
    MatrixEigen,
    VectorOps,
    SumFinite,
    SeriesConvergence,
    SeriesRadius,
    ConicClassify,
    FunctionAnalyze,
    OdeFirstOrder,
    OdeSecondOrder,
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
    // M4
    ComplexNormalize,
    ComplexToPolar,
    CombEvaluate,
    BinomialExpand,
    MatrixReduce,
    MatrixCharPoly,
    MatrixNullspace,
    VectorCompute,
    SumClosedForm,
    SeriesTestConvergence,
    SeriesFindRadius,
    ConicCompleteSquare,
    FuncStudyProperty,
    OdeSolveGeneral,
    OdeApplyIvp,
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
    // M4
    Factorial,
    Choose,
    Perm,
    Re,
    Im,
    Conj,
    Arg,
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

/// Canonical algebraic & calculus IR for M1+M2+M3+M4.
/// Pinned Ord variant rank:
///   Int(0) < Rat(1) < Const(2) < Symbol(3) < Pow(4) < Mul(5) < Add(6)
///   < Func(7) < Rel(8) < System(9) < Deriv(10) < Limit(11) < Integral(12)
///   < EvalBar(13) < Sum(14) < Matrix(15) < Det(16) < FuncCall(17) < Opaque(18)
/// All M4 helper structs and enums live in `crates/math-core/src/ast/m4_types.rs`
/// so that `crates/math-core/src/ast/types.rs` stays within the 350 LOC soft cap.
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
    // M4
    Sum { body: Box<Expr>, var: SymbolId, lower: Box<Expr>, upper: Box<Expr> },
    Matrix(Vec<Vec<Expr>>),
    Det(Box<Expr>),
    FuncCall { name: SymbolId, order: u8, args: Vec<Expr> },
    Opaque(CoreNode),
}
// Typed constructors prevent arg-order mistakes:
// Expr::root(degree, radicand), Expr::ln(arg), Expr::log10(arg), Expr::log(arg, base),
// Expr::system(equations), Expr::deriv(body, var, order), Expr::limit(body, var, point, dir),
// Expr::integral(body, var, bounds), Expr::eval_bar(body, var, lower, upper),
// Expr::infinity(), Expr::neg_infinity(), plus predicates is_pos_infinity() / is_neg_infinity().
// Expr::sum(body, var, lower, upper), Expr::matrix(rows), Expr::det(inner),
// Expr::func_call(name, order, args).
// M4 wire promotions: `CoreNodeType::SigmaDefinite` ([var, lower, upper, body]) -> `Expr::Sum`;
// `CoreNodeType::Matrix` + `MatrixRow` -> `Expr::Matrix` (validated rectangular
// 1..=5 x 1..=5; nested `Matrix` in any cell is rejected in `to_expr` and `canon`);
// `CoreNodeType::Determinant`, `Determinant2..5`, `Determinant3Sarrus` -> `Expr::Det`;
// `CoreNodeType::Function` / `EvaluateExpression` for unknown-function evaluation
// (`y(0)`, `y'(0)`) -> `Expr::FuncCall { name, order, args }` (`order: 0` for `y(a)`,
// `order: 1` for `y'(a)`); strictly closed: only emitted for ODE function
// evaluations and initial-value conditions.
// M4 canon rules: `Matrix` is non-commutative inside `Mul` (never flattened or
// reordered across matrix factors); `Det` of a 1x1 matrix reduces to the element;
// `CoreNodeType::Imaginary` with 0 children or 1 `CoreNodeType::Empty` child
// (`imag({})`) converts to `Expr::Const(MathConst::I)`; non-empty `imag({z})`
// converts to `Expr::Func(FuncKind::Im, [z])`.
// M4 `free_symbols()` additions: `Sum` binds `var` in `body` only
// (`free(body) \ {var} ∪ free(lower) ∪ free(upper)`); `Matrix` is the union over
// cells; `Det(inner)` is `free(inner)`; `FuncCall` is the union over `args`
// plus `name` when it occurs as a free function symbol.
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
    allow_complex: bool,     // default: false; true enables complex arithmetic in M4
    area_mode: bool,         // M3: default false; true computes geometric area integral |f(x)| dx
    deriv_order: Option<u8>, // M3: default None; computes n-th derivative (1..=6) of a plain expression
    analysis_mode: Option<AnalysisMode>, // M4: default None; selects a dedicated analysis pipeline
}
// Constructors/setters: Opts::new(), Default::default(), with_target_var(...),
// with_system_vars(...), with_method(...), with_max_steps(...), with_allow_complex(...),
// with_area_mode(...), with_deriv_order(...), with_analysis_mode(...), plus read getters.
// Behavioral note: `allow_complex: true` in M4 enables complex results; the M1-M3
// `complex_roots: M4` out-of-scope gate is removed (see CHANGELOG for the additive
// transition). `allow_complex` alone never selects polar output; polar form
// requires `analysis_mode == Some(AnalysisMode::ComplexPolar)` or `--polar`.

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[non_exhaustive]
pub enum AnalysisMode {
    ConicSection,
    FunctionProperties,
    ComplexPolar,
}
// Opts conflict matrix (all return `Unsupported::OutOfScope(...)`):
// | combination | result |
// |---|---|
// | `--area` + `--conic` | `OutOfScope("area_conic_conflict")` |
// | `--conic` + `--analyze` | `OutOfScope("conic_analyze_conflict")` |
// | ODE input + `--deriv-order` | `OutOfScope("ode_deriv_order_conflict")` |
// | `--area` + any M4 `--complex/--polar/--conic/--analyze`/ODE input | `OutOfScope("area_m4_conflict")` |
// | `--deriv-order` + any M4 analysis/ODE input | `OutOfScope("deriv_order_m4_conflict")` |
// | `--method` forcing a method from another topic than the classified problem | `OutOfScope("method_problem_mismatch")` |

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
    // M4 (all helper types live in `crates/math-core/src/ast/m4_types.rs`;
    // every `Vec` below is stored sorted by structural `Expr::Ord`)
    Complex(ComplexForm),
    Series(SeriesConvergence),
    Eigen(EigenResult),
    Conic(ConicProperties),
    FunctionAnalysis(FunctionAnalysis),
    Ode(OdeSolution),
}

// M4 normative helper types (all `Clone, Debug, PartialEq, Eq` with pinned sort order).
// `ConvergenceVerdict`: ConvergesAbsolutely < ConvergesConditionally < Diverges.
// `SeriesTestKind`: DirectFinite < Telescoping < Geometric < PSeries
//   < NthTermDivergence < RatioTest < RootTest < AlternatingLeibniz < LimitComparison.
// `ConicKind`: Circle < Ellipse < Parabola < Hyperbola
//   < DegeneratePoint < DegenerateLines < DegenerateEmpty.
// `Parity`: Even < Odd < Neither. `AsymptoteKind`: Vertical < Horizontal < Oblique.
// `ExtremumKind`: LocalMin < LocalMax. `OdeForm`: Explicit < Implicit < Particular.
// `Completeness` reuse: `Complete` ONLY for linear 1st-order and linear
// constant-coefficient 2nd-order ODEs; `SoundOnly` for nonlinear separable,
// Bernoulli, homogeneous, and exact forms.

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
    // M4 (typed certificate payloads; Proved-only except SeriesCheck on Numeric limits)
    ComplexIdentity { check_polar: bool },
    CombinatoricsCheck,                       // calls math_core::num::{Int::factorial, Int::choose, Int::perm}
    MatrixCheck { kind: MatrixCheckKind },
    SeriesCheck { kind: SeriesCheckKind },
    ConicCheck,
    FunctionAnalysisCheck,
    OdeCheck { form: OdeForm },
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
    // M4 (one leaf per typed M4 obligation)
    ComplexMismatch,
    CombinatoricsMismatch,
    MatrixMismatch,
    SeriesMismatch,
    ConicMismatch,
    FunctionAnalysisMismatch,
    OdeMismatch,
    OdeIvpMismatch,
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
// M4 obligations verify to `Proved`, except `SeriesCheck` which downgrades to `Numeric`
// if an underlying limit step is `Numeric` (never emitting `Proved` on a numeric limit).
```

### M4 Helper Types (`crates/math-core/src/ast/m4_types.rs`)

```rust
pub const MAX_MATRIX_DIM: usize = 5;      // matrices/vectors are at most 5x5 (didactic scope)
pub const MAX_FACTORIAL_N: u64 = 500;     // 500! stays exact and bounded
pub const MAX_BINOMIAL_EXP: u32 = 16;     // (a+b)^n expansion stays readable
pub const MAX_FINITE_SUM_DIRECT: i64 = 200; // direct finite-sum evaluation bound
pub const MAX_ODE_ORDER: u8 = 2;          // only 1st-order and linear const-coeff 2nd-order ODEs
pub const MAX_GRAPH_SAMPLES: usize = 200; // total graph samples across all segments

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[non_exhaustive]
pub enum ConvergenceVerdict { ConvergesAbsolutely, ConvergesConditionally, Diverges }

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[non_exhaustive]
pub enum SeriesTestKind {
    DirectFinite, Telescoping, Geometric, PSeries, NthTermDivergence,
    RatioTest, RootTest, AlternatingLeibniz, LimitComparison,
}

#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub struct SeriesConvergence {
    pub verdict: ConvergenceVerdict,
    pub test: SeriesTestKind,
    pub radius: Option<Expr>,
    pub interval: Option<Interval>,
    pub sum: Option<Expr>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub struct EigenPair {
    pub eigenvalue: Expr, // sorted by structural Ord
    pub multiplicity: u8,
    pub eigenvectors: Vec<Vec<Expr>>, // each normalized to first non-zero entry = 1, sorted
}

#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub struct EigenResult { pub char_poly: Expr, pub pairs: Vec<EigenPair> }

#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub struct ComplexForm {
    pub rectangular: Expr,
    pub modulus: Expr,
    pub argument: Expr, // principal value in (-pi, pi]
    pub polar: Expr,
    pub exponential: Expr,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[non_exhaustive]
pub enum ConicKind {
    Circle, Ellipse, Parabola, Hyperbola,
    DegeneratePoint, DegenerateLines, DegenerateEmpty,
}

#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub struct ConicProperties {
    pub kind: ConicKind, // from 2x2 (delta) and 3x3 (Delta) invariants
    pub canonical_eq: Expr,
    pub center: Option<(Expr, Expr)>,
    pub rotation: Option<(Expr, Expr)>, // (cos t, sin t) for exact rotated conics
    pub foci: Vec<(Expr, Expr)>,
    pub vertices: Vec<(Expr, Expr)>,
    pub eccentricity: Option<Expr>,
    pub asymptotes: Vec<Expr>,
    pub directrices: Vec<Expr>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[non_exhaustive]
pub enum Parity { Even, Odd, Neither }

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[non_exhaustive]
pub enum AsymptoteKind { Vertical, Horizontal, Oblique }

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
#[non_exhaustive]
pub struct Asymptote { pub kind: AsymptoteKind, pub expr: Expr }

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[non_exhaustive]
pub enum ExtremumKind { LocalMin, LocalMax }

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
#[non_exhaustive]
pub struct Extremum { pub kind: ExtremumKind, pub x: Expr, pub y: Expr }

#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub struct FunctionAnalysis {
    pub var: SymbolId,
    pub domain: Domain,
    pub x_intercepts: Vec<Expr>,
    pub y_intercept: Option<Expr>,
    pub parity: Parity,
    pub asymptotes: Vec<Asymptote>,
    pub critical_points: Vec<Expr>,
    pub extrema: Vec<Extremum>,
    pub inflection_points: Vec<Expr>,
    pub graph_samples: Vec<Vec<(i64, i64)>>, // fixed-point pairs, total <= MAX_GRAPH_SAMPLES
}
// `graph_samples` uses a pure-Rust deterministic fixed-point evaluator with zero
// external float-library calls, clamped to [-10^12, 10^12] on a deterministic
// feature-centered lattice, split on pole/domain breaks or |Δy| > 10^8.

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[non_exhaustive]
pub enum OdeForm { Explicit, Implicit, Particular }

#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub struct OdeSolution {
    pub dependent_var: SymbolId,
    pub independent_var: SymbolId,
    pub form: OdeForm,
    pub relation: Expr,
    pub constants: Vec<SymbolId>,
    pub singular_solutions: Vec<Expr>,
    pub excluded_values: Vec<Expr>,
    pub completeness: Completeness,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[non_exhaustive]
pub enum MatrixCheckKind {
    Arithmetic, Determinant, Inverse, Rank, Eigen, VectorDot, VectorCross, VectorNorm,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[non_exhaustive]
pub enum SeriesCheckKind {
    FiniteDirect, Telescoping, GeometricSum, ConvergenceTest, PowerRadiusAndInterval,
}
```

### M4 `MethodId -> Answer -> Obligation` Dispatch

| `MethodId` | `Answer` | `Obligation` |
|---|---|---|
| `ComplexArith` | `Expr` | `ComplexIdentity { check_polar: false }` |
| `ComplexPolar` | `Complex(ComplexForm)` | `ComplexIdentity { check_polar: true }` |
| `ComplexPolyRoots` | `RootSet` | `Substitution` + `RootIsolation` |
| `CombinatoricsEval` | `Expr` | `CombinatoricsCheck` |
| `BinomialExpansion` | `Expr` | `CombinatoricsCheck` |
| `MatrixArith` | `Expr` (Matrix) | `MatrixCheck { kind: Arithmetic }` |
| `MatrixDet` | `Expr` | `MatrixCheck { kind: Determinant }` |
| `MatrixInverse` | `Expr` (Matrix) | `MatrixCheck { kind: Inverse }` |
| `MatrixRank` | `Expr` | `MatrixCheck { kind: Rank }` |
| `MatrixEigen` | `Eigen(EigenResult)` | `MatrixCheck { kind: Eigen }` |
| `VectorOps` | `Expr` | `MatrixCheck { kind: VectorDot/VectorCross/VectorNorm }` |
| `SumFinite` | `Expr` | `SeriesCheck { kind: FiniteDirect/Telescoping/GeometricSum }` |
| `SeriesConvergence` | `Series(SeriesConvergence)` | `SeriesCheck { kind: ConvergenceTest }` |
| `SeriesRadius` | `Series(SeriesConvergence)` | `SeriesCheck { kind: PowerRadiusAndInterval }` |
| `ConicClassify` | `Conic(ConicProperties)` | `ConicCheck` |
| `FunctionAnalyze` | `FunctionAnalysis(FunctionAnalysis)` | `FunctionAnalysisCheck` |
| `OdeFirstOrder` | `Ode(OdeSolution)` | `OdeCheck { form }` |
| `OdeSecondOrder` | `Ode(OdeSolution)` | `OdeCheck { form }` |

M4 certificate rules: `SeriesCheck` explicitly verifies `sum`, `radius == 1/L`, and
every finite endpoint of `interval`, and NEVER emits `Proved` when an underlying
limit is `Numeric`. `ConicCheck` verifies the `(delta, Delta)` kind, the rotation
substitution back to the original `(x, y)` proportional polynomial identity,
vertices, foci, eccentricity, and asymptotes. `FunctionAnalysisCheck` verifies the
domain, intercepts, parity, asymptotes, `f' = 0`, `f'' = 0`, and graph sample
bounds. `OdeCheck` verifies explicit/particular forms by `y'`/`y''` substitution
via `verify::diff` plus trig-equivalence (including `e^(a*x)*sin/cos(b*x)`
products) and initial-value evaluation, implicit forms by
`y' = -(dF/dx)/(dF/dy)` with `dF/dy != 0`, singular solutions by zero
substitution, and excluded values against divisor zeros.

### M5 Presentation & Content Additions (`v1.0.0`)

M5 is presentation-only: it changes no `MethodId`, `Obligation`, `Answer`,
canonical ordering, hashing, verification path, or solver result.

**Precedence-aware display.** `impl Display for Expr` lives in
`crates/math-core/src/ast/expr_display.rs` with the `ast/expr_display/`
submodules `prec.rs`, `factors.rs`, `calc.rs`, and `m4.rs`. It renders
subtraction as ` - |term|`, parenthesizes additive/lower-precedence factors
inside products, uses juxtaposition only where unambiguous, and keeps powers,
radicals, complex values, matrices, and ODE calls round-trip safe. Display is
presentation-only and never feeds canonical form or verification. The pinned
303-case golden corpus is `crates/math-core/tests/fixtures/display_corpus.json`.

**Theory cards.** `crates/math-steps/data/theory_cards.json` is embedded at
compile time and exposes exactly one card for each of the 96 built-in rules:

```rust
pub struct TheoryCard {
    pub rule_id: String,
    pub formula: String,       // uses only ARG1..ARGn for the rule's arity
    pub text_en: String,
    pub text_ru: String,
    pub example_before: String,
    pub example_after: String,
}
```

`Catalog::theory_card(rule_id)` returns the embedded card. `StepCard` gains
an additive `why: Option<TheoryCard>`; `StepCardDto` gains
`#[serde(default, skip_serializing_if = "Option::is_none")] why:
Option<TheoryCardDto>`, where `TheoryCardDto` carries the rule id, substituted
formula, locale-selected prose, and example pair. The UI Why sheet renders the
card for both RU and EN and falls back to the step explanation when no card
exists. Strict loading rejects duplicate or unknown rule ids, empty prose,
out-of-range `ARGn` placeholders, and arity mismatches.

**Content catalog.** `crates/math-steps/data/explanations.json` contains 3,201
RU/EN keys. The audit requires non-empty text in both locales, identical
placeholder sets, exact `{1..=arity}` coverage with no gaps, and a key for every
rule's `explain_key` whose arity equals `explain_args.len()`.

**Dev-only fuzzing.** `fuzz/` is a non-workspace crate
(`exclude = ["fuzz"]`) with four targets: `parse_protocol`, `protocol_to_expr`,
`keyboard_lexer_infix`, and `display_roundtrip`. The deterministic 545-input
regression corpus lives in
`crates/math-core/tests/fixtures/parser_fuzz_corpus.txt` and runs in
`cargo test`; the release campaign runs 10,000,000 executions with zero panics,
stack overflows, hangs, or budget bypasses.

---

## Engineering Invariants

1. **Determinism**: Byte-for-byte identical output for identical input across platforms, thread counts, and locales. Strictly `BTreeMap`/`BTreeSet`, pinned structural `Ord` on `Expr`/`Guard`/`Condition`, value-aware `cmp_endpoint` for intervals, name-derived `SymbolId`.
2. **Verified steps only**: Every step passes `verify_step(&VerificationContext, &Step, index)` before entering `Solution::steps` (or `ConditionalBranch::steps`), and every completed `Solution` passes `verify(&Solution)`. `verify` independently derives required domain side conditions and never calls `rules`, `engine`, or `poly::factor`.
3. **Modularity**: Soft cap 350 LOC, hard cap 500 LOC per `.rs` file (`tools/ci/check_modularity.sh`); function length <= 60 LOC (`clippy.toml`: `too-many-lines-threshold = 60`).
4. **Performance budgets**:
   - **Desktop baseline (`make bench`, enforced in M1 & M2)**: live typing parse + simplify p99 <= 20 ms; full quadratic <= 5 ms; full 3×3 linear system (primary + alternatives) <= 30 ms; CLI cold start <= 50 ms; release binary peak RSS <= 30 MiB.
   - **On-device Android (`v0.1.0`..`v1.0.0`)**: full budgets re-verified on physical Android device.
