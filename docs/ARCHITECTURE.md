# Architecture (v0.2 — Normative Contract)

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
│   YAML rule engine, independent verify, headless CLI)    │
└──────────────────────────────────────────────────────────┘

   [Dev / Local CI Only — NEVER compiled into release builds]
┌──────────────────────────────────────────────────────────┐
│ crates/math-oracle (offline SymPy 1.14.0 diff harness)   │
└──────────────────────────────────────────────────────────┘
```

## Crate Boundaries (Enforced by `tools/ci/check_modularity.sh`)

| Crate | Responsibility | Strictly Forbidden |
|---|---|---|
| `math-core` | 143-node `CoreNode` wire AST, keyboard protocol parser, exact `num::{Int, Rat}`, canonical `Expr`, embedded YAML rule registry & planner, independent `verify`, headless CLI (`--steps --json`) | UI screens, locale strings, `explanations.json`, HTTP/network, Flutter/FFI types, `unsafe`, `unwrap`/`expect`/`panic` outside tests |
| `math-steps` | Projects `Solution` + `RuleId` + `Step::args` into didactic `StepCard`s, loads & validates `data/explanations.json` (`default` EN + `ru`, `ARGn` arity) | Flutter types, solving/rewriting math logic, `unsafe`, `unwrap`/`expect`/`panic` outside tests |
| `math-ffi` | Thin `cdylib` + `rlib` DTO facade (`SolveRequest`, `SolveResponse`, `StepCardDto`, `VerifySummaryDto`, `Locale`) | Math logic, rule definitions, template parsing. Handwritten code is `#![forbid(unsafe_code)]`; if `flutter_rust_bridge` later generates `frb_generated.rs`, only that isolated generated file may allow `unsafe` if FRB requires it |
| `math-oracle` | Dev-only differential oracle against offline SymPy 1.14.0 (`uv` venv) and fuzzing runner; excluded from `cargo test --workspace` | Being listed as a dependency of any runtime crate or Android build |

---

## Normative Public Contract (`math-core`)

`docs/ARCHITECTURE.md` is the **single source of truth** for `math-core`'s public types. All extensible public structs and enums carry `#[non_exhaustive]`; structs with `#[non_exhaustive]` provide `Default` and constructor/setter methods so external crates (`math-steps`, `math-ffi`, CLI, tests) never depend on struct literals.

### Entry Points

```rust
pub fn parse_protocol(input: &str) -> Result<CoreNode, ParseError>;
pub fn to_expr(node: &CoreNode) -> Result<Expr, ParseError>;
pub fn to_core_node(expr: &Expr) -> CoreNode;
pub fn solve(input: &Expr, opts: &Opts) -> Result<Solution, Unsupported>;
pub fn verify(solution: &Solution) -> Report;
```

### Core Types (M1 Normative Subset)

```rust
/// Deterministic, name-derived variable identifier (UTF-8 sorted, zero global interner state).
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct SymbolId(String);

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct RuleId(String);

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[non_exhaustive]
pub enum TopicId {
    Arithmetic,
    LinearEquations,
    QuadraticEquations,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[non_exhaustive]
pub enum MethodId {
    ArithmeticStandard,
    LinearStandard,
    QuadraticFormula,
    QuadraticFactoring,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[non_exhaustive]
pub enum PhaseId {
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
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[non_exhaustive]
pub enum MathConst {
    Pi,
    E,
    I,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[non_exhaustive]
pub enum FuncKind {
    Sqrt,
    Abs,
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

/// Canonical algebraic IR for M1. M2-M4 constructs (systems, matrices, calculus, sets, intervals)
/// remain wrapped in `Opaque(CoreNode)` in M1 and are promoted per milestone.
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
    Opaque(CoreNode),
}
```

### Solver Options, Solutions, Steps & Verification

```rust
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub struct Opts {
    target_var: Option<SymbolId>,
    method: Option<MethodId>,
    max_steps: usize,        // default: 128 (per method)
    allow_complex: bool,     // default: false (M1 real-only; true -> Unsupported::OutOfScope("complex_roots: M4"))
}
// Constructors/setters: Opts::new(), Default::default(), with_target_var(...),
// with_method(...), with_max_steps(...), with_allow_complex(...), plus read getters.
// Dev-only failure dumps are gated strictly via `#[cfg(debug_assertions)]` + env `MATH_CORE_FAIL_DIR`,
// never exposed as a release ABI option.

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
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
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
#[non_exhaustive]
pub struct Domain {
    pub constraints: BTreeSet<Constraint>,
    pub base_set: BaseSet,
}
// Provides Domain::real(), Default::default() (BaseSet::Real, empty constraints), insert(Constraint).

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
#[non_exhaustive]
pub enum Confidence {
    Proved,  // Symbolically verified on active Domain
    Numeric, // Reserved for M3+ deterministic interval checks; NEVER emitted as Proved
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum Completeness {
    Complete,  // Proven no roots lost or fabricated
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
pub enum Answer {
    Expr(Expr),
    RootSet { roots: Vec<Root>, completeness: Completeness },
    NoSolution { base_set: BaseSet },
    Identity(Domain),
}

#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum Obligation {
    ExprIdentity,
    EqAddSub,
    EqScale { factor: Expr },
    Substitution,
    RootIsolation { degree: u8 },
    NoSolutionProof,
    IdentityProof,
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
    pub steps: Vec<Step>,
    pub answer: Answer,
    pub alternatives: Vec<AlternativeSolution>,
    pub domain: Domain,
    pub confidence: Confidence,
}

#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum VerifyFailure {
    NonZeroResidual,
    MissingDomainGuard(Constraint),
    FactorNotProvablyNonZero(Expr),
    InvalidRoot(Expr),
    VietaMismatch,
    StepChainBroken { index: usize },
    OpaqueNotVerifiable,
    NoSolutionUnproved,
    IdentityUnproved,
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
pub struct Report {
    pub step_reports: Vec<StepReport>,
    pub cross_step_failures: Vec<VerifyFailure>,
}
// Methods: Report::passed(&self) -> bool (all step_reports have failure.is_none() && cross_step_failures.is_empty()),
// Report::overall_confidence(&self) -> Option<Confidence> (Proved iff every step is Proved, else Numeric if any Numeric).

#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum Unsupported {
    OutOfScope(&'static str),
    NeedsAssumption { reason: &'static str, symbols: Vec<SymbolId> },
    StepLimitExceeded { method: MethodId, limit: usize },
    VerificationFailed { rule: RuleId, failure: VerifyFailure },
    ParseFailure(ParseError),
}

#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub struct ParseError {
    pub code: &'static str,
    pub byte_offset: usize,
    pub message: String,
}
```

---

## Engineering Invariants

1. **Determinism**: Byte-for-byte identical output for identical input across platforms, thread counts, and locales. Strictly `BTreeMap`/`BTreeSet` (never `HashMap`/`HashSet` iteration in output paths), pinned total `Ord` on `Expr`, name-derived `SymbolId`.
2. **Verified steps only**: Every step passes `verify_step(&VerificationContext, &Step)` before entering `Solution::steps`, and every completed solution passes `verify(&Solution)`. `verify` independently derives required domain side conditions and rejects rules with missing guards.
3. **Modularity**: Soft cap 350 LOC, hard cap 500 LOC per `.rs` file (`tools/ci/check_modularity.sh`); function length <= 60 LOC (`clippy.toml`: `too-many-lines-threshold = 60`).
4. **Performance budgets**:
   - **M1 (`v0.1.0-m1-core`, desktop baseline reported via `make bench`)**: live typing parse + simplify p99 <= 20 ms; full quadratic <= 5 ms; CLI cold start <= 50 ms; peak RSS <= 30 MB.
   - **M2+ / On-device (`v0.1.0`..`v1.0.0`)**: 3x3 linear system <= 30 ms (enforced in M2 when systems enter scope); full budgets re-verified on physical Android device via `adb`.
