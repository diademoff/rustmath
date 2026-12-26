//! Wire AST, canonical `Expr` IR and normative solver types.

pub(crate) mod binders;
mod conditional;
mod convert;
mod convert_m3;
mod convert_m3_wire;
mod convert_m4;
mod convert_m4_wire;
mod convert_solve;
mod core_node;
mod detail;
mod domain;
mod error;
mod expr;
mod expr_display;
mod expr_m3;
mod expr_walk;
pub(crate) mod ftc_forms;
mod ids;
mod interval;
mod m4_types;
mod method_names;
mod node_type;
mod obligation;
mod ord;
mod phase;
pub(crate) mod reflection;
mod report;
mod step;
pub(crate) mod substitution;
mod types;

pub use conditional::{Condition, ConditionalBranch, Guard, MAX_CONDITIONAL_BRANCHES};
pub use convert::{MAX_EXPR_DEPTH, to_core_node, to_expr, to_expr_for_solve};
pub use core_node::CoreNode;
pub use detail::{
    AssignRole, BranchConnector, CalcKind, CalcLine, CaseItem, CaseSplitKind, CriticalPoint,
    DomainGuardItem, IndeterminateForm, RootCheckItem, RootVerdict, SignInterval, SignValue,
    StepDetail, SubProof, SubProofRole,
};
pub use domain::{BaseSet, Constraint, Domain, Opts};
pub use error::ParseError;
pub use expr::{Expr, FuncKind, LimitDir, MAX_EXPR_NODES, MathConst, RelOp};
pub use expr_m3::MAX_DERIV_ORDER;
pub use ids::{InjectiveKind, MethodId, RuleId, SymbolId, TopicId};
pub use interval::{Bound, Endpoint, Interval};
pub use m4_types::{
    AnalysisMode, Asymptote, AsymptoteKind, ComplexForm, ConicKind, ConicProperties,
    ConvergenceVerdict, DecompKind, EigenPair, EigenResult, Extremum, ExtremumKind,
    FunctionAnalysis, MAX_BINOMIAL_EXP, MAX_FACTORIAL_N, MAX_FINITE_SUM_DIRECT, MAX_GRAPH_SAMPLES,
    MAX_MATRIX_DIM, MAX_MATRIX_POWER, MAX_ODE_ORDER, MatrixCheckKind, OdeForm, OdeSolution, Parity,
    SeriesCheckKind, SeriesConvergence, SeriesTestKind,
};
pub use node_type::{ALL_NODE_TYPES, CoreNodeType};
pub use obligation::OdeStepKind;
#[cfg(kani)]
pub(crate) use ord::rank;
pub use phase::PhaseId;
pub use report::{AlternativeReport, BranchReport, Report, StepReport, VerifyFailure};
pub use step::{Step, StepKind};
pub use types::{
    AlternativeSolution, Answer, Completeness, Confidence, DivergenceKind, IntegralSubst,
    LimitStepKind, MatrixStepKind, Obligation, PeriodicFamily, PeriodicInterval, Root, Solution,
    Unsupported,
};
