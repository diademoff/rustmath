//! Wire AST, canonical `Expr` IR and normative solver types.

mod conditional;
mod convert;
mod convert_m3;
mod convert_m3_wire;
mod core_node;
mod domain;
mod error;
mod expr;
mod expr_display;
mod expr_m3;
mod expr_walk;
mod ids;
mod interval;
mod method_names;
mod node_type;
mod ord;
mod report;
mod types;

pub use conditional::{Condition, ConditionalBranch, Guard, MAX_CONDITIONAL_BRANCHES};
pub use convert::{MAX_EXPR_DEPTH, to_core_node, to_expr};
pub use core_node::CoreNode;
pub use domain::{BaseSet, Constraint, Domain, Opts};
pub use error::ParseError;
pub use expr::{Expr, FuncKind, LimitDir, MAX_EXPR_NODES, MathConst, RelOp};
pub use expr_m3::MAX_DERIV_ORDER;
pub use ids::{InjectiveKind, MethodId, PhaseId, RuleId, SymbolId, TopicId};
pub use interval::{Bound, Endpoint, Interval};
pub use node_type::{ALL_NODE_TYPES, CoreNodeType};
pub use report::{BranchReport, Report, StepReport, VerifyFailure};
pub use types::{
    AlternativeSolution, Answer, Completeness, Confidence, DivergenceKind, Obligation, Root,
    Solution, Step, Unsupported,
};
