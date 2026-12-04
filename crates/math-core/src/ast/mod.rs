//! Wire AST, canonical `Expr` IR and normative solver types.

mod convert;
mod core_node;
mod domain;
mod error;
mod expr;
mod node_type;
mod ord;
mod types;

pub use convert::{MAX_EXPR_DEPTH, to_core_node, to_expr};
pub use core_node::CoreNode;
pub use domain::{BaseSet, Constraint, Domain, Opts};
pub use error::ParseError;
pub use expr::{Expr, FuncKind, MathConst, MethodId, PhaseId, RelOp, SymbolId, TopicId};
pub use node_type::{ALL_NODE_TYPES, CoreNodeType};
pub use types::{
    AlternativeSolution, Answer, Completeness, Confidence, Obligation, Report, Root, RuleId,
    Solution, Step, StepReport, Unsupported, VerifyFailure,
};
