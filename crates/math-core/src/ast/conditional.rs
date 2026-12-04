//! Canonical parameter guards, conditions and conditional branches.

use core::fmt;
use std::collections::BTreeSet;

use super::{Answer, Confidence, Domain, Expr, RelOp, Step};

/// Maximum number of flat branches in one `Answer::Conditional`.
pub const MAX_CONDITIONAL_BRANCHES: usize = 16;

/// A canonical relational guard of the form `lhs <op> 0`.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
#[non_exhaustive]
pub struct Guard {
    op: RelOp,
    lhs: Expr,
}

impl Guard {
    /// Builds the raw canonical guard `lhs <op> 0`.
    #[must_use]
    pub fn new(op: RelOp, lhs: Expr) -> Self {
        Self { op, lhs }
    }

    /// Builds `expr = 0`.
    #[must_use]
    pub fn zero(expr: Expr) -> Self {
        Self::new(RelOp::Eq, expr)
    }

    /// Builds `expr != 0`.
    #[must_use]
    pub fn non_zero(expr: Expr) -> Self {
        Self::new(RelOp::Neq, expr)
    }

    /// Builds `expr > 0`.
    #[must_use]
    pub fn positive(expr: Expr) -> Self {
        Self::new(RelOp::Gt, expr)
    }

    /// Builds `expr < 0`.
    #[must_use]
    pub fn negative(expr: Expr) -> Self {
        Self::new(RelOp::Lt, expr)
    }

    /// Builds `expr >= 0`.
    #[must_use]
    pub fn non_negative(expr: Expr) -> Self {
        Self::new(RelOp::Ge, expr)
    }

    /// Returns the comparison operator.
    #[must_use]
    pub fn op(&self) -> RelOp {
        self.op
    }

    /// Returns the left-hand side.
    #[must_use]
    pub fn lhs(&self) -> &Expr {
        &self.lhs
    }
}

impl fmt::Display for Guard {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{} {} 0", self.lhs, self.op.as_str())
    }
}

/// Conjunction of canonical parameter guards.
#[derive(Clone, Debug, Default, PartialEq, Eq, PartialOrd, Ord)]
#[non_exhaustive]
pub struct Condition {
    guards: BTreeSet<Guard>,
}

impl Condition {
    /// Returns the empty conjunction.
    #[must_use]
    pub fn empty() -> Self {
        Self::default()
    }

    /// Builds a conjunction from any guard iterator.
    #[must_use]
    pub fn from_guards(guards: impl IntoIterator<Item = Guard>) -> Self {
        Self {
            guards: guards.into_iter().collect(),
        }
    }

    /// Returns the guards in deterministic order.
    #[must_use]
    pub fn guards(&self) -> &BTreeSet<Guard> {
        &self.guards
    }

    /// Returns true when the conjunction has no guards.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.guards.is_empty()
    }
}

impl fmt::Display for Condition {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.guards.is_empty() {
            return f.write_str("true");
        }
        for (index, guard) in self.guards.iter().enumerate() {
            if index > 0 {
                f.write_str(" and ")?;
            }
            write!(f, "{guard}")?;
        }
        Ok(())
    }
}

/// One flat leaf of an `Answer::Conditional`.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub struct ConditionalBranch {
    /// Guard conjunction that selects this branch.
    pub condition: Condition,
    /// Branch-local verified steps.
    pub steps: Vec<Step>,
    /// Branch answer; never another `Answer::Conditional`.
    pub answer: Box<Answer>,
    /// Branch domain, a superset of the condition guards.
    pub domain: Domain,
    /// Branch confidence.
    pub confidence: Confidence,
}

impl ConditionalBranch {
    /// Builds a flat conditional branch.
    #[must_use]
    pub fn new(
        condition: Condition,
        steps: Vec<Step>,
        answer: impl Into<Box<Answer>>,
        domain: Domain,
        confidence: Confidence,
    ) -> Self {
        Self {
            condition,
            steps,
            answer: answer.into(),
            domain,
            confidence,
        }
    }
}
