//! Verified rewrite steps and their transform/conclusion role.

use super::{Confidence, Expr, Obligation, RuleId};

/// Whether a step rewrites the current expression or concludes the solution.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum StepKind {
    /// Rewrites the current expression into the next one.
    Transform,
    /// States the final answer.
    Conclusion,
}

/// One verified rewrite step.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub struct Step {
    /// Rule that produced the step.
    pub rule: RuleId,
    /// Expression before rewriting.
    pub before: Expr,
    /// Expression after rewriting.
    pub after: Expr,
    /// Obligation checked by `verify`.
    pub obligation: Obligation,
    /// Verification confidence.
    pub confidence: Confidence,
    /// Rule-side arguments kept for didactics.
    pub args: Vec<Expr>,
    /// Whether the step transforms or concludes.
    pub kind: StepKind,
}

impl Step {
    /// Builds a transformation step.
    #[must_use]
    pub fn transform(
        rule: RuleId,
        before: Expr,
        after: Expr,
        obligation: Obligation,
        confidence: Confidence,
        args: Vec<Expr>,
    ) -> Self {
        Self::build(
            rule,
            before,
            after,
            obligation,
            confidence,
            args,
            StepKind::Transform,
        )
    }

    /// Builds a conclusion step.
    #[must_use]
    pub fn conclusion(
        rule: RuleId,
        before: Expr,
        after: Expr,
        obligation: Obligation,
        confidence: Confidence,
        args: Vec<Expr>,
    ) -> Self {
        Self::build(
            rule,
            before,
            after,
            obligation,
            confidence,
            args,
            StepKind::Conclusion,
        )
    }

    fn build(
        rule: RuleId,
        before: Expr,
        after: Expr,
        obligation: Obligation,
        confidence: Confidence,
        args: Vec<Expr>,
        kind: StepKind,
    ) -> Self {
        Self {
            rule,
            before,
            after,
            obligation,
            confidence,
            args,
            kind,
        }
    }

    /// Returns the default step kind for one obligation.
    #[must_use]
    pub fn default_kind_for(obligation: &Obligation) -> StepKind {
        match obligation {
            Obligation::ExprIdentity
            | Obligation::EqAddSub
            | Obligation::EqScale { .. }
            | Obligation::Substitution
            | Obligation::InequalityPreserved { .. }
            | Obligation::ImplicationStep
            | Obligation::ApplyInjective { .. }
            | Obligation::SystemEquivStep => StepKind::Transform,
            _ => StepKind::Conclusion,
        }
    }
}
