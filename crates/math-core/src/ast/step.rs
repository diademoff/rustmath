//! Verified rewrite steps and their transform/conclusion role.

use super::{Confidence, Expr, Obligation, RuleId, StepDetail};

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
    /// Structured detail attached to the step.
    pub detail: Option<StepDetail>,
    /// Nested verified sub-steps.
    pub substeps: Vec<Self>,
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
            detail: None,
            substeps: Vec::new(),
        }
    }

    /// Attaches structured detail to the step.
    #[must_use]
    pub fn with_detail(mut self, detail: StepDetail) -> Self {
        self.detail = Some(detail);
        self
    }

    /// Attaches nested verified sub-steps.
    #[must_use]
    pub fn with_substeps(mut self, substeps: Vec<Self>) -> Self {
        self.substeps = substeps;
        self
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
            | Obligation::SystemEquivStep
            | Obligation::MatrixStep { .. }
            | Obligation::TrigIdentity
            | Obligation::DerivStep
            | Obligation::IntegralStep { .. }
            | Obligation::LimitStep { .. }
            | Obligation::FtcEvalBar
            | Obligation::OdeStep { .. }
            | Obligation::SumStep => StepKind::Transform,
            _ => StepKind::Conclusion,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::Step;
    use crate::ast::{Confidence, Expr, Obligation, RuleId, StepDetail};

    #[test]
    fn builders_initialize_and_attach_detail() {
        let step = Step::transform(
            RuleId::new("r"),
            Expr::int(1),
            Expr::int(2),
            Obligation::ExprIdentity,
            Confidence::Proved,
            Vec::new(),
        );
        assert!(step.detail.is_none() && step.substeps.is_empty());
        let detailed = step
            .clone()
            .with_detail(StepDetail::Calculations(Vec::new()))
            .with_substeps(vec![step]);
        assert!(detailed.detail.is_some());
        assert_eq!(detailed.substeps.len(), 1);
    }
}
