//! Verification failures and per-step/whole-solution reports.

use super::{Constraint, Expr, RuleId};

/// Why a step or solution failed verification.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum VerifyFailure {
    /// The residual is not provably zero.
    NonZeroResidual,
    /// A required side condition is missing.
    MissingDomainGuard(Constraint),
    /// A factor could not be proved nonzero.
    FactorNotProvablyNonZero(Expr),
    /// A candidate root does not satisfy the problem.
    InvalidRoot(Expr),
    /// Vieta checks did not hold.
    VietaMismatch,
    /// Consecutive steps do not chain.
    StepChainBroken {
        /// Index of the broken step.
        index: usize,
    },
    /// A transform step leaves the expression unchanged.
    NoOpTransform,
    /// The step touches an opaque subterm.
    OpaqueNotVerifiable,
    /// The no-solution claim was not proved.
    NoSolutionUnproved,
    /// The identity claim was not proved.
    IdentityUnproved,
    /// The conclusion does not follow from the final transform.
    InvalidConclusion,
    /// Attached step detail is inconsistent with the step.
    InvalidStepDetail(&'static str),
    /// An inequality was scaled in the wrong direction.
    InequalityDirectionInvalid,
    /// An interval endpoint or cell contradicts the sign chart.
    IntervalSignMismatch,
    /// A non-equivalent implication was never closed by a filter proof.
    UnfilteredImplication,
    /// An extraneous root survived the domain filter.
    ExtraneousRootKept(Expr),
    /// A valid root was discarded by the domain filter.
    ValidRootDiscarded(Expr),
    /// The parametric branch partition is incomplete.
    ParametricPartitionIncomplete,
    /// A parametric branch failed verification.
    ParametricBranchInvalid {
        /// Zero-based branch index.
        branch_index: usize,
    },
    /// A system residual is not zero.
    SystemResidualNonZero {
        /// Zero-based equation index.
        equation_index: usize,
    },
    /// Independent system rank disagrees with the claimed solution.
    SystemRankMismatch,
    /// A nonlinear-system tuple is malformed or fails an original equation.
    NonlinearTupleMismatch,
    /// An explicit resource cap was exceeded inside verification.
    BudgetExceeded(&'static str),
    /// The derivative does not match the expected result.
    DerivativeMismatch,
    /// The implicit derivative does not satisfy the residual identity.
    ImplicitDerivMismatch,
    /// The Taylor polynomial does not match the derivatives at the center.
    TaylorMismatch,
    /// The antiderivative does not differentiate back to the integrand.
    AntiderivativeMismatch,
    /// The claimed limit does not match the true limit.
    LimitMismatch,
    /// A definite integral crosses an interior discontinuity.
    DefiniteIntegralDiscontinuity,
    /// The definite integral value does not match.
    DefiniteIntegralMismatch,
    /// The area partition is incomplete or inconsistent.
    AreaPartitionIncomplete,
    /// The deterministic numerical check failed to pass.
    NumericCheckFailed,
    /// A step claimed `Proved` while only a numeric check succeeded.
    FalseProvedDowngrade,
    /// The complex identity or polar certificate does not hold.
    ComplexMismatch,
    /// The combinatorics value does not match.
    CombinatoricsMismatch,
    /// The matrix/vector certificate does not hold.
    MatrixMismatch,
    /// The series certificate does not hold.
    SeriesMismatch,
    /// The conic certificate does not hold.
    ConicMismatch,
    /// The function-analysis certificate does not hold.
    FunctionAnalysisMismatch,
    /// The ODE residual does not vanish.
    OdeMismatch,
    /// The ODE initial value does not match.
    OdeIvpMismatch,
    /// An integer number-theory value does not match.
    NumberTheoryMismatch,
}
/// Verification outcome for one step.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub struct StepReport {
    /// Index of the step in the solution.
    pub step_index: usize,
    /// Rule that produced the step.
    pub rule: RuleId,
    /// Confidence assigned to the step, when any.
    pub confidence: Option<super::Confidence>,
    /// Failure, when the step did not verify.
    pub failure: Option<VerifyFailure>,
    /// Failures of the attached detail.
    pub detail_failures: Vec<VerifyFailure>,
    /// Verification outcomes of nested sub-steps.
    pub substep_reports: Vec<StepReport>,
}

impl StepReport {
    /// Builds a passing step report.
    #[must_use]
    pub fn new(step_index: usize, rule: RuleId, confidence: Option<super::Confidence>) -> Self {
        Self {
            step_index,
            rule,
            confidence,
            failure: None,
            detail_failures: Vec::new(),
            substep_reports: Vec::new(),
        }
    }

    /// Builds a failing step report.
    #[must_use]
    pub fn failed(step_index: usize, rule: RuleId) -> Self {
        Self {
            failure: Some(VerifyFailure::NonZeroResidual),
            ..Self::new(step_index, rule, None)
        }
    }

    /// Returns true when the step, its detail and every sub-step passed.
    #[must_use]
    pub fn passed(&self) -> bool {
        self.failure.is_none()
            && self.detail_failures.is_empty()
            && self.substep_reports.iter().all(StepReport::passed)
    }

    /// Returns the confidence folded over every sub-step, or `None` when any failed.
    #[must_use]
    pub fn effective_confidence(&self) -> Option<super::Confidence> {
        let mut total = self.confidence?;
        for report in &self.substep_reports {
            total = total.combine(report.effective_confidence()?);
        }
        self.passed().then_some(total)
    }
}

/// Verification outcome for one parametric branch.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub struct BranchReport {
    /// Zero-based branch index.
    pub branch_index: usize,
    /// Per-step outcomes inside the branch.
    pub step_reports: Vec<StepReport>,
    /// Failures that span multiple branch steps.
    pub cross_step_failures: Vec<VerifyFailure>,
}

impl BranchReport {
    /// Builds a branch report from its parts.
    #[must_use]
    pub fn new(
        branch_index: usize,
        step_reports: Vec<StepReport>,
        cross_step_failures: Vec<VerifyFailure>,
    ) -> Self {
        Self {
            branch_index,
            step_reports,
            cross_step_failures,
        }
    }

    /// Returns true when at least one branch step passed and no failures occurred.
    #[must_use]
    pub fn passed(&self) -> bool {
        !self.step_reports.is_empty()
            && self.cross_step_failures.is_empty()
            && self.step_reports.iter().all(StepReport::passed)
    }
}

/// Verification outcome for one alternative solution.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub struct AlternativeReport {
    /// Per-step outcomes of the alternative.
    pub step_reports: Vec<StepReport>,
    /// Per-branch outcomes of a conditional alternative answer.
    pub branch_reports: Vec<BranchReport>,
    /// Failures that span multiple steps.
    pub cross_step_failures: Vec<VerifyFailure>,
}

impl AlternativeReport {
    /// Builds an alternative report from its parts.
    #[must_use]
    pub fn new(
        step_reports: Vec<StepReport>,
        branch_reports: Vec<BranchReport>,
        cross_step_failures: Vec<VerifyFailure>,
    ) -> Self {
        Self {
            step_reports,
            branch_reports,
            cross_step_failures,
        }
    }

    /// Returns true when every step, branch and cross-step check passed.
    #[must_use]
    pub fn passed(&self) -> bool {
        self.cross_step_failures.is_empty()
            && self.step_reports.iter().all(StepReport::passed)
            && self.branch_reports.iter().all(BranchReport::passed)
    }

    /// Returns the overall confidence, or `None` when verification failed.
    #[must_use]
    pub fn overall_confidence(&self) -> Option<super::Confidence> {
        if !self.passed() {
            return None;
        }
        fold_confidence(&self.step_reports, &self.branch_reports)
    }
}

/// Whole-solution verification report.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub struct Report {
    /// Per-step outcomes.
    pub step_reports: Vec<StepReport>,
    /// Per-branch outcomes for `Answer::Conditional`.
    pub branch_reports: Vec<BranchReport>,
    /// Per-alternative outcomes.
    pub alternative_reports: Vec<AlternativeReport>,
    /// Failures that span multiple steps.
    pub cross_step_failures: Vec<VerifyFailure>,
}

impl Report {
    /// Builds a report from its parts with no branch or alternative reports.
    #[must_use]
    pub fn new(step_reports: Vec<StepReport>, cross_step_failures: Vec<VerifyFailure>) -> Self {
        Self {
            step_reports,
            branch_reports: Vec::new(),
            alternative_reports: Vec::new(),
            cross_step_failures,
        }
    }

    /// Builds a report including parametric branch reports.
    #[must_use]
    pub fn with_branches(
        step_reports: Vec<StepReport>,
        branch_reports: Vec<BranchReport>,
        cross_step_failures: Vec<VerifyFailure>,
    ) -> Self {
        Self {
            step_reports,
            branch_reports,
            alternative_reports: Vec::new(),
            cross_step_failures,
        }
    }

    /// Builds a report including branch and alternative reports.
    #[must_use]
    pub fn with_all(
        step_reports: Vec<StepReport>,
        branch_reports: Vec<BranchReport>,
        alternative_reports: Vec<AlternativeReport>,
        cross_step_failures: Vec<VerifyFailure>,
    ) -> Self {
        Self {
            step_reports,
            branch_reports,
            alternative_reports,
            cross_step_failures,
        }
    }

    /// Returns true when every step, branch, alternative and cross-step check passed.
    #[must_use]
    pub fn passed(&self) -> bool {
        self.cross_step_failures.is_empty()
            && self.step_reports.iter().all(StepReport::passed)
            && self.branch_reports.iter().all(BranchReport::passed)
            && self
                .alternative_reports
                .iter()
                .all(AlternativeReport::passed)
    }

    /// Returns the overall confidence, or `None` when verification failed or nothing was proved.
    #[must_use]
    pub fn overall_confidence(&self) -> Option<super::Confidence> {
        if !self.passed() {
            return None;
        }
        let mut total = fold_confidence(&self.step_reports, &self.branch_reports)?;
        for report in &self.alternative_reports {
            total = total.combine(report.overall_confidence()?);
        }
        Some(total)
    }
}

fn fold_confidence(
    step_reports: &[StepReport],
    branch_reports: &[BranchReport],
) -> Option<super::Confidence> {
    let branch_steps = branch_reports
        .iter()
        .flat_map(|branch| branch.step_reports.iter());
    let mut total: Option<super::Confidence> = None;
    for report in step_reports.iter().chain(branch_steps) {
        let confidence = report.effective_confidence()?;
        total = Some(match total {
            Some(previous) => previous.combine(confidence),
            None => confidence,
        });
    }
    total
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ast::Confidence;
    #[test]
    fn substeps_gate_passed_and_confidence() {
        let sub = StepReport::new(1, RuleId::new("s"), Some(Confidence::Numeric));
        let mut report = StepReport::new(0, RuleId::new("r"), Some(Confidence::Proved));
        report.substep_reports = vec![sub];
        assert_eq!(report.effective_confidence(), Some(Confidence::Numeric));
        report.substep_reports[0].failure = Some(VerifyFailure::InvalidConclusion);
        assert!(!report.passed() && report.effective_confidence().is_none());
    }
}
