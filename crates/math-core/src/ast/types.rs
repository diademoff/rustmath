//! Solver output, verification report and unsupported-result types.

use core::fmt;

use super::{Domain, Expr, MethodId, ParseError};

/// Identifier of a rewrite rule.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct RuleId(String);

impl RuleId {
    /// Builds a rule identifier.
    #[must_use]
    pub fn new(value: impl Into<String>) -> Self {
        Self(value.into())
    }

    /// Returns the rule identifier text.
    #[must_use]
    pub fn as_str(&self) -> &str {
        &self.0
    }
}

impl fmt::Display for RuleId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0)
    }
}

/// How strongly a result was established.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
#[non_exhaustive]
pub enum Confidence {
    /// Symbolically verified on the active domain.
    Proved,
    /// Checked numerically only; never reported as `Proved`.
    Numeric,
}

impl Confidence {
    /// Returns [`Confidence::Proved`].
    #[must_use]
    pub fn proved() -> Self {
        Self::Proved
    }

    /// Returns [`Confidence::Numeric`].
    #[must_use]
    pub fn numeric() -> Self {
        Self::Numeric
    }
}

/// Whether the emitted roots are provably complete.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum Completeness {
    /// No root was lost or fabricated.
    Complete,
    /// Every emitted root is verified, completeness unproved.
    SoundOnly,
}

/// A root together with its multiplicity.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub struct Root {
    /// Root expression.
    pub expr: Expr,
    /// Multiplicity, at least one.
    pub multiplicity: u8,
}

/// Final answer shape.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum Answer {
    /// Single expression answer.
    Expr(Expr),
    /// Root set with a completeness claim.
    RootSet {
        /// Emitted roots in deterministic order.
        roots: Vec<Root>,
        /// Completeness claim.
        completeness: Completeness,
    },
    /// Proven to have no solution in the base set.
    NoSolution {
        /// Base set used for the proof.
        base_set: super::BaseSet,
    },
    /// Equation that holds for every value in the domain.
    Identity(Domain),
}

/// What `verify` must prove for a step.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum Obligation {
    /// `before` and `after` are algebraically identical.
    ExprIdentity,
    /// Equality preserved by adding or subtracting the same term.
    EqAddSub,
    /// Equality preserved by scaling with a provably nonzero factor.
    EqScale {
        /// Scaling factor.
        factor: Expr,
    },
    /// Candidate roots satisfy the original equation.
    Substitution,
    /// Roots are complete for a polynomial of this degree.
    RootIsolation {
        /// Polynomial degree.
        degree: u8,
    },
    /// The equation provably has no solution.
    NoSolutionProof,
    /// The equation is an identity.
    IdentityProof,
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
}

/// A complete alternative method result.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub struct AlternativeSolution {
    /// Method used.
    pub method: MethodId,
    /// Verified steps.
    pub steps: Vec<Step>,
    /// Final answer.
    pub answer: Answer,
    /// Active domain.
    pub domain: Domain,
    /// Verification confidence.
    pub confidence: Confidence,
}

/// A complete solution returned by `solve`.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub struct Solution {
    /// Original problem expression.
    pub problem: Expr,
    /// Primary method.
    pub method: MethodId,
    /// Verified steps of the primary method.
    pub steps: Vec<Step>,
    /// Final answer.
    pub answer: Answer,
    /// Additional verified methods.
    pub alternatives: Vec<AlternativeSolution>,
    /// Active domain.
    pub domain: Domain,
    /// Verification confidence.
    pub confidence: Confidence,
}

/// Why a step or solution failed verification.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum VerifyFailure {
    /// The residual is not provably zero.
    NonZeroResidual,
    /// A required side condition is missing.
    MissingDomainGuard(super::Constraint),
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
    /// The step touches an opaque subterm.
    OpaqueNotVerifiable,
    /// The no-solution claim was not proved.
    NoSolutionUnproved,
    /// The identity claim was not proved.
    IdentityUnproved,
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
    pub confidence: Option<Confidence>,
    /// Failure, when the step did not verify.
    pub failure: Option<VerifyFailure>,
}

impl StepReport {
    /// Builds a passing step report.
    #[must_use]
    pub fn new(step_index: usize, rule: RuleId, confidence: Option<Confidence>) -> Self {
        Self {
            step_index,
            rule,
            confidence,
            failure: None,
        }
    }

    /// Builds a failing step report.
    #[must_use]
    pub fn failed(step_index: usize, rule: RuleId) -> Self {
        Self {
            step_index,
            rule,
            confidence: None,
            failure: Some(VerifyFailure::NonZeroResidual),
        }
    }
}

/// Whole-solution verification report.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub struct Report {
    /// Per-step outcomes.
    pub step_reports: Vec<StepReport>,
    /// Failures that span multiple steps.
    pub cross_step_failures: Vec<VerifyFailure>,
}

impl Report {
    /// Builds a report from its parts.
    #[must_use]
    pub fn new(step_reports: Vec<StepReport>, cross_step_failures: Vec<VerifyFailure>) -> Self {
        Self {
            step_reports,
            cross_step_failures,
        }
    }

    /// Returns true when every step and cross-step check passed.
    #[must_use]
    pub fn passed(&self) -> bool {
        self.cross_step_failures.is_empty()
            && self
                .step_reports
                .iter()
                .all(|report| report.failure.is_none())
    }

    /// Returns the overall confidence, or `None` when nothing was proved.
    #[must_use]
    pub fn overall_confidence(&self) -> Option<Confidence> {
        if self.step_reports.is_empty()
            || self
                .step_reports
                .iter()
                .any(|report| report.failure.is_some())
        {
            return None;
        }
        if self
            .step_reports
            .iter()
            .all(|report| report.confidence == Some(Confidence::Proved))
        {
            return Some(Confidence::Proved);
        }
        if self
            .step_reports
            .iter()
            .any(|report| report.confidence == Some(Confidence::Numeric))
        {
            return Some(Confidence::Numeric);
        }
        None
    }
}

/// Structured out-of-scope or budget failure.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum Unsupported {
    /// The construct belongs to a later milestone.
    OutOfScope(&'static str),
    /// Additional assumptions are required.
    NeedsAssumption {
        /// Why the solver cannot proceed.
        reason: &'static str,
        /// Symbols that need assumptions.
        symbols: Vec<super::SymbolId>,
    },
    /// The step budget was exhausted.
    StepLimitExceeded {
        /// Method that ran out of budget.
        method: MethodId,
        /// Configured limit.
        limit: usize,
    },
    /// Verification rejected the result.
    VerificationFailed {
        /// Rule whose step failed.
        rule: RuleId,
        /// Verification failure.
        failure: VerifyFailure,
    },
    /// The input could not be parsed or converted.
    ParseFailure(ParseError),
}
