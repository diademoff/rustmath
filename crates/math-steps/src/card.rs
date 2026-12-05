//! Public didactic card types.

use math_core::{Confidence, MethodId};

use crate::TheoryCard;

/// Output locale for didactic templates.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum Locale {
    /// English.
    En,
    /// Russian.
    Ru,
}

/// One rendered, verified step.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub struct StepCard {
    /// Zero-based step index.
    pub index: usize,
    /// Rule that produced the step.
    pub rule_id: String,
    /// Explanation key used for the step text.
    pub explain_key: String,
    /// Localized explanation text.
    pub text: String,
    /// Expression before the rewrite.
    pub before: String,
    /// Expression after the rewrite.
    pub after: String,
    /// Whether the step was proved.
    pub verified: bool,
    /// Verification confidence carried by the step.
    pub confidence: Confidence,
    /// Localized verification status label (never says "proved" for `Numeric`).
    pub confidence_label: String,
    /// Theory card explaining the applied rule, when one exists.
    pub why: Option<TheoryCard>,
}

/// Rendered alternative method.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub struct AlternativeCard {
    /// Alternative method.
    pub method_id: MethodId,
    /// Localized method label.
    pub method_label: String,
    /// Rendered steps of the alternative.
    pub steps: Vec<StepCard>,
    /// Localized final answer.
    pub answer: String,
}

/// Fully rendered solution for presentation.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub struct DidacticSolution {
    /// Original problem text.
    pub problem: String,
    /// Primary method.
    pub method_id: MethodId,
    /// Localized primary method label.
    pub method_label: String,
    /// Rendered primary steps.
    pub steps: Vec<StepCard>,
    /// Localized final answer.
    pub answer: String,
    /// Alternative methods, each independently verified.
    pub alternatives: Vec<AlternativeCard>,
    /// Active domain description.
    pub domain: String,
    /// Whether the whole solution is symbolically proved.
    pub verified: bool,
    /// Overall verification confidence of the solution.
    pub confidence: Confidence,
    /// Localized verification status label (never says "proved" for `Numeric`).
    pub confidence_label: String,
}
