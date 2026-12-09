//! Public didactic card types.

use std::collections::BTreeMap;

use math_core::display_ast::DisplayNode;
use math_core::{Confidence, MethodId, StepKind};
use serde::{Deserialize, Serialize};

use crate::TheoryCard;
use crate::card_detail::StepDetailCard;

/// Output locale for didactic templates.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum Locale {
    /// English.
    En,
    /// Russian.
    Ru,
}

/// One localized fragment of prose or mathematics.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "k", rename_all = "snake_case")]
pub enum TextSpan {
    /// Plain prose.
    Text {
        /// Localized text.
        text: String,
    },
    /// Presentation-only mathematics.
    Math {
        /// Display tree for the fragment.
        display: DisplayNode,
    },
}

impl TextSpan {
    /// Builds a prose fragment.
    #[must_use]
    pub fn text(text: impl Into<String>) -> Self {
        Self::Text { text: text.into() }
    }

    /// Builds a display fragment.
    #[must_use]
    pub fn math(display: DisplayNode) -> Self {
        Self::Math { display }
    }
}

/// One label/value row inside a structured property section.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub struct PropertyRow {
    /// Localized row label.
    pub label: String,
    /// Localized value fragments.
    pub value_spans: Vec<TextSpan>,
}

/// One structured card of answer properties.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub struct PropertySection {
    /// Stable section identifier.
    pub id: String,
    /// Localized section title.
    pub title: String,
    /// Property rows in presentation order.
    pub rows: Vec<PropertyRow>,
}

/// One verified branch of a parametric answer.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub struct ConditionalBranchCard {
    /// Localized condition fragments.
    pub condition_spans: Vec<TextSpan>,
    /// Rendered verified steps of the branch.
    pub steps: Vec<StepCard>,
    /// Final answer of the branch.
    pub answer_spans: Vec<TextSpan>,
    /// Active domain of the branch.
    pub domain: String,
    /// Structured TeX domain fragments.
    pub domain_spans: Vec<TextSpan>,
    /// Verification confidence carried by the branch.
    pub confidence: Confidence,
    /// Localized verification status label.
    pub confidence_label: String,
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
    /// Whether the step transforms or concludes.
    pub kind: StepKind,
    /// Localized title fragments.
    pub title_spans: Vec<TextSpan>,
    /// Localized summary fragments shown while collapsed.
    pub summary_spans: Vec<TextSpan>,
    /// Display tree before the rewrite.
    pub before_display: Option<DisplayNode>,
    /// Display tree after the rewrite.
    pub after_display: Option<DisplayNode>,
    /// Rule id used to look the theory card up in the shared map.
    pub why_id: Option<String>,
    /// Structured detail attached to the step.
    pub detail: Option<StepDetailCard>,
    /// Rendered nested verified sub-steps.
    pub substeps: Vec<StepCard>,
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
    /// Final answer fragments.
    pub answer_spans: Vec<TextSpan>,
    /// Active domain description.
    pub domain: String,
    /// Structured TeX domain fragments.
    pub domain_spans: Vec<TextSpan>,
    /// Whether the alternative passed its verification report.
    pub verified: bool,
    /// Verification confidence carried by the alternative.
    pub confidence: Confidence,
    /// Localized verification status label.
    pub confidence_label: String,
    /// Number of verified steps in the skeleton and its branches.
    pub verified_step_count: usize,
    /// Substeps rendered for this alternative.
    pub substep_count: usize,
    /// Verified parametric branches.
    pub branches: Vec<ConditionalBranchCard>,
    /// Structured property sections.
    pub structured_sections: Vec<PropertySection>,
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
    /// Final answer fragments.
    pub answer_spans: Vec<TextSpan>,
    /// Alternative methods, each independently verified.
    pub alternatives: Vec<AlternativeCard>,
    /// Active domain description.
    pub domain: String,
    /// Structured TeX domain fragments.
    pub domain_spans: Vec<TextSpan>,
    /// Whether the whole solution passed its verification report.
    pub verified: bool,
    /// Overall verification confidence of the solution.
    pub confidence: Confidence,
    /// Localized verification status label (never says "proved" for `Numeric`).
    pub confidence_label: String,
    /// Number of methods that could produce an alternative result.
    pub alternative_eligible_count: u32,
    /// Number of verified steps in the skeleton and its branches.
    pub verified_step_count: usize,
    /// Substeps rendered by the primary method.
    pub substep_count: usize,
    /// Verified parametric branches.
    pub branches: Vec<ConditionalBranchCard>,
    /// Structured property sections.
    pub structured_sections: Vec<PropertySection>,
    /// Deduplicated theory cards keyed by rule id.
    pub theory_cards: BTreeMap<String, TheoryCard>,
}
