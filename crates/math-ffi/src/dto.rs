//! Flat, `flutter_rust_bridge`-friendly data transfer objects.
//!
//! Every type here is owned (plain `String`, `Vec`, `bool`, simple enums) and
//! carries no lifetimes, generic parameters or internal solver AST types.

use std::collections::BTreeMap;

use serde::{Deserialize, Serialize};

use crate::dto_detail::{ActionHintDto, ConditionalBranchDto, PropertySectionDto, StepDetailDto};
use crate::dto_display::{DisplayNode, TextSpanDto};
use crate::dto_plot::PlotDataDto;

/// Output locale requested by the caller.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum LocaleDto {
    /// English.
    #[default]
    En,
    /// Russian.
    Ru,
}

/// Stable machine-readable error category.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum ErrorCodeDto {
    /// The protocol input or the request JSON could not be parsed.
    #[default]
    ParseError,
    /// The problem belongs to a later milestone.
    OutOfScope,
    /// Additional assumptions (for example a target variable) are required.
    NeedsAssumption,
    /// The solver exhausted its step budget.
    StepLimitExceeded,
    /// The solver produced a result that verification rejected.
    VerificationFailed,
    /// Didactic rendering failed.
    InternalRenderError,
}

/// Input of one solve call.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(default)]
pub struct SolveRequest {
    /// Keyboard-protocol input, for example `{2x+3=7}`.
    pub protocol_input: String,
    /// Target variable, for example `x`.
    pub target_var: Option<String>,
    /// Explicit system unknowns, for example `["x", "y"]`.
    #[serde(default)]
    pub system_vars: Option<Vec<String>>,
    /// Forced method identifier, for example `quadratic_formula`.
    pub method: Option<String>,
    /// Requested output locale.
    pub locale: LocaleDto,
    /// Compute geometric area under the curve (`∫ |f| dx`) for definite integrals.
    #[serde(default)]
    pub area_mode: bool,
    /// Explicit derivative order (`0..=6`) to differentiate the input expression.
    #[serde(default)]
    pub deriv_order: Option<u8>,
    /// Enable complex arithmetic for M4 complex roots and eigenproblems.
    #[serde(default)]
    pub allow_complex: bool,
    /// Dedicated M4 analysis pipeline (`"conic"`, `"function"`, `"polar"`).
    #[serde(default)]
    pub analysis_mode: Option<String>,
    /// Request an answer-only preview without rendered steps or alternatives.
    #[serde(default)]
    pub preview_only: bool,
    /// Render improper rational answers as mixed numbers.
    #[serde(default)]
    pub mixed_answers: bool,
}

/// Localized "Why?" theory card attached to one step.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct TheoryCardDto {
    /// Rule that the card explains.
    pub rule_id: String,
    /// Generic formula of the rule (placeholders already substituted).
    pub formula: String,
    /// Localized explanation prose.
    pub explanation: String,
    /// Localized explanation prose interleaved with 2D TeX math spans.
    #[serde(default)]
    pub explanation_spans: Vec<TextSpanDto>,
    /// Human-readable expression before the rewrite.
    pub example_before: String,
    /// Human-readable expression after the rewrite.
    pub example_after: String,
    #[serde(default)]
    pub formula_spans: Vec<TextSpanDto>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub example_before_display: Option<DisplayNode>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub example_after_display: Option<DisplayNode>,
    #[serde(default)]
    pub example_after_spans: Vec<TextSpanDto>,
}

/// One rendered, verified step.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct StepCardDto {
    /// Zero-based step index.
    pub index: u32,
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
    /// Verification confidence label (`proved`, `numeric`).
    pub confidence: String,
    /// Localized verification status label (never says "proved" for `numeric`).
    #[serde(default)]
    pub confidence_label: String,
    /// Theory card behind the rule, when the embedded catalog has one.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub why: Option<TheoryCardDto>,
    #[serde(default)]
    pub kind: String,
    #[serde(default)]
    pub title_spans: Vec<TextSpanDto>,
    #[serde(default)]
    pub summary_spans: Vec<TextSpanDto>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub before_display: Option<DisplayNode>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub after_display: Option<DisplayNode>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub editor_protocol: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub detail: Option<StepDetailDto>,
    #[serde(default)]
    pub substeps: Vec<StepCardDto>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub why_id: Option<String>,
}

/// One rendered alternative method.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct AlternativeDto {
    /// Method identifier.
    pub method_id: String,
    /// Localized method label.
    pub method_label: String,
    /// Rendered steps of this method.
    pub steps: Vec<StepCardDto>,
    /// Localized final answer.
    pub answer: String,
    /// Alternative numeric or mixed-number forms of `answer`.
    #[serde(default)]
    pub alternative_forms: Vec<String>,
    /// TeX span representations corresponding to `alternative_forms`.
    #[serde(default)]
    pub alternative_form_spans: Vec<Vec<TextSpanDto>>,
    #[serde(default)]
    pub answer_spans: Vec<TextSpanDto>,
    #[serde(default)]
    pub domain: String,
    #[serde(default)]
    pub domain_spans: Vec<TextSpanDto>,
    #[serde(default)]
    pub verified: bool,
    #[serde(default)]
    pub confidence: String,
    #[serde(default)]
    pub confidence_label: String,
    #[serde(default)]
    pub verified_step_count: u32,
    #[serde(default)]
    pub substep_count: u32,
    #[serde(default)]
    pub branches: Vec<ConditionalBranchDto>,
    #[serde(default)]
    pub structured_sections: Vec<PropertySectionDto>,
}

/// Compact result of the independent verifier.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct VerifySummaryDto {
    /// Whether every step and cross-step check passed.
    pub passed: bool,
    /// Number of verified steps in the report.
    pub step_count: u32,
    /// `proved`, `numeric` or `none`.
    pub overall_confidence: String,
    /// Localized verification status label (never says "proved" for `numeric`).
    #[serde(default)]
    pub confidence_label: String,
}

/// Structured error payload.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct SolveErrorDto {
    /// Machine-readable category.
    pub code: ErrorCodeDto,
    /// Localized human-readable message.
    pub message: String,
    /// Diagnostic detail (never localized).
    pub detail: String,
}

/// Output of one solve call.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct SolveResponse {
    /// Whether a verified solution was produced.
    pub ok: bool,
    /// Canonical problem text.
    pub problem: String,
    /// Primary method identifier.
    pub method_id: String,
    /// Localized primary method label.
    pub method_label: String,
    /// Localized final answer.
    pub answer: String,
    /// Alternative numeric or mixed-number forms of `answer`.
    #[serde(default)]
    pub alternative_forms: Vec<String>,
    /// TeX span representations corresponding to `alternative_forms`.
    #[serde(default)]
    pub alternative_form_spans: Vec<Vec<TextSpanDto>>,
    /// Localized active domain.
    pub domain: String,
    /// Structured TeX domain fragments.
    #[serde(default)]
    pub domain_spans: Vec<TextSpanDto>,
    /// Rendered primary steps.
    pub steps: Vec<StepCardDto>,
    /// Additional verified methods.
    pub alternatives: Vec<AlternativeDto>,
    /// Verifier summary.
    pub verify: VerifySummaryDto,
    /// Error payload when `ok` is false.
    pub error: Option<SolveErrorDto>,
    #[serde(default)]
    pub answer_spans: Vec<TextSpanDto>,
    #[serde(default)]
    pub verified: bool,
    #[serde(default)]
    pub confidence: String,
    #[serde(default)]
    pub confidence_label: String,
    #[serde(default)]
    pub verified_step_count: u32,
    #[serde(default)]
    pub substep_count: u32,
    #[serde(default)]
    pub branches: Vec<ConditionalBranchDto>,
    #[serde(default)]
    pub structured_sections: Vec<PropertySectionDto>,
    #[serde(default)]
    pub is_preview: bool,
    #[serde(default)]
    pub alternative_eligible_count: u32,
    #[serde(default)]
    pub available_actions: Vec<ActionHintDto>,
    #[serde(default)]
    pub theory_cards: BTreeMap<String, TheoryCardDto>,
    /// Original keyboard-protocol input, echoed so the UI can reopen it in the editor.
    #[serde(default)]
    pub editor_protocol: String,
    /// Optional 2D geometric plot data (functions, conics, definite areas, Argand plane).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub plot: Option<PlotDataDto>,
}

/// Output of one parse call.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct ParseResponse {
    /// Whether the input parsed and converted to the solver IR.
    pub ok: bool,
    /// Presentation-tree rendering of the parsed node.
    pub canonical_display: Option<String>,
    /// Uppercase wire node kind, for example `EQUALS`.
    pub node_kind: Option<String>,
    /// Whether the converted expression contains an unsupported opaque node.
    pub contains_opaque: bool,
    /// Error payload when `ok` is false.
    pub error: Option<SolveErrorDto>,
}
