//! Frozen DTO v2 detail payloads.
//!
//! Every enum is internally tagged with `"k"`; every fieldless enum uses
//! `snake_case`. No struct declares a field named `k`, so tags never collide.

use serde::{Deserialize, Serialize};

use crate::dto::StepCardDto;
use crate::dto_display::{DisplayNode, EndpointDto, TextSpanDto};

/// Connector between the items of a case split.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum BranchConnectorDto {
    Or,
    And,
}

/// Verdict of one candidate-root check.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum RootVerdictDto {
    Valid,
    ExtraneousMismatch,
    DomainViolation,
}

/// Sign of a test point on the sign chart.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum SignValueDto {
    Pos,
    Neg,
    Undefined,
}

/// One line of an inline calculation.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct CalcLineDto {
    pub lhs: Option<DisplayNode>,
    pub formula: Option<DisplayNode>,
    pub chain: Vec<DisplayNode>,
    pub indeterminate: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub indeterminate_display: Option<DisplayNode>,
    pub confidence: String,
    pub confidence_label: String,
}

/// One domain guard with its simplified forms.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct DomainGuardItemDto {
    pub constraint: DisplayNode,
    pub simplified: Vec<DisplayNode>,
}

/// One candidate-root verification result.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct RootCheckItemDto {
    pub candidate: DisplayNode,
    pub lhs_eval: Option<DisplayNode>,
    pub rhs_eval: Option<DisplayNode>,
    pub violated_guard: Option<DisplayNode>,
    pub verdict: RootVerdictDto,
}

/// One critical point of a sign chart.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct CriticalPointDto {
    pub value: DisplayNode,
    pub is_pole: bool,
    pub included: bool,
    pub multiplicity: u8,
}

/// One constant-sign interval between critical points.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct SignIntervalDto {
    pub lower: EndpointDto,
    pub upper: EndpointDto,
    pub test_point: Option<DisplayNode>,
    pub test_value: Option<DisplayNode>,
    pub sign: SignValueDto,
    pub selected: bool,
}

/// Sign chart over one variable.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct SignChartDto {
    pub var: String,
    pub points: Vec<CriticalPointDto>,
    pub intervals: Vec<SignIntervalDto>,
}

/// One independently verified sub-proof.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct SubProofDto {
    pub problem_display: DisplayNode,
    pub method_id: String,
    pub method_label: String,
    pub steps: Vec<StepCardDto>,
    pub answer_spans: Vec<TextSpanDto>,
    pub domain: String,
    #[serde(default)]
    pub domain_spans: Vec<TextSpanDto>,
    pub confidence: String,
    pub confidence_label: String,
}

/// One item of a case split.
// The wire shape is frozen; boxing the sub-proof would change the public API.
#[allow(clippy::large_enum_variant)]
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "k", rename_all = "snake_case")]
pub enum CaseItemDto {
    Branch {
        /// Branch guard, when the branch is conditional.
        guard: Option<DisplayNode>,
        /// Verified sub-proof of the branch.
        subproof: SubProofDto,
    },
    Group {
        /// Localized group guard fragments.
        guard: Vec<TextSpanDto>,
        /// Nested items.
        children: Vec<CaseItemDto>,
    },
    ConditionalLeaf {
        /// Zero-based index of the referenced branch.
        branch_index: u32,
    },
}

/// Structured detail attached to one step.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "k", rename_all = "snake_case")]
pub enum StepDetailDto {
    Calculations {
        /// Calculation lines in presentation order.
        lines: Vec<CalcLineDto>,
    },
    DomainGuards {
        /// Guard items.
        items: Vec<DomainGuardItemDto>,
    },
    SubProof {
        /// The sub-proof payload.
        proof: SubProofDto,
    },
    CaseSplit {
        /// Connector between the items.
        connector: BranchConnectorDto,
        /// Split items.
        items: Vec<CaseItemDto>,
    },
    RootChecks {
        /// Check results.
        checks: Vec<RootCheckItemDto>,
    },
    SignChart {
        /// The chart payload.
        chart: SignChartDto,
    },
}

/// One verified parametric branch.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ConditionalBranchDto {
    pub condition_spans: Vec<TextSpanDto>,
    pub steps: Vec<StepCardDto>,
    pub answer_spans: Vec<TextSpanDto>,
    pub domain: String,
    #[serde(default)]
    pub domain_spans: Vec<TextSpanDto>,
    pub confidence: String,
    pub confidence_label: String,
}

/// One label/value row of a structured section.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct PropertyRowDto {
    pub label: String,
    pub value_spans: Vec<TextSpanDto>,
}

/// One structured card of answer properties.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct PropertySectionDto {
    pub id: String,
    pub title: String,
    pub rows: Vec<PropertyRowDto>,
}

/// Request patch applied when the caller activates an action hint.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct SolveModePatchDto {
    #[serde(default)]
    pub method: Option<String>,
    #[serde(default)]
    pub allow_complex: Option<bool>,
    #[serde(default)]
    pub analysis_mode: Option<String>,
    #[serde(default)]
    pub area_mode: Option<bool>,
    #[serde(default)]
    pub deriv_order: Option<u8>,
    #[serde(default)]
    pub clear_target_var: bool,
    #[serde(default)]
    pub clear_analysis_mode: bool,
    #[serde(default)]
    pub clear_method: bool,
}

/// One server-driven action the caller may take next.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ActionHintDto {
    pub id: String,
    pub label: String,
    pub active: bool,
    pub patch: SolveModePatchDto,
}
