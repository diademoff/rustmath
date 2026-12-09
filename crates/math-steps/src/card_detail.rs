//! Rendered detail cards mirroring the frozen FFI detail payloads.

use math_core::Confidence;
use math_core::display_ast::{DisplayNode, EndpointDto};

use crate::StepCard;

/// Connector between the items of a case split.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BranchConnectorCard {
    /// Logical disjunction.
    Or,
    /// Logical conjunction.
    And,
}

/// Verdict of one candidate-root check.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RootVerdictCard {
    /// The candidate satisfies the equation and active domain.
    Valid,
    /// Substitution did not satisfy the original equation.
    ExtraneousMismatch,
    /// The candidate violated an active domain constraint.
    DomainViolation,
}

/// Sign of a test point on a sign chart.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SignValueCard {
    /// Positive on the interval.
    Pos,
    /// Negative on the interval.
    Neg,
    /// Undefined on the interval.
    Undefined,
}

/// One rendered line of an inline calculation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CalcLineCard {
    /// Left-hand side.
    pub lhs: Option<DisplayNode>,
    /// Explicit calculus or determinant formula.
    pub formula: Option<DisplayNode>,
    /// Chained intermediate forms.
    pub chain: Vec<DisplayNode>,
    /// Localized indeterminate-form label.
    pub indeterminate: Option<String>,
    /// Presentation display tree for the indeterminate form, when applicable.
    pub indeterminate_display: Option<DisplayNode>,
    /// Verification confidence of the line.
    pub confidence: Confidence,
    /// Localized verification status label.
    pub confidence_label: String,
}

/// One rendered domain guard with its simplified forms.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DomainGuardItemCard {
    /// Required guard.
    pub constraint: DisplayNode,
    /// Equivalent simplified conditions.
    pub simplified: Vec<DisplayNode>,
}

/// One rendered candidate-root verification result.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RootCheckItemCard {
    /// Candidate value tested.
    pub candidate: DisplayNode,
    /// Left-hand side evaluated at the candidate.
    pub lhs_eval: Option<DisplayNode>,
    /// Right-hand side evaluated at the candidate.
    pub rhs_eval: Option<DisplayNode>,
    /// Violated domain guard, when any.
    pub violated_guard: Option<DisplayNode>,
    /// Verification verdict.
    pub verdict: RootVerdictCard,
}

/// One rendered critical point of a sign chart.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CriticalPointCard {
    /// Exact coordinate.
    pub value: DisplayNode,
    /// Whether the point is a pole.
    pub is_pole: bool,
    /// Whether the point belongs to the solution set.
    pub included: bool,
    /// Positive multiplicity.
    pub multiplicity: u8,
}

/// One rendered constant-sign interval.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SignIntervalCard {
    /// Lower endpoint.
    pub lower: EndpointDto,
    /// Upper endpoint.
    pub upper: EndpointDto,
    /// Sample point used to evaluate the sign.
    pub test_point: Option<DisplayNode>,
    /// Value evaluated at the sample point.
    pub test_value: Option<DisplayNode>,
    /// Sign on this interval.
    pub sign: SignValueCard,
    /// Whether the interval belongs to the solution set.
    pub selected: bool,
}

/// Rendered sign chart over one variable.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SignChartCard {
    /// Chart variable.
    pub var: String,
    /// Critical points in ascending order.
    pub points: Vec<CriticalPointCard>,
    /// Constant-sign intervals.
    pub intervals: Vec<SignIntervalCard>,
}

/// One rendered independently verified sub-proof.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SubProofCard {
    /// Sub-problem display tree.
    pub problem_display: DisplayNode,
    /// Method identifier.
    pub method_id: String,
    /// Localized method label.
    pub method_label: String,
    /// Rendered verified steps.
    pub steps: Vec<StepCard>,
    /// Final answer fragments.
    pub answer_spans: Vec<crate::TextSpan>,
    /// Active domain description.
    pub domain: String,
    /// Structured TeX domain fragments.
    pub domain_spans: Vec<crate::TextSpan>,
    /// Verification confidence.
    pub confidence: Confidence,
    /// Localized verification status label.
    pub confidence_label: String,
}

/// One rendered item of a case split.
// The wire shape is frozen; boxing the sub-proof would change the public API.
#[allow(clippy::large_enum_variant)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CaseItemCard {
    /// Non-parametric branch with an optional guard.
    Branch {
        /// Optional branch guard.
        guard: Option<DisplayNode>,
        /// Verified sub-proof of the branch.
        subproof: SubProofCard,
    },
    /// Parametric decision-tree node grouping nested branches.
    Group {
        /// Localized group guard fragments.
        guard: Vec<crate::TextSpan>,
        /// Nested items.
        children: Vec<CaseItemCard>,
    },
    /// Leaf referencing a conditional answer branch.
    ConditionalLeaf {
        /// Zero-based index of the referenced branch.
        branch_index: usize,
    },
}

/// Structured rendered detail attached to one step.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum StepDetailCard {
    /// Inline calculation lines.
    Calculations {
        /// Calculation lines in presentation order.
        lines: Vec<CalcLineCard>,
    },
    /// Domain guards collected for the step.
    DomainGuards {
        /// Guard items.
        items: Vec<DomainGuardItemCard>,
    },
    /// Nested verified sub-proof.
    SubProof {
        /// The sub-proof payload.
        proof: SubProofCard,
    },
    /// Case split.
    CaseSplit {
        /// Connector between the items.
        connector: BranchConnectorCard,
        /// Split items.
        items: Vec<CaseItemCard>,
    },
    /// Candidate-root checks.
    RootChecks {
        /// Check results.
        checks: Vec<RootCheckItemCard>,
    },
    /// One-dimensional sign chart.
    SignChart {
        /// The chart payload.
        chart: SignChartCard,
    },
}
