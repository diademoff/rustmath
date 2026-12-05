//! Serializable inspection report DTOs for `seedgen --json` and coverage audits.

use std::collections::BTreeSet;

use math_core::{Confidence, MethodId};
use math_steps::{AlternativeCard, Locale, StepCard};
use serde::Serialize;

use crate::oracle_check::OracleMismatch;
use crate::types::{GeneratedProblem, MeasuredComplexity};

/// Serializable single-step record for `--json` output.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct StepJson {
    pub index: usize,
    pub rule_id: String,
    pub explain_key: String,
    pub text: String,
    pub before: String,
    pub after: String,
    pub verified: bool,
    pub confidence: &'static str,
    pub confidence_label: String,
}

/// Serializable alternative-method record for `--json` output.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct AlternativeJson {
    pub method: &'static str,
    pub method_label: String,
    pub steps: Vec<StepJson>,
    pub answer: String,
}

/// Complete solve + verify + independent oracle + render result for one case.
#[derive(Clone, Debug, Serialize)]
pub struct InspectionReport {
    pub locale: &'static str,
    pub problem: GeneratedProblem,
    pub status: &'static str,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub method: Option<&'static str>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub method_label: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub confidence: Option<&'static str>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub confidence_label: Option<String>,
    pub verify_passed: bool,
    pub oracle_passed: bool,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub oracle_mismatch: Option<OracleMismatch>,
    pub step_count: usize,
    pub elapsed_us: u64,
    pub complexity: MeasuredComplexity,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub answer: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub domain: Option<String>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub steps: Vec<StepJson>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub alternatives: Vec<AlternativeJson>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub error_localized: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub error_raw: Option<String>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub interesting_flags: Vec<&'static str>,
}

/// Full execution bundle including observed methods and fired rules for coverage audits.
#[derive(Clone, Debug)]
pub struct AuditOutcome {
    pub report: InspectionReport,
    pub methods: Vec<MethodId>,
    pub rules: BTreeSet<String>,
}

impl InspectionReport {
    /// Returns true when the run failed parsing, verification, rendering, or the oracle.
    #[must_use]
    pub fn is_hard_error(&self) -> bool {
        !self.oracle_passed
            || matches!(
                self.status,
                "parse_error" | "verify_failed" | "render_error" | "oracle_failed"
            )
    }
}

pub(crate) fn step_to_json(step: &StepCard) -> StepJson {
    StepJson {
        index: step.index,
        rule_id: step.rule_id.clone(),
        explain_key: step.explain_key.clone(),
        text: step.text.clone(),
        before: step.before.clone(),
        after: step.after.clone(),
        verified: step.verified,
        confidence: conf_slug(step.confidence),
        confidence_label: step.confidence_label.clone(),
    }
}

pub(crate) fn alt_to_json(alt: &AlternativeCard) -> AlternativeJson {
    AlternativeJson {
        method: alt.method_id.as_str(),
        method_label: alt.method_label.clone(),
        steps: alt.steps.iter().map(step_to_json).collect(),
        answer: alt.answer.clone(),
    }
}

pub(crate) fn conf_slug(c: Confidence) -> &'static str {
    match c {
        Confidence::Proved => "proved",
        Confidence::Numeric => "numeric",
        _ => "unknown",
    }
}

pub(crate) fn locale_slug(locale: Locale) -> &'static str {
    match locale {
        Locale::Ru => "ru",
        Locale::En => "en",
        _ => "unknown",
    }
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn failed_report(
    problem: GeneratedProblem,
    locale: Locale,
    status: &'static str,
    complexity: MeasuredComplexity,
    oracle_passed: bool,
    oracle_mismatch: Option<OracleMismatch>,
    error_localized: Option<String>,
    error_raw: String,
    interesting_flags: Vec<&'static str>,
) -> InspectionReport {
    InspectionReport {
        locale: locale_slug(locale),
        problem,
        status,
        method: None,
        method_label: None,
        confidence: None,
        confidence_label: None,
        verify_passed: false,
        oracle_passed,
        oracle_mismatch,
        step_count: 0,
        elapsed_us: complexity.elapsed_us,
        complexity,
        answer: None,
        domain: None,
        steps: Vec::new(),
        alternatives: Vec::new(),
        error_localized,
        error_raw: Some(error_raw),
        interesting_flags,
    }
}
