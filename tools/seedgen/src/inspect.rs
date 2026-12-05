//! End-to-end execution, independent verification, and inspection report DTOs.

use std::time::Instant;

use math_core::{Confidence, MethodId, parse_protocol, solve, to_expr, verify};
use math_steps::{
    AlternativeCard, DidacticSolution, Locale, StepCard, render_solution, render_unsupported,
};
use serde::Serialize;

use crate::{GeneratedProblem, Tier};

const SLOW_THRESHOLD_US: u64 = 20_000;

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

/// Complete solve + verify + render result for one generated seed.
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
    pub step_count: usize,
    pub elapsed_us: u64,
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

impl InspectionReport {
    /// Returns true when the run hit an internal failure (`parse_error`, `verify_failed`, `render_error`).
    #[must_use]
    pub fn is_hard_error(&self) -> bool {
        matches!(
            self.status,
            "parse_error" | "verify_failed" | "render_error"
        )
    }
}

/// Parses, solves, independently verifies, and renders one `GeneratedProblem`.
#[must_use]
pub fn inspect_problem(problem: GeneratedProblem, locale: Locale) -> InspectionReport {
    if problem.tier == Tier::T7 {
        return pending_report(problem, locale);
    }
    let started = Instant::now();
    let parsed = parse_protocol(&problem.protocol).and_then(|node| to_expr(&node));
    let expr = match parsed {
        Ok(e) => e,
        Err(err) => {
            let us = started.elapsed().as_micros() as u64;
            return failed_report(
                problem,
                locale,
                "parse_error",
                us,
                None,
                format!("{err:?}"),
                vec!["parse-error"],
            );
        }
    };
    let opts = problem.opts.to_core_opts();
    let solved = solve(&expr, &opts);
    let elapsed_us = started.elapsed().as_micros() as u64;
    match solved {
        Ok(solution) => build_solved_report(problem, &solution, locale, elapsed_us),
        Err(unsupported) => {
            let localized = render_unsupported(&unsupported, locale);
            let mut flags = vec!["unsupported"];
            if elapsed_us >= SLOW_THRESHOLD_US {
                flags.push("slow");
            }
            failed_report(
                problem,
                locale,
                "unsupported",
                elapsed_us,
                Some(localized),
                format!("{unsupported:?}"),
                flags,
            )
        }
    }
}

fn build_solved_report(
    problem: GeneratedProblem,
    solution: &math_core::Solution,
    locale: Locale,
    elapsed_us: u64,
) -> InspectionReport {
    let verify_passed = verify(solution).passed();
    let didactic = match render_solution(solution, locale) {
        Ok(card) => card,
        Err(err) => {
            return failed_report(
                problem,
                locale,
                "render_error",
                elapsed_us,
                None,
                err.to_string(),
                vec!["render-error"],
            );
        }
    };
    let mut flags = Vec::new();
    if !verify_passed {
        flags.push("verify-failed");
    }
    if didactic.confidence == Confidence::Numeric {
        flags.push("numeric-only");
    }
    if didactic.steps.len() <= 1 {
        flags.push("few-steps");
    }
    if elapsed_us >= SLOW_THRESHOLD_US {
        flags.push("slow");
    }
    from_didactic(problem, locale, didactic, verify_passed, elapsed_us, flags)
}

fn from_didactic(
    problem: GeneratedProblem,
    locale: Locale,
    card: DidacticSolution,
    verify_passed: bool,
    elapsed_us: u64,
    interesting_flags: Vec<&'static str>,
) -> InspectionReport {
    InspectionReport {
        locale: locale_slug(locale),
        problem,
        status: if verify_passed { "ok" } else { "verify_failed" },
        method: Some(method_slug(card.method_id)),
        method_label: Some(card.method_label),
        confidence: Some(conf_slug(card.confidence)),
        confidence_label: Some(card.confidence_label),
        verify_passed,
        step_count: card.steps.len(),
        elapsed_us,
        answer: Some(card.answer),
        domain: (!card.domain.is_empty()).then_some(card.domain),
        steps: card.steps.iter().map(step_to_json).collect(),
        alternatives: card.alternatives.iter().map(alt_to_json).collect(),
        error_localized: None,
        error_raw: None,
        interesting_flags,
    }
}

fn pending_report(problem: GeneratedProblem, locale: Locale) -> InspectionReport {
    let msg = match locale {
        Locale::Ru => {
            "Уровень T7 (100_000_000..=999_999_999) зарезервирован для Milestone 4 (ряды, матрицы, комплексные числа, ОДУ), чтобы сиды 0..=99_999_999 никогда не сдвигались."
        }
        Locale::En => {
            "Tier T7 (100_000_000..=999_999_999) is reserved for Milestone 4 (series, matrices, complex numbers, ODEs) so seeds 0..=99_999_999 never shift."
        }
        _ => "Tier T7 is reserved for Milestone 4.",
    };
    failed_report(
        problem,
        locale,
        "m4_pending",
        0,
        Some(msg.to_owned()),
        "M4Pending".to_owned(),
        vec!["m4-pending"],
    )
}

fn failed_report(
    problem: GeneratedProblem,
    locale: Locale,
    status: &'static str,
    elapsed_us: u64,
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
        step_count: 0,
        elapsed_us,
        answer: None,
        domain: None,
        steps: Vec::new(),
        alternatives: Vec::new(),
        error_localized,
        error_raw: Some(error_raw),
        interesting_flags,
    }
}

fn step_to_json(step: &StepCard) -> StepJson {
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

fn alt_to_json(alt: &AlternativeCard) -> AlternativeJson {
    AlternativeJson {
        method: method_slug(alt.method_id),
        method_label: alt.method_label.clone(),
        steps: alt.steps.iter().map(step_to_json).collect(),
        answer: alt.answer.clone(),
    }
}

fn conf_slug(c: Confidence) -> &'static str {
    match c {
        Confidence::Proved => "proved",
        Confidence::Numeric => "numeric",
        _ => "unknown",
    }
}

fn locale_slug(locale: Locale) -> &'static str {
    match locale {
        Locale::Ru => "ru",
        Locale::En => "en",
        _ => "unknown",
    }
}

/// Canonical snake_case method slug matching `math-core --json` and `math-ffi`.
#[must_use]
pub fn method_slug(method: MethodId) -> &'static str {
    match method {
        MethodId::ArithmeticStandard => "arithmetic_standard",
        MethodId::LinearStandard => "linear_standard",
        MethodId::QuadraticFormula => "quadratic_formula",
        MethodId::QuadraticFactoring => "quadratic_factoring",
        MethodId::PolyStandard => "poly_standard",
        MethodId::PolyFactoring => "poly_factoring",
        MethodId::RationalStandard => "rational_standard",
        MethodId::PowersLogsStandard => "powers_logs_standard",
        MethodId::HigherPolyRationalRoots => "higher_poly_rational_roots",
        MethodId::RationalEqStandard => "rational_eq_standard",
        MethodId::RadicalEqIsolateSquare => "radical_eq_isolate_square",
        MethodId::ExponentialEqStandard => "exponential_eq_standard",
        MethodId::LogarithmicEqStandard => "logarithmic_eq_standard",
        MethodId::AbsoluteEqSplit => "absolute_eq_split",
        MethodId::ParametricStandard => "parametric_standard",
        MethodId::InequalityLinear => "inequality_linear",
        MethodId::InequalitySignChart => "inequality_sign_chart",
        MethodId::InequalityAbsSplit => "inequality_abs_split",
        MethodId::InequalityTranscendental => "inequality_transcendental",
        MethodId::InequalityParametric => "inequality_parametric",
        MethodId::SystemGaussian => "system_gaussian",
        MethodId::SystemSubstitution => "system_substitution",
        MethodId::SystemElimination => "system_elimination",
        MethodId::SystemCramer => "system_cramer",
        MethodId::SystemMatrixInverse => "system_matrix_inverse",
        MethodId::SystemParametric => "system_parametric",
        MethodId::TrigStandard => "trig_standard",
        MethodId::DerivStandard => "deriv_standard",
        MethodId::DerivHigherOrder => "deriv_higher_order",
        MethodId::LimitDirect => "limit_direct",
        MethodId::LimitAlgebraic => "limit_algebraic",
        MethodId::LimitLHopital => "limit_lhopital",
        MethodId::LimitTaylor => "limit_taylor",
        MethodId::IntegralTable => "integral_table",
        MethodId::IntegralSubstitution => "integral_substitution",
        MethodId::IntegralByParts => "integral_by_parts",
        MethodId::IntegralPartialFractions => "integral_partial_fractions",
        MethodId::IntegralDefinite => "integral_definite",
        MethodId::IntegralImproper => "integral_improper",
        MethodId::AreaSplitZeros => "area_split_zeros",
        _ => "unknown",
    }
}
