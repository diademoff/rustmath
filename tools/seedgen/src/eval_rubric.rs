//! Five-axis step-first evaluator for one real-world case.
use crate::eval_corpus::{build_opts, check_spans, check_text, check_theory, parse_problem};
use crate::eval_schema::{CaseStatus, MethodStepRubric, RealWorldCase, StageVersion};
use math_core::ast::{Confidence, Solution, Step, StepKind};
use math_core::display_ast::expr_to_display;
use math_core::{Report, Unsupported, solve_with_report};
use math_steps::{
    DidacticSolution, Locale, StepCard, render_preview_with_report, render_solution_with_report,
};
use std::collections::BTreeSet;
/// Final three-way verdict of one case.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Verdict {
    ActivePass,
    ActiveFail,
    XfailOk,
    XfailUnexpectedPass,
    XfailStageOverdue,
    OosOk,
    OosFail,
}
impl Verdict {
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::ActivePass => "active_pass",
            Self::ActiveFail => "active_fail",
            Self::XfailOk => "xfail_ok",
            Self::XfailUnexpectedPass => "xfail_unexpected_pass",
            Self::XfailStageOverdue => "xfail_stage_overdue",
            Self::OosOk => "oos_ok",
            Self::OosFail => "oos_fail",
        }
    }
}

/// Evaluated result of one case.
#[derive(Clone, Debug)]
pub struct CaseOutcome {
    pub id: String,
    pub subtopic_id: String,
    pub status: CaseStatus,
    pub target_stage: StageVersion,
    pub verdict: Verdict,
    pub failures: Vec<String>,
    pub multi_method: bool,
}
impl CaseOutcome {
    #[must_use]
    pub fn is_hard_failure(&self) -> bool {
        matches!(
            self.verdict,
            Verdict::ActiveFail
                | Verdict::XfailUnexpectedPass
                | Verdict::XfailStageOverdue
                | Verdict::OosFail
        )
    }
}
#[must_use]
pub fn evaluate_case(case: &RealWorldCase, stage: Option<&StageVersion>) -> CaseOutcome {
    let (verdict, failures) = match case.status {
        CaseStatus::OutOfScope => evaluate_oos(case),
        CaseStatus::Active => evaluate_active(case),
        CaseStatus::Xfail => evaluate_xfail(case, stage),
    };
    CaseOutcome {
        id: case.id.clone(),
        subtopic_id: case.subtopic_id.clone(),
        status: case.status,
        target_stage: case.target_stage,
        verdict,
        failures,
        multi_method: !case.required_alternatives.is_empty()
            || !case.primary_methods.is_empty()
            || !case.method_rubrics.is_empty(),
    }
}
fn evaluate_active(case: &RealWorldCase) -> (Verdict, Vec<String>) {
    match evaluate_axes(case) {
        Ok(failures) if failures.is_empty() => (Verdict::ActivePass, failures),
        Ok(failures) => (Verdict::ActiveFail, failures),
        Err(failure) => (Verdict::ActiveFail, vec![failure]),
    }
}
fn evaluate_xfail(case: &RealWorldCase, stage: Option<&StageVersion>) -> (Verdict, Vec<String>) {
    let failures = match evaluate_axes(case) {
        Ok(failures) if failures.is_empty() => {
            return (
                Verdict::XfailUnexpectedPass,
                vec!["unexpected_pass: promote to active!".to_owned()],
            );
        }
        Ok(failures) => failures,
        Err(failure) => vec![failure],
    };
    if stage.is_some_and(|stage| case.target_stage <= *stage) {
        (Verdict::XfailStageOverdue, failures)
    } else {
        (Verdict::XfailOk, failures)
    }
}
fn evaluate_oos(case: &RealWorldCase) -> (Verdict, Vec<String>) {
    let problem = match parse_problem(case) {
        Ok(problem) => problem,
        Err(failure) => return oos_parse(case, failure),
    };
    let opts = match build_opts(case) {
        Ok(opts) => opts,
        Err(failure) => return oos_parse(case, failure),
    };
    match solve_with_report(&problem, &opts) {
        Err(error @ (Unsupported::OutOfScope(_) | Unsupported::NeedsAssumption { .. })) => {
            (Verdict::OosOk, vec![format!("out_of_scope: {error:?}")])
        }
        Err(other) => (
            Verdict::OosFail,
            vec![format!("unexpected_oos_error: {other:?}")],
        ),
        Ok(_) => (Verdict::OosFail, vec!["unexpected_oos_solve".to_owned()]),
    }
}
fn oos_parse(case: &RealWorldCase, failure: String) -> (Verdict, Vec<String>) {
    if case.expected_reject.as_deref() == Some("parse_error") {
        (Verdict::OosOk, vec![format!("expected_reject: {failure}")])
    } else {
        (Verdict::OosFail, vec![failure])
    }
}
fn evaluate_axes(case: &RealWorldCase) -> Result<Vec<String>, String> {
    let (solution, report) = solve_with_report(&parse_problem(case)?, &build_opts(case)?)
        .map_err(|error| format!("solve: {error:?}"))?;
    let ru = render_solution_with_report(&solution, &report, Locale::Ru)
        .map_err(|error| format!("render ru: {error}"))?;
    let en = render_solution_with_report(&solution, &report, Locale::En)
        .map_err(|error| format!("render en: {error}"))?;
    let mut failures = Vec::new();
    axis_answer(case, &solution, &report, &en, &mut failures);
    axis_steps(case, &solution, &ru, &en, &mut failures);
    axis_witnesses(case, &solution, &mut failures);
    axis_readability(Locale::Ru, &ru, &mut failures);
    axis_readability(Locale::En, &en, &mut failures);
    Ok(failures)
}
fn axis_answer(
    case: &RealWorldCase,
    solution: &Solution,
    report: &Report,
    full: &DidacticSolution,
    failures: &mut Vec<String>,
) {
    if !report.passed() {
        failures.push("axis1: verification report failed".to_owned());
    }
    if report.overall_confidence() != Some(solution.confidence) {
        failures.push("axis1: report confidence mismatch".to_owned());
    }
    for (index, alt) in report.alternative_reports.iter().enumerate() {
        if !alt.passed() {
            failures.push(format!("axis1: alternative {index} failed verification"));
        }
    }
    if case.preview_only {
        match render_preview_with_report(solution, report, Locale::En) {
            Err(error) => failures.push(format!("axis1: preview render failed: {error}")),
            Ok(preview)
                if preview.answer != full.answer
                    || preview.method_id != full.method_id
                    || preview.confidence != full.confidence
                    || preview.alternative_eligible_count
                        != solution.alternative_eligible_count =>
            {
                failures.push("axis1: preview does not match full render".to_owned());
            }
            Ok(_) => {}
        }
    }
}
fn axis_steps(
    case: &RealWorldCase,
    solution: &Solution,
    ru: &DidacticSolution,
    en: &DidacticSolution,
    failures: &mut Vec<String>,
) {
    let count = solution.steps.len();
    if count < case.rubric.min_steps || count > case.rubric.max_steps {
        failures.push(format!(
            "axis2: primary step count {count} outside {}..={}",
            case.rubric.min_steps, case.rubric.max_steps
        ));
    }
    check_noops("primary", &solution.steps, failures);
    for alt in &solution.alternatives {
        check_noops(alt.method.as_str(), &alt.steps, failures);
    }
    check_conclusions("ru", ru, failures);
    check_conclusions("en", en, failures);
}
fn check_noops(label: &str, steps: &[Step], failures: &mut Vec<String>) {
    for (index, step) in steps.iter().enumerate() {
        if step.kind != StepKind::Transform {
            continue;
        }
        if step.before == step.after {
            failures.push(format!("axis2: {label} step {index} is a transform no-op"));
        } else if expr_to_display(&step.before) == expr_to_display(&step.after) {
            failures.push(format!("axis2: {label} step {index} is a visual no-op"));
        }
    }
}
fn check_conclusions(locale: &str, card: &DidacticSolution, failures: &mut Vec<String>) {
    check_cards(locale, &card.steps, failures);
    for alt in &card.alternatives {
        check_cards(locale, &alt.steps, failures);
    }
}
fn check_cards(locale: &str, steps: &[StepCard], failures: &mut Vec<String>) {
    for step in steps {
        if step.kind == StepKind::Conclusion && step.summary_spans.is_empty() {
            failures.push(format!(
                "axis2: {locale} conclusion step {} has no summary spans",
                step.index
            ));
        }
    }
}
fn axis_witnesses(case: &RealWorldCase, solution: &Solution, failures: &mut Vec<String>) {
    if !case.primary_methods.is_empty()
        && !case
            .primary_methods
            .iter()
            .any(|name| name == solution.method.as_str())
    {
        failures.push(format!(
            "axis3: primary method '{}' not in {:?}",
            solution.method.as_str(),
            case.primary_methods
        ));
    }
    let alt_methods: BTreeSet<&str> = solution
        .alternatives
        .iter()
        .map(|alt| alt.method.as_str())
        .collect();
    for name in &case.required_alternatives {
        if !alt_methods.contains(name.as_str()) {
            failures.push(format!("axis3: required alternative '{name}' missing"));
        }
    }
    for (name, rubric) in &case.method_rubrics {
        check_method_rubric(name, rubric, solution, failures);
    }
    for selector in &case.rubric.required_details {
        failures.push(format!("axis3: detail '{}' unmet", selector.as_str()));
    }
    for selector in &case.rubric.required_obligations {
        failures.push(format!("axis3: obligation '{}' unmet", selector.as_str()));
    }
}
fn check_method_rubric(
    name: &str,
    rubric: &MethodStepRubric,
    solution: &Solution,
    failures: &mut Vec<String>,
) {
    let target = if solution.method.as_str() == name {
        Some((solution.steps.len(), solution.confidence))
    } else {
        solution
            .alternatives
            .iter()
            .find(|alt| alt.method.as_str() == name)
            .map(|alt| (alt.steps.len(), alt.confidence))
    };
    let Some((count, confidence)) = target else {
        failures.push(format!("axis3: method rubric target '{name}' missing"));
        return;
    };
    if count < rubric.min_steps || count > rubric.max_steps {
        failures.push(format!(
            "axis3: method '{name}' step count {count} outside {}..={}",
            rubric.min_steps, rubric.max_steps
        ));
    }
    if confidence_rank(confidence) < rubric.min_confidence.rank() {
        failures.push(format!(
            "axis3: method '{name}' confidence below {:?}",
            rubric.min_confidence
        ));
    }
    for selector in &rubric.required_details {
        failures.push(format!(
            "axis3: method '{name}' detail '{}' unmet",
            selector.as_str()
        ));
    }
    for selector in &rubric.required_obligations {
        failures.push(format!(
            "axis3: method '{name}' obligation '{}' unmet",
            selector.as_str()
        ));
    }
}
fn confidence_rank(confidence: Confidence) -> u8 {
    match confidence {
        Confidence::Proved => 2,
        _ => 1,
    }
}
fn axis_readability(locale: Locale, card: &DidacticSolution, failures: &mut Vec<String>) {
    let label = if locale == Locale::Ru { "ru" } else { "en" };
    check_text(&card.answer, &format!("{label} answer"), failures);
    check_cards_readability(label, &card.steps, failures);
    for alt in &card.alternatives {
        check_text(&alt.answer, &format!("{label} alt answer"), failures);
        check_cards_readability(label, &alt.steps, failures);
    }
    for (key, theory) in &card.theory_cards {
        check_theory(locale, label, key, theory, failures);
    }
}
fn check_cards_readability(label: &str, steps: &[StepCard], failures: &mut Vec<String>) {
    for step in steps {
        check_text(
            &step.text,
            &format!("{label} step {}", step.index),
            failures,
        );
        check_spans(&step.title_spans, label, failures);
        check_spans(&step.summary_spans, label, failures);
        let rule_leaks = step.text.contains(&step.rule_id)
            || step
                .why_id
                .as_ref()
                .is_some_and(|id| step.text.contains(id));
        if rule_leaks {
            failures.push(format!(
                "axis4: {label} step {} leaks a rule id",
                step.index
            ));
        }
    }
}
