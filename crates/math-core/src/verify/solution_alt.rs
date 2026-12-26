//! Independent verification of alternative solutions.

use super::obligations::VerificationContext;
use super::solution::{check_answer, implication_closure, validate_targets, verify_steps};
use super::{param_verify, system_verify};
use crate::ast::{
    AlternativeReport, AlternativeSolution, Answer, BranchReport, Confidence, Expr, StepReport,
    SymbolId, VerifyFailure,
};

pub(crate) fn verify_alternatives(
    problem: &Expr,
    target: Option<&SymbolId>,
    alternatives: &[AlternativeSolution],
) -> Vec<AlternativeReport> {
    alternatives
        .iter()
        .map(|alternative| verify_alternative(problem, target, alternative))
        .collect()
}

fn verify_alternative(
    problem: &Expr,
    target: Option<&SymbolId>,
    alternative: &AlternativeSolution,
) -> AlternativeReport {
    let target_var = alternative.target_vars.first().or(target);
    let context = VerificationContext::new(
        problem,
        target_var,
        &alternative.target_vars,
        &alternative.domain,
        Some(&alternative.answer),
    );
    let (step_reports, mut cross_step_failures) = verify_steps(&context, &alternative.steps);
    cross_step_failures.extend(super::param_proof::check(
        &context,
        alternative.method,
        alternative.confidence,
        &alternative.steps,
    ));
    let mut branch_reports = Vec::new();
    if let Some(failure) = check_answer(
        &alternative.steps,
        &alternative.answer,
        alternative.domain.base_set,
    ) {
        cross_step_failures.push(failure);
    }
    if let Answer::Conditional { branches } = &alternative.answer {
        let (reports, failures) = param_verify::verify_conditional(
            problem,
            &alternative.target_vars,
            branches,
            &alternative.domain,
        );
        branch_reports.extend(reports);
        cross_step_failures.extend(failures);
    }
    if matches!(alternative.answer, Answer::SystemSolution { .. })
        && let Some(failure) = system_verify::check_system_answer(&context)
    {
        cross_step_failures.push(failure);
    }
    cross_step_failures.extend(validate_targets(&alternative.target_vars, problem));
    cross_step_failures.extend(implication_closure(problem, &alternative.steps));
    if alternative.confidence == Confidence::Proved && has_numeric(&step_reports, &branch_reports) {
        cross_step_failures.push(VerifyFailure::FalseProvedDowngrade);
    }
    AlternativeReport::new(step_reports, branch_reports, cross_step_failures)
}

fn has_numeric(step_reports: &[StepReport], branches: &[BranchReport]) -> bool {
    step_reports
        .iter()
        .any(|report| report.effective_confidence() == Some(Confidence::Numeric))
        || branches
            .iter()
            .flat_map(|branch| branch.step_reports.iter())
            .any(|report| report.effective_confidence() == Some(Confidence::Numeric))
}
