//! Public `solve` entry point and whole-solution audit gate.

use crate::ast::{
    AlternativeSolution, BranchReport, Confidence, Expr, MethodId, Opts, Report, RuleId, Solution,
    StepReport, SymbolId, Unsupported, VerifyFailure,
};
use crate::rules::RuleRegistry;
use crate::verify::verify;

use super::classifier;
use super::classifier::Classification;
use super::plan;
use super::runner::{self, MethodRun, RunError};

/// Solves a canonical expression or equation under M1 policies.
///
/// # Errors
///
/// Returns [`Unsupported`] for out-of-scope constructs, exhausted step
/// budgets, or when every candidate method fails independent verification.
pub fn solve(input: &Expr, opts: &Opts) -> Result<Solution, Unsupported> {
    solve_with_report(input, opts).map(|(solution, _report)| solution)
}

/// Solves and returns the independent verification report for the result.
///
/// # Errors
///
/// Returns [`Unsupported`] for out-of-scope constructs, exhausted step
/// budgets, or when every candidate method fails independent verification.
pub fn solve_with_report(input: &Expr, opts: &Opts) -> Result<(Solution, Report), Unsupported> {
    let classification = classifier::classify(input, opts)?;
    let registry = RuleRegistry::builtin_ref()
        .map_err(|_| Unsupported::OutOfScope("invalid_builtin_rules"))?;
    let methods = plan::candidate_methods(&classification, opts)?;
    let target_vars = classification.target_vars.clone();
    let mut verified = Vec::new();
    let mut last_verification = None;
    let mut last_limit = None;
    let mut last_unsupported = None;
    for method in methods {
        match runner::run_method(registry, method, &classification, opts) {
            Ok(run) => {
                let candidate =
                    build_solution(&classification.problem, &run, Vec::new(), &target_vars);
                let report = verify(&candidate);
                if report.passed() {
                    let stop = (opts.preview_only() || is_calculus_cascade(method))
                        && run_confidence(&run) == Confidence::Proved;
                    verified.push((run, report));
                    if stop {
                        break;
                    }
                } else {
                    last_verification = report_failure(&report, &run);
                }
            }
            Err(RunError::Verification { rule, failure }) => {
                last_verification = Some((rule, failure));
            }
            Err(RunError::StepLimit { method, limit }) => {
                last_limit = Some((method, limit));
            }
            Err(RunError::Unsupported(error)) => last_unsupported = Some(error),
        }
    }
    if verified.is_empty() {
        return Err(empty_error(last_verification, last_limit, last_unsupported));
    }
    finalize_solution(&classification, opts, verified, &target_vars)
}

fn finalize_solution(
    classification: &Classification,
    opts: &Opts,
    mut verified: Vec<(MethodRun, Report)>,
    target_vars: &[SymbolId],
) -> Result<(Solution, Report), Unsupported> {
    verified.sort_by_key(|(run, _)| usize::from(run_confidence(run) != Confidence::Proved));
    let (primary, primary_report) = verified.remove(0);
    let problem = &classification.problem;
    if opts.preview_only() {
        let mut solution = build_solution(problem, &primary, Vec::new(), target_vars);
        solution.alternative_eligible_count =
            plan::alternative_eligible_count(classification, opts)?;
        return Ok(checked_solution(solution, primary_report));
    }
    let primary_conf = run_confidence(&primary);
    let alternatives = verified
        .iter()
        .filter(|(run, _)| {
            primary_conf != Confidence::Proved || run_confidence(run) == Confidence::Proved
        })
        .map(|(run, _)| alternative_from_run(run, target_vars))
        .collect();
    let mut solution = build_solution(problem, &primary, alternatives, target_vars);
    solution.alternative_eligible_count = 1 + solution.alternatives.len() as u32;
    let report = if solution.alternatives.is_empty() {
        primary_report
    } else {
        verify(&solution)
    };
    if report.passed() {
        return Ok(checked_solution(solution, report));
    }
    let mut fallback = build_solution(problem, &primary, Vec::new(), target_vars);
    fallback.alternative_eligible_count = 1;
    let fallback_report = verify(&fallback);
    if fallback_report.passed() {
        return Ok(checked_solution(fallback, fallback_report));
    }
    let (rule, failure) = report_failure(&report, &primary).unwrap_or_else(|| {
        (
            RuleId::new("solution_audit"),
            VerifyFailure::NonZeroResidual,
        )
    });
    Err(Unsupported::VerificationFailed { rule, failure })
}

fn checked_solution(mut solution: Solution, report: Report) -> (Solution, Report) {
    if let Some(confidence) = report.overall_confidence() {
        solution.confidence = confidence;
    }
    (solution, report)
}

fn empty_error(
    verification: Option<(RuleId, VerifyFailure)>,
    limit: Option<(MethodId, usize)>,
    unsupported: Option<Unsupported>,
) -> Unsupported {
    if let Some((rule, failure)) = verification {
        return Unsupported::VerificationFailed { rule, failure };
    }
    if let Some((method, limit)) = limit {
        return Unsupported::StepLimitExceeded { method, limit };
    }
    unsupported.unwrap_or(Unsupported::OutOfScope("method_not_applicable"))
}

fn build_solution(
    problem: &Expr,
    run: &MethodRun,
    alternatives: Vec<AlternativeSolution>,
    target_vars: &[SymbolId],
) -> Solution {
    let confidence = if run_confidence(run) == Confidence::Numeric
        || alternatives
            .iter()
            .any(|alt| alt.confidence == Confidence::Numeric)
    {
        Confidence::Numeric
    } else {
        Confidence::Proved
    };
    Solution {
        problem: problem.clone(),
        method: run.method,
        target_vars: target_vars.to_vec(),
        steps: run.steps.clone(),
        answer: run.answer.clone(),
        alternative_eligible_count: 1 + alternatives.len() as u32,
        alternatives,
        domain: run.domain.clone(),
        confidence,
    }
}

fn is_calculus_cascade(method: MethodId) -> bool {
    matches!(
        method,
        MethodId::LimitDirect
            | MethodId::LimitAlgebraic
            | MethodId::LimitLHopital
            | MethodId::LimitTaylor
            | MethodId::IntegralTable
            | MethodId::IntegralSubstitution
            | MethodId::IntegralByParts
            | MethodId::IntegralPartialFractions
            | MethodId::IntegralDefinite
            | MethodId::IntegralImproper
    )
}

fn alternative_from_run(run: &MethodRun, target_vars: &[SymbolId]) -> AlternativeSolution {
    AlternativeSolution {
        method: run.method,
        target_vars: target_vars.to_vec(),
        steps: run.steps.clone(),
        answer: run.answer.clone(),
        domain: run.domain.clone(),
        confidence: run_confidence(run),
    }
}

fn run_confidence(run: &MethodRun) -> Confidence {
    if run
        .steps
        .iter()
        .any(|step| step.confidence == Confidence::Numeric)
    {
        Confidence::Numeric
    } else {
        Confidence::Proved
    }
}

fn report_failure(report: &Report, run: &MethodRun) -> Option<(RuleId, VerifyFailure)> {
    if let Some(found) = first_failure(&report.step_reports) {
        return Some(found);
    }
    if let Some(found) = first_branch_failure(&report.branch_reports, run) {
        return Some(found);
    }
    for alternative in &report.alternative_reports {
        if let Some(found) = first_failure(&alternative.step_reports) {
            return Some(found);
        }
        if let Some(found) = first_branch_failure(&alternative.branch_reports, run) {
            return Some(found);
        }
        if let Some(failure) = alternative.cross_step_failures.first() {
            return Some((run_rule(run), failure.clone()));
        }
    }
    let failure = report.cross_step_failures.first()?.clone();
    Some((run_rule(run), failure))
}

fn first_failure(steps: &[StepReport]) -> Option<(RuleId, VerifyFailure)> {
    steps.iter().find_map(|step| {
        step.failure
            .as_ref()
            .map(|failure| (step.rule.clone(), failure.clone()))
    })
}

fn first_branch_failure(
    branches: &[BranchReport],
    run: &MethodRun,
) -> Option<(RuleId, VerifyFailure)> {
    for branch in branches {
        if let Some(found) = first_failure(&branch.step_reports) {
            return Some(found);
        }
        if let Some(failure) = branch.cross_step_failures.first() {
            return Some((run_rule(run), failure.clone()));
        }
    }
    None
}

fn run_rule(run: &MethodRun) -> RuleId {
    run.steps
        .last()
        .map(|step| step.rule.clone())
        .unwrap_or_else(|| RuleId::new("solution_audit"))
}
