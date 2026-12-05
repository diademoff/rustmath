//! Public `solve` entry point and whole-solution audit gate.

use crate::ast::{
    AlternativeSolution, Confidence, Expr, MethodId, Opts, RuleId, Solution, SymbolId, Unsupported,
    VerifyFailure,
};
use crate::rules::RuleRegistry;
use crate::verify::verify;

use super::classifier;
use super::plan;
use super::runner::{self, MethodRun, RunError};

/// Solves a canonical expression or equation under M1 policies.
///
/// # Errors
///
/// Returns [`Unsupported`] for out-of-scope constructs, exhausted step
/// budgets, or when every candidate method fails independent verification.
pub fn solve(input: &Expr, opts: &Opts) -> Result<Solution, Unsupported> {
    let classification = classifier::classify(input, opts)?;
    let registry = RuleRegistry::builtin_ref()
        .map_err(|_| Unsupported::OutOfScope("invalid_builtin_rules"))?;
    let methods = plan::candidate_methods(&classification, opts)?;
    let target_vars = classification.target_vars.clone();
    let mut runs = Vec::new();
    let mut last_verification = None;
    let mut last_limit = None;
    let mut last_unsupported = None;
    for method in methods {
        match runner::run_method(registry, method, &classification, opts) {
            Ok(run) => match verified_run(&classification.problem, &run, &target_vars) {
                Err(failure) => last_verification = Some(failure),
                Ok(()) => {
                    let stop =
                        is_calculus_cascade(method) && run_confidence(&run) == Confidence::Proved;
                    runs.push(run);
                    if stop {
                        break;
                    }
                }
            },
            Err(RunError::Verification { rule, failure }) => {
                last_verification = Some((rule, failure));
            }
            Err(RunError::StepLimit { method, limit }) => {
                last_limit = Some((method, limit));
            }
            Err(RunError::Unsupported(error)) => last_unsupported = Some(error),
        }
    }
    if runs.is_empty() {
        return Err(empty_error(last_verification, last_limit, last_unsupported));
    }
    finalize_solution(&classification.problem, runs, &target_vars)
}

fn finalize_solution(
    problem: &Expr,
    mut runs: Vec<MethodRun>,
    target_vars: &[SymbolId],
) -> Result<Solution, Unsupported> {
    // Prefer symbolically proved runs over numerically checked fallbacks.
    runs.sort_by_key(|run| usize::from(run_confidence(run) != Confidence::Proved));
    let primary = runs.remove(0);
    let primary_conf = run_confidence(&primary);
    let alternatives = runs
        .iter()
        .filter(|run| {
            primary_conf != Confidence::Proved || run_confidence(run) == Confidence::Proved
        })
        .map(|run| alternative_from_run(run, target_vars))
        .collect();
    let mut solution = build_solution(problem, &primary, alternatives, target_vars);
    let report = verify(&solution);
    if report.passed() {
        // Normative contract: Solution::confidence is strictly Report::overall_confidence().
        if let Some(confidence) = report.overall_confidence() {
            solution.confidence = confidence;
        }
        return Ok(solution);
    }
    let mut fallback = build_solution(problem, &primary, Vec::new(), target_vars);
    let fallback_report = verify(&fallback);
    if fallback_report.passed() {
        if let Some(confidence) = fallback_report.overall_confidence() {
            fallback.confidence = confidence;
        }
        return Ok(fallback);
    }
    let (rule, failure) = report_failure(&report, &primary).unwrap_or_else(|| {
        (
            RuleId::new("solution_audit"),
            VerifyFailure::NonZeroResidual,
        )
    });
    Err(Unsupported::VerificationFailed { rule, failure })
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

fn verified_run(
    problem: &Expr,
    run: &MethodRun,
    target_vars: &[SymbolId],
) -> Result<(), (RuleId, VerifyFailure)> {
    let candidate = build_solution(problem, run, Vec::new(), target_vars);
    let report = verify(&candidate);
    if report.passed() {
        Ok(())
    } else {
        Err(report_failure(&report, run).unwrap_or_else(|| {
            (
                RuleId::new("solution_audit"),
                VerifyFailure::NonZeroResidual,
            )
        }))
    }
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

fn report_failure(report: &crate::ast::Report, run: &MethodRun) -> Option<(RuleId, VerifyFailure)> {
    for step in &report.step_reports {
        if let Some(failure) = &step.failure {
            return Some((step.rule.clone(), failure.clone()));
        }
    }
    let failure = report.cross_step_failures.first()?.clone();
    let rule = run
        .steps
        .last()
        .map(|step| step.rule.clone())
        .unwrap_or_else(|| RuleId::new("solution_audit"));
    Some((rule, failure))
}
