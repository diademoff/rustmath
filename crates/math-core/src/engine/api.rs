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
    if has_unsupported_macro_symbol(input) {
        return Err(Unsupported::OutOfScope("unsupported_operator"));
    }
    if let Ok(Some(res)) = super::opt_v43::try_solve(input, opts) {
        return Ok(res);
    }
    if let Some(res) = pre_solve_dispatch(input, opts)? {
        return Ok(res);
    }
    if super::system_assumptions::is_assumption_system(input) {
        match super::system_assumptions::solve_assumption_system(input, opts) {
            Ok(res) => return Ok(res),
            Err(err) => {
                let all_rels = matches!(
                    input,
                    Expr::System(items) if items.iter().all(|e| matches!(e, Expr::Rel(..)))
                );
                if !all_rels {
                    if let Ok(Some(res)) = super::sys_v43_trans::try_solve(input, opts) {
                        return Ok(res);
                    }
                    if let Ok(Some(res)) = super::diophantine_v43::try_solve(input, opts) {
                        return Ok(res);
                    }
                    return Err(err);
                }
            }
        }
    }
    match solve_inner(input, opts) {
        Ok(res) => Ok(res),
        Err(err) => fallback_solve(input, opts, err),
    }
}

fn pre_solve_dispatch(
    input: &Expr,
    opts: &Opts,
) -> Result<Option<(Solution, Report)>, Unsupported> {
    if let Ok(Some(res)) = super::area_v43_region::try_solve(input, opts) {
        return Ok(Some(res));
    }
    if let Ok(Some(res)) = super::diophantine_v43::try_solve_pre(input, opts) {
        return Ok(Some(res));
    }
    if super::det_rel::is_det_relation(input) {
        return super::det_rel::solve_det_relation(input, opts).map(Some);
    }
    if super::deriv_rel::is_deriv_relation(input) {
        return super::deriv_rel::solve_deriv_relation(input, opts).map(Some);
    }
    if let Ok(Some(res)) = super::eval_where_v43::try_solve(input, opts) {
        return Ok(Some(res));
    }
    if super::compare::is_compare(input) {
        return super::compare::solve_compare(input, opts).map(Some);
    }
    if super::poly_gcd_lcm::is_poly_gcd_lcm(input, opts) {
        return super::poly_gcd_lcm::solve_poly_gcd_lcm(input, opts).map(Some);
    }
    if super::poly_ops::is_poly_op(input) {
        return super::poly_ops::solve_poly_op(input, opts).map(Some);
    }
    if super::formula_sys::is_formula_system(input, opts)
        && let Ok(res) = super::formula_sys::solve_formula_system(input, opts)
    {
        return Ok(Some(res));
    }
    if super::alg_systems_v43::is_v43_system(input, opts)
        && let Ok(res) = super::alg_systems_v43::solve_v43_system(input, opts)
    {
        return Ok(Some(res));
    }
    if super::sym_exp_solve::is_sym_exp_expr(input, opts)
        && let Ok(res) = super::sym_exp_solve::solve_sym_exp(input, opts)
    {
        return Ok(Some(res));
    }
    if super::ineq_union::is_union_ineq(input) {
        return super::ineq_union::solve_union_ineq(input, opts).map(Some);
    }
    if super::lin_elim_ineq::is_lin_elim_ineq(input, opts)
        && let Ok(res) = super::lin_elim_ineq::solve(input, opts)
    {
        return Ok(Some(res));
    }
    Ok(None)
}

fn fallback_solve(
    input: &Expr,
    opts: &Opts,
    err: Unsupported,
) -> Result<(Solution, Report), Unsupported> {
    if opts.deriv_order().is_some()
        || opts.area_mode()
        || opts.method().is_some()
        || opts.analysis_mode().is_some()
    {
        return Err(err);
    }
    if matches!(err, Unsupported::OutOfScope(_)) {
        if let Ok(Some(res)) = super::log_eq_reduce::try_solve(input, opts) {
            return Ok(res);
        }
        if let Ok(Some(res)) = super::exp_subst_eq::try_solve(input, opts) {
            return Ok(res);
        }
        if let Ok(Some(res)) = super::exp_eq_v43::try_solve(input, opts) {
            return Ok(res);
        }
        if let Ok(Some(res)) = super::log_power_eq::try_solve(input, opts) {
            return Ok(res);
        }
        if let Ok(Some(res)) = super::exp_log_ext::try_solve(input, opts) {
            return Ok(res);
        }
        if let Ok(Some(res)) = super::quad_surd_eq::try_solve(input, opts) {
            return Ok(res);
        }
        if let Ok(Some(res)) = super::monotone_eq::try_solve(input, opts) {
            return Ok(res);
        }
        if let Ok(Some(res)) = super::alg_eq_v43::try_solve(input, opts) {
            return Ok(res);
        }
        if let Ok(Some(res)) = super::rad_eq_v43::try_solve(input, opts) {
            return Ok(res);
        }
        if let Ok(Some(res)) = super::sym_exp_solve::try_solve_radical(input, opts) {
            return Ok(res);
        }
    }
    if matches!(
        err,
        Unsupported::NeedsAssumption { .. } | Unsupported::OutOfScope(_)
    ) && let Some(res) = fallback_v43(input, opts)
    {
        return Ok(res);
    }
    Err(err)
}

fn fallback_v43(input: &Expr, opts: &Opts) -> Option<(Solution, Report)> {
    if let Ok(Some(res)) = super::sys_v43_trans::try_solve(input, opts) {
        return Some(res);
    }
    if let Ok(Some(res)) = super::diophantine_v43::try_solve(input, opts) {
        return Some(res);
    }
    if let Ok(Some(res)) = super::trig_v43_interval::try_solve(input, opts) {
        return Some(res);
    }
    if let Ok(Some(res)) = super::trig_v43_systems::try_solve(input, opts) {
        return Some(res);
    }
    if let Ok(Some(res)) = super::trig_v43_guarded::try_solve(input, opts) {
        return Some(res);
    }
    if let Ok(Some(res)) = super::trig_v43_eq_ext::try_solve(input, opts) {
        return Some(res);
    }
    if let Ok(Some(res)) = super::trig_v43_ineq::try_solve(input, opts) {
        return Some(res);
    }
    super::sos_quad_eq::try_solve(input, opts).ok().flatten()
}

pub(super) fn solve_inner(input: &Expr, opts: &Opts) -> Result<(Solution, Report), Unsupported> {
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
        if matches!(
            last_verification,
            Some((_, VerifyFailure::MissingDomainGuard(_)))
        ) && !matches!(input, Expr::Rel(_, _, _) | Expr::System(_))
            && crate::verify::domain_check_const::reject_unsatisfiable_const(
                &classification.problem,
                if opts.allow_complex() {
                    crate::ast::BaseSet::Complex
                } else {
                    crate::ast::BaseSet::Real
                },
            )
            .is_err()
        {
            return Err(Unsupported::OutOfScope("expression_undefined_over_reals"));
        }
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
            | MethodId::IntegralTable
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
    run.steps.iter().fold(Confidence::Proved, |total, step| {
        total.combine(super::runner_commit::step_effective_confidence(step))
    })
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

fn has_unsupported_macro_symbol(input: &Expr) -> bool {
    // Reject unparsed LaTeX floor/ceiling/ellipsis command names (single symbol or implicit-mul letter sequence).
    if input.free_symbols().iter().any(|s| {
        matches!(
            s.as_str(),
            "lfloor" | "rfloor" | "lceil" | "rceil" | "ldots"
        )
    }) {
        return true;
    }
    has_split_macro_product(input)
}

fn has_split_macro_product(expr: &Expr) -> bool {
    if matches!(expr, Expr::Mul(_)) {
        let mut syms = Vec::new();
        collect_mul_symbols(expr, &mut syms);
        const MACROS: &[&[&str]] = &[
            &["l", "f", "l", "o", "o", "r"],
            &["r", "f", "l", "o", "o", "r"],
            &["l", "c", "e", "i", "l"],
            &["r", "c", "e", "i", "l"],
            &["l", "d", "o", "t", "s"],
        ];
        if MACROS
            .iter()
            .any(|m| syms.windows(m.len()).any(|w| w == *m))
        {
            return true;
        }
    }
    expr.any_child(has_split_macro_product)
}

fn collect_mul_symbols<'a>(expr: &'a Expr, out: &mut Vec<&'a str>) {
    match expr {
        Expr::Mul(items) => {
            for item in items {
                collect_mul_symbols(item, out);
            }
        }
        Expr::Symbol(s) => out.push(s.as_str()),
        _ => out.push(""),
    }
}

fn run_rule(run: &MethodRun) -> RuleId {
    run.steps
        .last()
        .map(|step| step.rule.clone())
        .unwrap_or_else(|| RuleId::new("solution_audit"))
}
