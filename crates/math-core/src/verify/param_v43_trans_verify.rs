//! Independent TCB verifier for `v4.3.0` parametric transcendental (exponential,
//! logarithmic, trigonometric) case-splits and quantifier/root-count queries.
//!
//! Strictly self-contained inside the verification layer using only AST, exact
//! rational/surd/polynomial algebra, Sturm root counting, and interval root isolation.
#![forbid(unsafe_code)]

#[path = "param_v43_trans_verify_exp_atom.rs"]
mod exp_atom;
#[path = "param_v43_trans_verify_exp.rs"]
mod exp_cert;
#[path = "param_v43_trans_verify_exp_eval.rs"]
mod exp_eval;
#[path = "param_v43_trans_verify_exp_lift.rs"]
mod exp_lift;
#[path = "param_v43_trans_verify_log.rs"]
mod log_cert;
#[path = "param_v43_trans_verify_log_eval.rs"]
mod log_eval;
#[path = "param_v43_trans_verify_log_fixed.rs"]
mod log_fixed;
#[path = "param_v43_trans_verify_log_parse.rs"]
mod log_parse;
#[path = "param_v43_trans_verify_query_alg.rs"]
mod query_alg;
#[path = "param_v43_trans_verify_query.rs"]
mod query_cert;
#[path = "param_v43_trans_verify_query_crit.rs"]
mod query_crit;
#[path = "param_v43_trans_verify_query_eval.rs"]
mod query_eval;
#[path = "param_v43_trans_verify_query_parse.rs"]
mod query_parse;
#[path = "param_v43_trans_verify_query_sub_explog.rs"]
mod query_sub_explog;
#[path = "param_v43_trans_verify_query_sub_trig.rs"]
mod query_sub_trig;
#[path = "param_v43_trans_verify_region.rs"]
mod region;
#[path = "param_v43_trans_verify_trig.rs"]
mod trig_cert;
#[path = "param_v43_trans_verify_trig_elem.rs"]
mod trig_elem;
#[path = "param_v43_trans_verify_trig_extra.rs"]
mod trig_extra;
#[path = "param_v43_trans_verify_trig_quad.rs"]
mod trig_quad;
#[path = "param_v43_trans_verify_trig_quad_lift.rs"]
mod trig_quad_lift;
#[path = "param_v43_trans_verify_util.rs"]
mod util;

use crate::ast::{
    Answer, BaseSet, ConditionalBranch, Confidence, Constraint, Domain, Expr, Obligation, Step,
    StepKind, SymbolId, VerifyFailure,
};
use crate::num::Rat;

use super::obligations::{VerificationContext, target_symbol};
use super::param_verify::check_partition_ctx;

/// Independently verifies a Part B parametric transcendental query step, a top-level
/// Part A `ParametricCaseSplit` step, or a Part A uniform/branch conclusion step.
pub(crate) fn check(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Option<Result<Confidence, VerifyFailure>> {
    if ctx.active_domain.base_set != BaseSet::Real {
        return None;
    }
    if query_cert::is_query_problem_tcb(ctx.original_problem) {
        return query_cert::verify_part_b(ctx, step);
    }
    if step.kind != StepKind::Conclusion || step.before != step.after || !step.substeps.is_empty() {
        return None;
    }
    if matches!(step.obligation, Obligation::ParametricCaseSplit) {
        return verify_top_split(ctx);
    }
    if step.detail.is_some() || !step.args.is_empty() {
        return None;
    }
    verify_trans_branch_or_uniform(ctx, &step.obligation, is_trans_rule(step.rule.as_str()))
}

/// Independently verifies a `ConditionalBranch`'s answer for `param_verify::check_branch_answer`.
pub(crate) fn check_branch_answer(
    ctx: &VerificationContext<'_>,
    branch: &ConditionalBranch,
) -> Option<Result<(), VerifyFailure>> {
    if ctx.active_domain.base_set != BaseSet::Real {
        return None;
    }
    let last = branch.steps.last()?;
    if last.kind != StepKind::Conclusion || last.before != last.after {
        return None;
    }
    verify_trans_branch_or_uniform(ctx, &last.obligation, is_trans_rule(last.rule.as_str()))
        .map(|res| res.map(|_| ()))
}

fn is_trans_rule(rule: &str) -> bool {
    matches!(rule, "param_v43_trans_branch" | "param_v43_trans_uniform")
}

fn verify_top_split(ctx: &VerificationContext<'_>) -> Option<Result<Confidence, VerifyFailure>> {
    let var = target_symbol(ctx, ctx.original_problem)?;
    let param = detect_param_opt(ctx.original_problem, &var)?;
    if !is_trans_part_a_problem(ctx.original_problem, &var, &param) {
        return None;
    }
    if let Some(fail) = check_partition_ctx(ctx) {
        return Some(Err(fail));
    }
    let Some(Answer::Conditional { branches }) = ctx.answer else {
        return Some(Err(VerifyFailure::ParametricPartitionIncomplete));
    };
    let _crit = collect_all_crit_tcb(ctx.original_problem, &var, &param)?;
    for (idx, b) in branches.iter().enumerate() {
        if region::extract_param_region_tcb(&b.domain, &param).is_none() {
            return Some(Err(VerifyFailure::ParametricBranchInvalid {
                branch_index: idx,
            }));
        }
    }
    Some(Ok(Confidence::Proved))
}

fn verify_trans_branch_or_uniform(
    ctx: &VerificationContext<'_>,
    obligation: &Obligation,
    allow_zero_param: bool,
) -> Option<Result<Confidence, VerifyFailure>> {
    if !obligation_matches_answer(obligation, ctx.answer?) {
        return None;
    }
    let var = target_symbol(ctx, ctx.original_problem)?;
    let param = detect_param_opt(ctx.original_problem, &var);
    // Avoid intercepting standalone non-parametric problems outside parametric branches.
    if param.is_none() && !allow_zero_param && !has_param_point_constraint(ctx.active_domain, &var)
    {
        return None;
    }
    if let Some(res) = trig_cert::verify_trig_answer(ctx, &var, param.as_ref()) {
        return Some(res);
    }
    if let Some(res) = exp_cert::verify_exp_answer(ctx, &var, param.as_ref()) {
        return Some(res);
    }
    log_cert::verify_log_answer(ctx, &var, param.as_ref())
}

fn has_param_point_constraint(domain: &Domain, var: &SymbolId) -> bool {
    domain.constraints.iter().any(|c| {
        matches!(c, Constraint::Zero(e) if {
            let syms = e.free_symbols();
            syms.len() == 1 && !syms.contains(var)
        })
    })
}

fn obligation_matches_answer(ob: &Obligation, ans: &Answer) -> bool {
    matches!(
        (ob, ans),
        (
            Obligation::NoSolutionProof,
            Answer::NoSolution {
                base_set: BaseSet::Real
            }
        ) | (Obligation::IdentityProof, Answer::Identity(_))
            | (
                Obligation::RootIsolation { .. } | Obligation::DomainFilter { .. },
                Answer::RootSet { .. }
            )
            | (Obligation::IntervalSignProof, Answer::IntervalSet { .. })
            | (Obligation::TrigEquationProof, Answer::PeriodicSet { .. })
            | (
                Obligation::TrigInequalityProof,
                Answer::PeriodicIntervalSet { .. }
            )
    )
}

fn detect_param_opt(problem: &Expr, var: &SymbolId) -> Option<SymbolId> {
    let mut syms = problem.free_symbols();
    syms.remove(var);
    (syms.len() == 1).then(|| syms.into_iter().next()).flatten()
}

fn is_trans_part_a_problem(problem: &Expr, var: &SymbolId, param: &SymbolId) -> bool {
    trig_cert::is_trig_part_a(problem, var, param)
        || exp_cert::is_exp_part_a(problem, var, param)
        || log_cert::is_log_part_a(problem, var, param)
}

fn collect_all_crit_tcb(problem: &Expr, var: &SymbolId, param: &SymbolId) -> Option<Vec<Rat>> {
    trig_cert::trig_crit_points(problem, var, param)
        .or_else(|| exp_cert::exp_crit_points(problem, var, param))
        .or_else(|| log_cert::log_crit_points(problem, var, param))
}
