//! Independent TCB verifier for v4.3.0 trigonometric and inverse-trigonometric
//! inequalities (pure exact verification without solver or canonicalizer calls).

#![forbid(unsafe_code)]

#[path = "trig_v43_ineq_verify_alg.rs"]
mod alg_check;
#[path = "trig_v43_ineq_verify_bound.rs"]
mod bound_check;
#[path = "trig_v43_ineq_verify_cell.rs"]
mod cell_check;
#[path = "trig_v43_ineq_verify_cell_eval.rs"]
mod cell_eval;
#[path = "trig_v43_ineq_verify_eval.rs"]
mod eval_util;
#[path = "trig_v43_ineq_verify_factored.rs"]
mod factored;
#[path = "trig_v43_ineq_verify_mixed.rs"]
mod mixed_check;
#[path = "trig_v43_ineq_verify_rat.rs"]
mod rat_check;
#[path = "trig_v43_ineq_verify_rat_rw.rs"]
mod rat_rw;
#[path = "trig_v43_ineq_verify_sub.rs"]
mod sub_check;

use crate::ast::{
    Answer, BaseSet, Confidence, Expr, Obligation, RelOp, Step, StepDetail, StepKind, SubProofRole,
    SymbolId, VerifyFailure,
};

use super::obligations::VerificationContext;
use super::{chain_equiv, domain_check};

/// Verifies `Obligation::TrigInequalityProof` (`Answer::PeriodicIntervalSet`).
///
/// Wire into `verify/obligations.rs` under `Obligation::TrigInequalityProof`:
/// try `super::trig_eq_verify::check_inequality(ctx, step)` first; if not
/// `Ok(Confidence::Proved)`, try `super::trig_v43_ineq_verify::check_periodic(ctx, step)`.
pub(super) fn check_periodic(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Option<Result<Confidence, VerifyFailure>> {
    if step.obligation != Obligation::TrigInequalityProof {
        return None;
    }
    let Some(Answer::PeriodicIntervalSet { var, intervals }) = ctx.answer else {
        return None;
    };
    let (op, left, right, prob_var) = rel_header(ctx, step)?;
    if var != &prob_var || !eval_util::has_var_trig(ctx.original_problem, var) {
        return None;
    }
    if !domain_check::intrinsic_only(ctx.active_domain, ctx.original_problem)
        || domain_check::check_domain(ctx.active_domain, ctx.original_problem, &step.after).is_err()
    {
        return Some(Err(VerifyFailure::IntervalSignMismatch));
    }
    if let Some(StepDetail::SubProof(sub)) = &step.detail
        && sub.role == SubProofRole::SystemEliminated
    {
        return Some(sub_check::verify_subproof_rel(
            ctx, sub, op, left, right, var,
        ));
    }
    cell_check::verify_periodic(ctx, op, left, right, var, intervals)
}

/// Verifies `Obligation::IntervalSignProof` (`Answer::IntervalSet`) for trig/inv-trig inputs.
///
/// Wire into `verify/obligations.rs` (or `trig_v43_dispatch::check_interval`) before
/// `super::ineq_chart::check(ctx, step)` with `calc_gate`.
pub(super) fn check_interval(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Option<Result<Confidence, VerifyFailure>> {
    if step.obligation != Obligation::IntervalSignProof
        || !eval_util::has_trig_or_inv(ctx.original_problem)
    {
        return None;
    }
    let Some(Answer::IntervalSet { var, intervals }) = ctx.answer else {
        return None;
    };
    let (op, left, right, prob_var) = rel_header(ctx, step)?;
    if var != &prob_var || intervals.is_empty() || intervals.len() > 64 {
        return Some(Err(VerifyFailure::IntervalSignMismatch));
    }
    if !domain_check::intrinsic_only(ctx.active_domain, ctx.original_problem) {
        return Some(Err(VerifyFailure::IntervalSignMismatch));
    }
    if let Some(StepDetail::SubProof(sub)) = &step.detail
        && sub.role == SubProofRole::SystemEliminated
    {
        return Some(sub_check::verify_subproof_rel(
            ctx, sub, op, left, right, var,
        ));
    }
    if let Some(res) = factored::verify_inv_factored(ctx, op, left, right, var, intervals) {
        return Some(res);
    }
    if let Some(res) = bound_check::verify_bounded_lock(ctx, op, left, right, var, intervals) {
        return Some(res);
    }
    mixed_check::verify_bounded_mixed(ctx, op, left, right, var, intervals)
}

/// Verifies `Obligation::NoSolutionProof` (`Answer::NoSolution`) for trig/inv-trig inequalities.
///
/// Wire into `verify/obligations.rs` inside `check_no_solution` before
/// `super::trig_eq_verify::check_no_solution(ctx)` with `calc_gate`.
pub(super) fn check_no_solution(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Option<Result<Confidence, VerifyFailure>> {
    if step.obligation != Obligation::NoSolutionProof
        || !eval_util::has_trig_or_inv(ctx.original_problem)
    {
        return None;
    }
    let Some(Answer::NoSolution {
        base_set: BaseSet::Real,
    }) = ctx.answer
    else {
        return None;
    };
    let (op, left, right, var) = rel_header(ctx, step)?;
    if !domain_check::intrinsic_only(ctx.active_domain, ctx.original_problem) {
        return Some(Err(VerifyFailure::NoSolutionUnproved));
    }
    if let Some(StepDetail::SubProof(sub)) = &step.detail
        && sub.role == SubProofRole::SystemEliminated
    {
        return Some(
            sub_check::verify_subproof_rel(ctx, sub, op, left, right, &var)
                .map_err(|_| VerifyFailure::NoSolutionUnproved),
        );
    }
    if bound_check::verify_bounded_contradiction(op, left, right, &var) {
        return Some(Ok(Confidence::Proved));
    }
    if factored::verify_inv_factored_empty(op, left, right, &var) {
        return Some(Ok(Confidence::Proved));
    }
    alg_check::verify_exact_periodic_empty(op, left, right, &var)
}

fn rel_header<'a>(
    ctx: &VerificationContext<'a>,
    step: &Step,
) -> Option<(RelOp, &'a Expr, &'a Expr, SymbolId)> {
    if ctx.active_domain.base_set != BaseSet::Real
        || step.kind != StepKind::Conclusion
        || step.before != step.after
        || !chain_equiv::is_no_op(&step.before, ctx.original_problem)
    {
        return None;
    }
    let Expr::Rel(op, left, right) = ctx.original_problem else {
        return None;
    };
    if !matches!(op, RelOp::Lt | RelOp::Le | RelOp::Gt | RelOp::Ge) {
        return None;
    }
    let syms = ctx.original_problem.free_symbols();
    let var = (syms.len() == 1)
        .then(|| syms.into_iter().next())
        .flatten()?;
    if ctx.target_var.is_some_and(|t| t != &var) {
        return None;
    }
    Some((*op, left, right, var))
}
