//! Independent TCB verifier entrypoint for Track T6-C (`v43_sysopt`).
//!
//! Strict TCB isolation: independent verification primitives only.
#![forbid(unsafe_code)]

#[path = "v43_sysopt_verify_algsys_ext.rs"]
mod algsys_ext_v;
#[path = "v43_sysopt_verify_algsys_seq.rs"]
mod algsys_seq_v;
#[path = "v43_sysopt_verify_algsys.rs"]
mod algsys_v;
#[path = "v43_sysopt_verify_algsys_vieta.rs"]
mod algsys_vieta_v;
#[path = "v43_sysopt_verify_common.rs"]
mod common;
#[path = "v43_sysopt_verify_common_iv.rs"]
mod common_iv;
#[path = "v43_sysopt_verify_deriv_ext.rs"]
mod deriv_ext_v;
#[path = "v43_sysopt_verify_deriv.rs"]
mod deriv_v;
#[path = "v43_sysopt_verify_divides.rs"]
mod divides_v;
#[path = "v43_sysopt_verify_logexp_1var.rs"]
mod logexp_1var_v;
#[path = "v43_sysopt_verify_logexp_comp2.rs"]
mod logexp_comp2_v;
#[path = "v43_sysopt_verify_logexp_comp.rs"]
mod logexp_comp_v;
#[path = "v43_sysopt_verify_logexp_exp.rs"]
mod logexp_exp_v;
#[path = "v43_sysopt_verify_logexp_poly.rs"]
mod logexp_poly_v;
#[path = "v43_sysopt_verify_logexp_sqz.rs"]
mod logexp_sqz_v;
#[path = "v43_sysopt_verify_logexp.rs"]
mod logexp_v;
#[path = "v43_sysopt_verify_logexp_vbase.rs"]
mod logexp_vbase_v;
#[path = "v43_sysopt_verify_opt_bound.rs"]
mod opt_bound_v;
#[path = "v43_sysopt_verify_opt_cs.rs"]
mod opt_cs_v;
#[path = "v43_sysopt_verify_opt_ext.rs"]
mod opt_ext_v;
#[path = "v43_sysopt_verify_opt_poly.rs"]
mod opt_poly_v;
#[path = "v43_sysopt_verify_opt_univar.rs"]
mod opt_univar_v;
#[path = "v43_sysopt_verify_opt.rs"]
mod opt_v;
#[path = "v43_sysopt_verify_opt_vieta.rs"]
mod opt_vieta_v;
#[path = "v43_sysopt_verify_radabs_3sqrt.rs"]
mod radabs_3sqrt_v;
#[path = "v43_sysopt_verify_radabs_abs2.rs"]
mod radabs_abs2_v;
#[path = "v43_sysopt_verify_radabs_abs.rs"]
mod radabs_abs_v;
#[path = "v43_sysopt_verify_radabs_dom.rs"]
mod radabs_dom_v;
#[path = "v43_sysopt_verify_radabs_geom.rs"]
mod radabs_geom_v;
#[path = "v43_sysopt_verify_radabs.rs"]
mod radabs_v;
#[path = "v43_sysopt_verify_setops_ew.rs"]
mod setops_ew_v;
#[path = "v43_sysopt_verify_setops_trig.rs"]
mod setops_trig_v;
#[path = "v43_sysopt_verify_setops.rs"]
mod setops_v;
#[path = "v43_sysopt_verify_vieta_cond.rs"]
mod vieta_cond_v;
#[path = "v43_sysopt_verify_vieta.rs"]
mod vieta_v;

use crate::ast::{Answer, BaseSet, Confidence, Obligation, Step, VerifyFailure};

use super::obligations::VerificationContext;

/// Verifies `ExprIdentity`, `IntervalSignProof`, `NoSolutionProof` (systems),
/// `PeriodicSet`, and embedded-derivative `NonlinearSystemProof` steps.
pub(crate) fn check_interval(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Option<Result<Confidence, VerifyFailure>> {
    if ctx.active_domain.base_set != BaseSet::Real {
        return None;
    }
    if let Some(Ok(c)) = opt_v::check(ctx, step) {
        return Some(Ok(c));
    }
    if let Some(Ok(c)) = opt_ext_v::check(ctx, step) {
        return Some(Ok(c));
    }
    if let Some(Ok(c)) = deriv_v::check_interval(ctx, step) {
        return Some(Ok(c));
    }
    if let Some(Ok(c)) = vieta_v::check_interval(ctx, step) {
        return Some(Ok(c));
    }
    if let Some(Ok(c)) = logexp_v::check_interval(ctx, step) {
        return Some(Ok(c));
    }
    if step.before == *ctx.original_problem {
        if step.obligation == Obligation::ExprIdentity
            && let Some(Answer::Expr(ans)) = ctx.answer
            && ans == &step.after
            && let Some(c) = setops_v::check_setops_expr(ctx.original_problem, ans)
                .or_else(|| setops_trig_v::check_setops_trig_expr(ctx.original_problem, ans))
        {
            return Some(Ok(c));
        }
        if matches!(
            step.obligation,
            Obligation::IntervalSignProof | Obligation::NoSolutionProof
        ) && step.after == step.before
            && let Some(ans) = ctx.answer
            && let Some(c) = radabs_abs_v::check_abs_1var_iv(ctx.original_problem, ans)
                .or_else(|| setops_v::check_setops_iv(ctx.original_problem, ans))
        {
            return Some(Ok(c));
        }
    }
    None
}

/// Verifies `NonlinearSystemProof` (`SolutionTuples` / `NoSolution`) steps.
pub(crate) fn check_system(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Option<Result<Confidence, VerifyFailure>> {
    if ctx.active_domain.base_set != BaseSet::Real
        || step.obligation != Obligation::NonlinearSystemProof
        || step.before != *ctx.original_problem
        || step.after != *ctx.original_problem
    {
        return None;
    }
    if let Some(Ok(c)) = deriv_v::check_system(ctx, step) {
        return Some(Ok(c));
    }
    if let Some(Ok(c)) = vieta_v::check_system(ctx, step) {
        return Some(Ok(c));
    }
    if let Some(Ok(c)) = logexp_v::check_system(ctx, step) {
        return Some(Ok(c));
    }
    let ans = ctx.answer?;
    if let Some(c) = radabs_v::check_rad_sys(ctx.original_problem, ans)
        .or_else(|| radabs_abs2_v::check_abs_2var(ctx.original_problem, ans))
        .or_else(|| algsys_v::check_alg_sys(ctx.original_problem, ans))
        .or_else(|| algsys_seq_v::check_seq_sys(ctx.original_problem, ans))
    {
        return Some(Ok(c));
    }
    None
}

/// Verifies `NumberTheoryCheck` steps (currently `divides` uses `RootIsolation` / `NoSolutionProof`).
pub(crate) fn check_number_theory(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Option<Result<Confidence, VerifyFailure>> {
    if ctx.active_domain.base_set != BaseSet::Real
        || step.obligation != Obligation::NumberTheoryCheck
    {
        return None;
    }
    if step.before == *ctx.original_problem
        && let Some(Answer::Expr(ans)) = ctx.answer
        && ans == &step.after
        && let Some(c) = setops_v::check_setops_expr(ctx.original_problem, ans)
    {
        return Some(Ok(c));
    }
    None
}

/// Verifies `RootIsolation` steps across `divides`, `deriv`, `vieta`, `logexp`, `algsys`, `setops`.
pub(crate) fn check_roots(ctx: &VerificationContext<'_>, step: &Step) -> bool {
    if ctx.active_domain.base_set != BaseSet::Real {
        return false;
    }
    if divides_v::check_roots(ctx, step)
        || deriv_v::check_roots(ctx, step)
        || vieta_v::check_roots(ctx, step)
        || logexp_v::check_roots(ctx, step)
    {
        return true;
    }
    if step.before != *ctx.original_problem || step.after != *ctx.original_problem {
        return false;
    }
    let Some(Answer::RootSet { roots, .. }) = ctx.answer else {
        return false;
    };
    if algsys_v::check_alg_roots(ctx.original_problem, roots)
        || setops_trig_v::check_setops_trig_roots(ctx.original_problem, roots)
    {
        return true;
    }
    if ctx.target_vars.len() == 1
        && algsys_seq_v::check_gp_roots(ctx.original_problem, &ctx.target_vars[0], roots)
    {
        return true;
    }
    false
}

/// Verifies embedded-derivative periodic conclusions (`Obligation::TrigEquationProof`).
pub(crate) fn check_trig_eq(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Option<Result<Confidence, VerifyFailure>> {
    if ctx.active_domain.base_set != BaseSet::Real
        || step.obligation != Obligation::TrigEquationProof
    {
        return None;
    }
    deriv_v::check_interval(ctx, step)
}

/// Verifies `NoSolutionProof` steps (`divides` non-zero constant remainder, etc.).
pub(crate) fn check_no_solution(ctx: &VerificationContext<'_>, step: &Step) -> bool {
    if ctx.active_domain.base_set != BaseSet::Real {
        return false;
    }
    if divides_v::check_no_solution(ctx, step) {
        return true;
    }
    if step.before == *ctx.original_problem
        && step.after == *ctx.original_problem
        && let Some(ans) = ctx.answer
        && radabs_abs_v::check_abs_1var_iv(ctx.original_problem, ans).is_some()
    {
        return true;
    }
    false
}
