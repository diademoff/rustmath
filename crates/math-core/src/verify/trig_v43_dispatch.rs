//! Dispatch helper chaining independent v4.3.0 trigonometric TCB verifiers.

#![forbid(unsafe_code)]

use crate::ast::{ConditionalBranch, Confidence, Obligation, Step, VerifyFailure};

use super::obligations::VerificationContext;

/// Checks interval-bounded trig, `set_builder`, `eval_where`, embedded-`Deriv`, trig-ineq, `opt_v43`, and `area_of` eq steps.
pub(super) fn check_interval(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Option<Result<Confidence, VerifyFailure>> {
    // A parameter query has one proof route. Once its parser recognizes
    // the problem an error cannot be rescued by an unrelated verifier.
    let query = match step.rule.as_str() {
        "param_v43_quad_solve" => super::param_v43_quad_verify::check(ctx, step),
        "param_rad_abs_query" => super::param_v43_rad_abs_verify::check_step(ctx, step),
        "param_v43_trans_query" => super::param_v43_trans_verify::check(ctx, step),
        "param_v43_sys_deriv_solve" => super::param_v43_sys_deriv_verify::check(ctx, step)
            .or_else(|| super::v43_param_ext_verify::check(ctx, step)),
        _ => return check_other(ctx, step),
    };
    Some(query.unwrap_or(Err(VerifyFailure::InvalidConclusion)))
}

fn check_other(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Option<Result<Confidence, VerifyFailure>> {
    let mut first_err = None;
    let area_res = (!matches!(step.obligation, Obligation::AreaCheck))
        .then(|| super::area_v43_region_verify::check(ctx, step))
        .flatten();
    for res in [
        super::trig_v43_interval_verify::check(ctx, step),
        super::eval_where_v43_verify::check(ctx, step),
        super::trig_v43_ineq_verify::check_interval(ctx, step),
        super::v43_trig_ext_verify::check_interval(ctx, step),
        super::v43_lograd_verify::check(ctx, step),
        super::v43_sysopt_verify::check_interval(ctx, step),
        area_res,
        check_opt_or_param_v43(ctx, step),
    ] {
        match res {
            Some(Ok(conf)) => return Some(Ok(conf)),
            Some(Err(err)) if first_err.is_none() => first_err = Some(err),
            _ => {}
        }
    }
    first_err.map(Err)
}

fn check_opt_or_param_v43(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Option<Result<Confidence, VerifyFailure>> {
    let mut first_err = None;
    for res in [
        super::opt_v43_verify::check(ctx, step),
        super::param_v43_rad_abs_verify::check_step(ctx, step),
        super::param_v43_quad_verify::check(ctx, step),
        super::param_v43_trans_verify::check(ctx, step),
        super::param_v43_sys_deriv_verify::check(ctx, step),
        super::v43_param_ext_verify::check(ctx, step),
    ] {
        match res {
            Some(Ok(conf)) => return Some(Ok(conf)),
            Some(Err(err)) if first_err.is_none() => first_err = Some(err),
            _ => {}
        }
    }
    first_err.map(Err)
}

/// Checks v4.3.0 parametric branch answers (`rad_abs`, `trans`) inside `param_verify`.
pub(super) fn check_branch_answer(
    ctx: &VerificationContext<'_>,
    branch: &ConditionalBranch,
) -> Option<Option<VerifyFailure>> {
    if let Some(res) = super::param_v43_rad_abs_verify::check_branch_answer(ctx, branch) {
        return Some(res);
    }
    if let Some(res) = super::v43_param_ext_verify::check_branch_answer(ctx, branch) {
        return Some(res);
    }
    super::param_v43_trans_verify::check_branch_answer(ctx, branch).map(Result::err)
}

/// Checks `Obligation::AreaCheck` via M3 calculus first, then v4.3 planar region verifier.
pub(super) fn check_area(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Result<Confidence, VerifyFailure> {
    let base = super::calc_verify::check_area(ctx, step);
    if base.is_ok() {
        return base;
    }
    super::area_v43_region_verify::check(ctx, step).unwrap_or(base)
}

/// Checks `Obligation::NumberTheoryCheck` via v4.3 `compare_real`/`sum_cond`, then base checker.
pub(super) fn check_number_theory(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Result<Confidence, VerifyFailure> {
    if let Some(res) = super::diophantine_v43_verify::check(ctx, step) {
        return res;
    }
    if let Some(res) = super::v43_sysopt_verify::check_number_theory(ctx, step) {
        return res;
    }
    super::number_theory::check(step)
}

/// Checks periodic trigonometric equation conclusions (`Obligation::TrigEquationProof`).
pub(super) fn check_trig_eq(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Result<Confidence, VerifyFailure> {
    let harmonic = super::harmonic::check(ctx, step);
    if matches!(harmonic, Ok(Confidence::Proved)) {
        return harmonic;
    }
    if let Some(Ok(conf)) = super::trig_v43_guarded_verify::check(ctx, step) {
        return Ok(conf);
    }
    if let Some(Ok(conf)) = super::trig_v43_eq_ext_verify::check_periodic(ctx, step) {
        return Ok(conf);
    }
    if let Some(Ok(conf)) = super::v43_trig_ext_verify::check_trig_eq(ctx, step) {
        return Ok(conf);
    }
    if let Some(Ok(conf)) = super::v43_sysopt_verify::check_trig_eq(ctx, step) {
        return Ok(conf);
    }
    harmonic
}

/// Checks periodic trigonometric inequality conclusions (`Obligation::TrigInequalityProof`).
pub(super) fn check_trig_ineq(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Result<Confidence, VerifyFailure> {
    let base = super::trig_eq_verify::check_inequality(ctx, step);
    if matches!(base, Ok(Confidence::Proved)) {
        return base;
    }
    let mut first_err = None;
    for res in [
        super::trig_v43_ineq_verify::check_periodic(ctx, step),
        super::v43_trig_ext_verify::check_trig_ineq(ctx, step),
    ] {
        match res {
            Some(Ok(conf)) => return Ok(conf),
            Some(Err(err)) if first_err.is_none() => first_err = Some(err),
            _ => {}
        }
    }
    first_err.map_or(base, Err)
}

/// Checks empty-set conclusions produced by v4.3.0 trigonometric solvers.
pub(super) fn check_no_solution(ctx: &VerificationContext<'_>, step: &Step) -> bool {
    super::trig_v43_guarded_verify::check_no_solution(ctx, step)
        || matches!(
            super::trig_v43_eq_ext_verify::check_no_solution(ctx, step),
            Some(Ok(Confidence::Proved))
        )
        || matches!(
            super::trig_v43_ineq_verify::check_no_solution(ctx, step),
            Some(Ok(Confidence::Proved))
        )
        || super::v43_trig_ext_verify::check_no_solution(ctx, step)
        || super::v43_sysopt_verify::check_no_solution(ctx, step)
}

/// Checks finite root-set conclusions produced by v4.3.0 inverse-trig and system solvers.
pub(super) fn check_roots(ctx: &VerificationContext<'_>, step: &Step) -> bool {
    super::trig_v43_eq_ext_verify::check_roots(ctx, step)
        || matches!(super::sys_v43_trans_verify::check(ctx, step), Some(Ok(_)))
        || super::v43_trig_ext_verify::check_roots(ctx, step)
        || super::v43_sysopt_verify::check_roots(ctx, step)
}

/// Checks v4.3.0 non-trig system no-solution conclusions before `ineq_sys_verify`.
pub(super) fn check_sys_no_solution(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Option<Result<Confidence, VerifyFailure>> {
    super::sys_v43_trans_verify::check(ctx, step)
}

/// Checks multivariable v4.3.0 non-trig, Diophantine, and trigonometric systems (`Obligation::NonlinearSystemProof`).
pub(super) fn check_system(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Option<Result<Confidence, VerifyFailure>> {
    let mut first_err = None;
    for res in [
        super::sys_v43_trans_verify::check(ctx, step),
        super::diophantine_v43_verify::check(ctx, step),
        super::trig_v43_systems_verify::check(ctx, step),
        super::v43_trig_ext_verify::check_system(ctx, step),
        super::v43_sysopt_verify::check_system(ctx, step),
    ] {
        match res {
            Some(Ok(conf)) => return Some(Ok(conf)),
            Some(Err(err)) if first_err.is_none() => first_err = Some(err),
            _ => {}
        }
    }
    first_err.map(Err)
}
