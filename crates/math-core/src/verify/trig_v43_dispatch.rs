//! Dispatch helper chaining independent v4.3.0 trigonometric TCB verifiers.

#![forbid(unsafe_code)]

use crate::ast::{Confidence, Step, VerifyFailure};

use super::obligations::VerificationContext;

/// Checks interval-bounded trig, `set_builder`, `eval_where`, embedded-`Deriv`, trig-ineq, and `opt_v43` steps.
pub(super) fn check_interval(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Option<Result<Confidence, VerifyFailure>> {
    super::trig_v43_interval_verify::check(ctx, step)
        .or_else(|| super::eval_where_v43_verify::check(ctx, step))
        .or_else(|| super::trig_v43_ineq_verify::check_interval(ctx, step))
        .or_else(|| super::opt_v43_verify::check(ctx, step))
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
    if let Some(res) = super::trig_v43_ineq_verify::check_periodic(ctx, step) {
        return res;
    }
    base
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
}

/// Checks finite root-set conclusions produced by v4.3.0 inverse-trig and system solvers.
pub(super) fn check_roots(ctx: &VerificationContext<'_>, step: &Step) -> bool {
    super::trig_v43_eq_ext_verify::check_roots(ctx, step)
        || matches!(super::sys_v43_trans_verify::check(ctx, step), Some(Ok(_)))
}

/// Checks v4.3.0 non-trig system no-solution conclusions before `ineq_sys_verify`.
pub(super) fn check_sys_no_solution(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Option<Result<Confidence, VerifyFailure>> {
    super::sys_v43_trans_verify::check(ctx, step)
}

/// Checks multivariable v4.3.0 non-trig and trigonometric systems (`Obligation::NonlinearSystemProof`).
pub(super) fn check_system(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Option<Result<Confidence, VerifyFailure>> {
    super::sys_v43_trans_verify::check(ctx, step)
        .or_else(|| super::trig_v43_systems_verify::check(ctx, step))
}
