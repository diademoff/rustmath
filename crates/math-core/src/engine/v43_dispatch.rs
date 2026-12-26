//! Dispatch helpers for v4.3.0 pre-solve, assumption-system fallback, and general fallback routes.
#![forbid(unsafe_code)]

use crate::ast::{Expr, Opts, Report, Solution, Unsupported};

/// Runs v4.3.0 pre-solve routes before general M1–M4 pre-dispatch.
pub(super) fn pre_solve_v43(
    input: &Expr,
    opts: &Opts,
) -> Result<Option<(Solution, Report)>, Unsupported> {
    if let Ok(Some(res)) = super::area_v43_region::try_solve(input, opts) {
        return Ok(Some(res));
    }
    if let Ok(Some(res)) = super::diophantine_v43::try_solve_pre(input, opts) {
        return Ok(Some(res));
    }
    if let Ok(Some(res)) = super::param_v43_quad::try_solve_quantifier(input, opts) {
        return Ok(Some(res));
    }
    if let Ok(Some(res)) = super::param_v43_trans::try_solve_quantifier(input, opts) {
        return Ok(Some(res));
    }
    if let Ok(Some(res)) = super::param_v43_sys_deriv::try_solve(input, opts) {
        return Ok(Some(res));
    }
    if let Ok(Some(res)) = super::v43_param_ext::try_solve_pre(input, opts) {
        return Ok(Some(res));
    }
    if let Ok(Some(res)) = super::v43_sysopt::try_solve_pre(input, opts) {
        return Ok(Some(res));
    }
    Ok(None)
}

/// Runs v4.3.0 fallbacks when `system_assumptions` rejects a non-pure-relation system.
pub(super) fn assumption_fallback_v43(input: &Expr, opts: &Opts) -> Option<(Solution, Report)> {
    if let Ok(Some(res)) = super::sys_v43_trans::try_solve(input, opts) {
        return Some(res);
    }
    if let Ok(Some(res)) = super::diophantine_v43::try_solve(input, opts) {
        return Some(res);
    }
    if let Ok(Some(res)) = super::v43_trig_ext::try_solve(input, opts) {
        return Some(res);
    }
    if let Ok(Some(res)) = super::v43_sysopt::try_solve(input, opts) {
        return Some(res);
    }
    if let Ok(Some(res)) = super::param_v43_rad_abs::try_solve(input, opts) {
        return Some(res);
    }
    if let Ok(Some(res)) = super::param_v43_quad::try_solve_parametric(input, opts) {
        return Some(res);
    }
    if let Ok(Some(res)) = super::param_v43_trans::try_solve_parametric(input, opts) {
        return Some(res);
    }
    super::v43_param_ext::try_solve_parametric(input, opts)
        .ok()
        .flatten()
}

/// Runs v4.3.0 fallbacks after M1–M4 kernels return `OutOfScope` or `NeedsAssumption`.
pub(super) fn fallback_v43(input: &Expr, opts: &Opts) -> Option<(Solution, Report)> {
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
    if let Ok(Some(res)) = super::v43_trig_ext::try_solve(input, opts) {
        return Some(res);
    }
    if let Ok(Some(res)) = super::v43_lograd::try_solve(input, opts) {
        return Some(res);
    }
    if let Ok(Some(res)) = super::v43_sysopt::try_solve(input, opts) {
        return Some(res);
    }
    if let Ok(Some(res)) = super::param_v43_quad::try_solve_parametric(input, opts) {
        return Some(res);
    }
    if let Ok(Some(res)) = super::param_v43_rad_abs::try_solve(input, opts) {
        return Some(res);
    }
    if let Ok(Some(res)) = super::param_v43_trans::try_solve_parametric(input, opts) {
        return Some(res);
    }
    if let Ok(Some(res)) = super::v43_param_ext::try_solve_parametric(input, opts) {
        return Some(res);
    }
    super::sos_quad_eq::try_solve(input, opts).ok().flatten()
}
