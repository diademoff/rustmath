//! Extended non-parametric trigonometric solver (v4.3):
//! 1. 1-variable pure periodic equations (linearization, sum-to-product,
//!    `sin +- cos` substitution, tangent identities, single-atom `MsPoly`,
//!    bivariate `(sin, cos)` factoring, Weierstrass `t = tan(u/2)`).
//! 2. 1-variable boundedness, Cauchy-Schwarz extrema-lock, guarded periodic
//!    (radical/abs/exp/log), complementary inv-trig, and finite-domain equations.
//! 3. 1-variable periodic & finite-domain trigonometric inequalities.
//! 4. 1-variable restricted/side-guarded and 2-variable trigonometric systems.

#![forbid(unsafe_code)]

#[path = "v43_trig_ext_bounded.rs"]
mod bounded;
#[path = "v43_trig_ext_build.rs"]
mod build;
#[path = "v43_trig_ext_common.rs"]
mod common;
#[path = "v43_trig_ext_comp.rs"]
mod comp;
#[path = "v43_trig_ext_eval.rs"]
mod eval;
#[path = "v43_trig_ext_finite.rs"]
mod finite;
#[path = "v43_trig_ext_fold.rs"]
mod fold;
#[path = "v43_trig_ext_guarded.rs"]
mod guarded;
#[path = "v43_trig_ext_guarded_rad.rs"]
mod guarded_rad;
#[path = "v43_trig_ext_ineq.rs"]
mod ineq;
#[path = "v43_trig_ext_ineq_box.rs"]
mod ineq_box;
#[path = "v43_trig_ext_ms.rs"]
mod ms;
#[path = "v43_trig_ext_ms_poly.rs"]
mod ms_poly;
#[path = "v43_trig_ext_nested.rs"]
mod nested;
#[path = "v43_trig_ext_poly.rs"]
mod poly;
#[path = "v43_trig_ext_poly_lin.rs"]
mod poly_lin;
#[path = "v43_trig_ext_poly_sc.rs"]
mod poly_sc;
#[path = "v43_trig_ext_poly_sub.rs"]
mod poly_sub;
#[path = "v43_trig_ext_poly_tan.rs"]
mod poly_tan;
#[path = "v43_trig_ext_poly_weier.rs"]
mod poly_weier;
#[path = "v43_trig_ext_range.rs"]
mod range;
#[path = "v43_trig_ext_sys.rs"]
mod sys;
#[path = "v43_trig_ext_sys1.rs"]
mod sys1;
#[path = "v43_trig_ext_sys_extra.rs"]
mod sys_extra;
#[path = "v43_trig_ext_sys_uv.rs"]
mod sys_uv;

use crate::ast::{Confidence, Expr, Opts, RelOp, Report, Solution, SymbolId, Unsupported};

use common::has_trig_or_inv;
use eval::{build_periodic_sol, finalize_verified};

/// Attempts to solve a non-parametric trigonometric equation, inequality, or system
/// over `R`, returning a TCB-verified `(Solution, Report)` only when `verify()` passes.
pub(crate) fn try_solve(
    input: &Expr,
    opts: &Opts,
) -> Result<Option<(Solution, Report)>, Unsupported> {
    if opts.allow_complex()
        || opts.deriv_order().is_some()
        || opts.area_mode()
        || opts.analysis_mode().is_some()
        || opts.method().is_some()
    {
        return Ok(None);
    }
    if !has_trig_or_inv(input) {
        return Ok(None);
    }
    let syms: Vec<SymbolId> = input.free_symbols().into_iter().collect();
    if syms.is_empty() || syms.len() > 2 {
        return Ok(None);
    }
    if let Some(target) = opts.target_var()
        && (syms.len() != 1 || syms[0] != *target)
    {
        return Ok(None);
    }
    if let Some(sys_vars) = opts.system_vars()
        && sys_vars != syms.as_slice()
    {
        return Ok(None);
    }
    let candidate = match input {
        Expr::System(_) if syms.len() == 1 => sys1::try_solve_sys1(input, &syms[0]),
        Expr::System(_) if syms.len() == 2 => sys::try_solve_sys2(input, &syms),
        Expr::Rel(RelOp::Eq, _, _) if syms.len() == 1 => solve_univar_eq(input, &syms[0]),
        Expr::Rel(RelOp::Lt | RelOp::Le | RelOp::Gt | RelOp::Ge, _, _) if syms.len() == 1 => {
            ineq::try_solve_ineq(input, &syms[0])
        }
        _ => None,
    };
    Ok(candidate.and_then(finalize_verified))
}

fn solve_univar_eq(input: &Expr, var: &SymbolId) -> Option<Solution> {
    if let Some(fams) = poly::solve_periodic_eq(input, var) {
        let sol = build_periodic_sol(input, var, &fams, "trig_eq_basic", Confidence::Proved);
        if let Some((verified, _)) = finalize_verified(sol) {
            return Some(verified);
        }
    }
    bounded::try_solve_bounded(input, var)
        .or_else(|| guarded::try_solve_guarded(input, var))
        .or_else(|| finite::try_solve_finite_eq(input, var))
}
