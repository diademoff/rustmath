//! Exact v4.3.0 solver for transcendental, radical, symmetric, constrained,
//! integer-domain, and progression systems (independently verified by
//! `verify::sys_v43_trans_verify`).
#![forbid(unsafe_code)]

use std::cell::Cell;

use crate::ast::{Expr, Opts, Report, Solution, Unsupported};
use crate::verify::verify;

#[path = "sys_v43_constrained.rs"]
mod constrained;
#[path = "sys_v43_eval.rs"]
mod eval;
#[path = "sys_v43_gp.rs"]
mod gp;
#[path = "sys_v43_gp_chain.rs"]
mod gp_chain;
#[path = "sys_v43_guards.rs"]
mod guards;
#[path = "sys_v43_helpers.rs"]
mod helpers;
#[path = "sys_v43_int_box.rs"]
mod int_box;
#[path = "sys_v43_int_div.rs"]
mod int_div;
#[path = "sys_v43_log_exp.rs"]
mod log_exp;
#[path = "sys_v43_log_exp_ext.rs"]
mod log_exp_ext;
#[path = "sys_v43_log_exp_rw.rs"]
mod log_exp_rw;
#[path = "sys_v43_log_exp_varbase.rs"]
mod log_exp_varbase;
#[path = "sys_v43_rad_atoms.rs"]
mod rad_atoms;
#[path = "sys_v43_rad_sym.rs"]
mod rad_sym;
#[path = "sys_v43_side_ineq.rs"]
mod side_ineq;
#[path = "sys_v43_sym_poly.rs"]
mod sym_poly;
#[path = "sys_v43_sym_sos.rs"]
mod sym_sos;

const MAX_RECURSION_DEPTH: usize = 3;

thread_local! {
    static ACTIVE_DEPTH: Cell<usize> = const { Cell::new(0) };
}

struct DepthGuard;

impl DepthGuard {
    fn enter() -> Option<Self> {
        ACTIVE_DEPTH.with(|cell| {
            let cur = cell.get();
            if cur >= MAX_RECURSION_DEPTH {
                return None;
            }
            cell.set(cur + 1);
            Some(Self)
        })
    }
}

impl Drop for DepthGuard {
    fn drop(&mut self) {
        ACTIVE_DEPTH.with(|cell| {
            let cur = cell.get();
            cell.set(cur.saturating_sub(1));
        });
    }
}

/// Attempts v4.3.0 transcendental, radical, symmetric, constrained, integer,
/// and progression system routes and returns an independently verified solution.
pub(crate) fn try_solve(
    input: &Expr,
    opts: &Opts,
) -> Result<Option<(Solution, Report)>, Unsupported> {
    if opts.allow_complex()
        || opts.deriv_order().is_some()
        || opts.area_mode()
        || opts.analysis_mode().is_some()
        || opts.method().is_some()
        || input.contains_opaque()
        || guards::contains_trig(input)
    {
        return Ok(None);
    }
    let Expr::System(items) = input else {
        return Ok(None);
    };
    if !(2..=14).contains(&items.len()) {
        return Ok(None);
    }
    let Some(_guard) = DepthGuard::enter() else {
        return Ok(None);
    };
    let routes = [
        constrained::try_solve_constrained(input, items, opts)?,
        gp::try_solve_series_sys(input, items, opts)?,
        log_exp::try_solve_log_exp(input, items, opts)?,
        rad_sym::try_solve_rad_sym(input, items, opts)?,
    ];
    for candidate in routes {
        if let Some(res) = accept_if_verified(candidate) {
            return Ok(Some(res));
        }
    }
    Ok(None)
}

fn accept_if_verified(candidate: Option<Solution>) -> Option<(Solution, Report)> {
    let solution = candidate?;
    let report = verify(&solution);
    report.passed().then_some((solution, report))
}
