//! v4.3.0 parametric transcendental (exponential, logarithmic, trigonometric) solver.
//!
//! Covers:
//! - Part A: Parametric case-split equations & inequalities for `target_var = x`
//!   (`Answer::Conditional` or uniform `PeriodicSet`/`PeriodicIntervalSet`), covering
//!   exponential, logarithmic, trigonometric, and inverse-trigonometric families.
//! - Part B: Parametric transcendental quantifiers (`forall_rel`, `exists_rel`,
//!   `nexists_rel`, `exists_uniq_rel`), bounded-interval trigonometric root-count
//!   (`card_set`), and extremum-threshold queries solving for a single parameter
//!   (`Answer::IntervalSet` / `Answer::RootSet` / `Answer::NoSolution`).
//!
//! Independently verified by `verify::param_v43_trans_verify`.
#![forbid(unsafe_code)]

#[path = "param_v43_trans_build.rs"]
mod build;
#[path = "param_v43_trans_build_dom.rs"]
mod build_dom;
#[path = "param_v43_trans_exp_atom.rs"]
mod exp_atom;
#[path = "param_v43_trans_exp_cells.rs"]
mod exp_cells;
#[path = "param_v43_trans_exp_lift.rs"]
mod exp_lift;
#[path = "param_v43_trans_exp_quad.rs"]
mod exp_quad;
#[path = "param_v43_trans_exp.rs"]
mod exp_split;
#[path = "param_v43_trans_log_ext.rs"]
mod log_ext;
#[path = "param_v43_trans_log.rs"]
mod log_split;
#[path = "param_v43_trans_log_varbase.rs"]
mod log_varbase;
#[path = "param_v43_trans_query.rs"]
mod query;
#[path = "param_v43_trans_query_alg.rs"]
mod query_alg;
#[path = "param_v43_trans_query_eval.rs"]
mod query_eval;
#[path = "param_v43_trans_query_parse.rs"]
mod query_parse;
#[path = "param_v43_trans_query_sub.rs"]
mod query_sub;
#[path = "param_v43_trans_query_sub_exp.rs"]
mod query_sub_exp;
#[path = "param_v43_trans_query_sub_trig.rs"]
mod query_sub_trig;
#[path = "param_v43_trans_roots.rs"]
mod roots;
#[path = "param_v43_trans_trig_angle.rs"]
mod trig_angle;
#[path = "param_v43_trans_trig_extra.rs"]
mod trig_extra;
#[path = "param_v43_trans_trig_quad.rs"]
mod trig_quad;
#[path = "param_v43_trans_trig_quad_lift.rs"]
mod trig_quad_lift;
#[path = "param_v43_trans_trig.rs"]
mod trig_split;
#[path = "param_v43_trans_util.rs"]
mod util;

use crate::ast::{Expr, Opts, Report, Solution, SymbolId, Unsupported};

/// Attempts to solve a parametric transcendental quantifier/root-count query
/// or a parametric transcendental case-split equation/inequality.
#[allow(dead_code)]
pub(crate) fn try_solve(
    input: &Expr,
    opts: &Opts,
) -> Result<Option<(Solution, Report)>, Unsupported> {
    if let Some(res) = try_solve_quantifier(input, opts)? {
        return Ok(Some(res));
    }
    try_solve_parametric(input, opts)
}

/// Attempts Part B parametric transcendental quantifier / root-count / opt-threshold queries.
pub(crate) fn try_solve_quantifier(
    input: &Expr,
    opts: &Opts,
) -> Result<Option<(Solution, Report)>, Unsupported> {
    if opts_blocked(opts) || !query::is_query_candidate(input) {
        return Ok(None);
    }
    query::try_solve_query(input, opts)
}

/// Attempts Part A parametric transcendental case-split equations & inequalities.
pub(crate) fn try_solve_parametric(
    input: &Expr,
    opts: &Opts,
) -> Result<Option<(Solution, Report)>, Unsupported> {
    if opts_blocked(opts) {
        return Ok(None);
    }
    try_solve_part_a(input, opts)
}

fn opts_blocked(opts: &Opts) -> bool {
    opts.allow_complex()
        || opts.deriv_order().is_some()
        || opts.area_mode()
        || opts.analysis_mode().is_some()
        || opts.method().is_some()
}

fn try_solve_part_a(input: &Expr, opts: &Opts) -> Result<Option<(Solution, Report)>, Unsupported> {
    let Some((var, param)) = detect_var_and_param(input, opts.target_var()) else {
        return Ok(None);
    };
    if let Some(res) = trig_split::try_solve_trig(input, &var, &param)? {
        return Ok(Some(res));
    }
    if let Some(res) = exp_split::try_solve_exp(input, &var, &param)? {
        return Ok(Some(res));
    }
    log_split::try_solve_log(input, &var, &param)
}

fn detect_var_and_param(
    input: &Expr,
    target_var: Option<&SymbolId>,
) -> Option<(SymbolId, SymbolId)> {
    if !matches!(input, Expr::Rel(..)) {
        return None;
    }
    let syms = input.free_symbols();
    if syms.len() != 2 {
        return None;
    }
    let var = match target_var {
        Some(v) if syms.contains(v) => v.clone(),
        Some(_) => return None,
        None => {
            let x = SymbolId::new("x");
            if syms.contains(&x) && !syms.iter().any(|s| matches!(s.as_str(), "y" | "z" | "w")) {
                x
            } else {
                return None;
            }
        }
    };
    let param = syms.into_iter().find(|s| s != &var)?;
    Some((var, param))
}
