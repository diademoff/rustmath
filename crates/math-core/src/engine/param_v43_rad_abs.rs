//! v4.3.0 parametric radical and absolute-value solver entrypoint.
//!
//! Dispatches two complementary families:
//! - Part B: Quantifier, cardinality, implication, symmetry, and 2D intersection
//!   queries solving FOR a free parameter (`Answer::IntervalSet` / `RootSet` / `NoSolution`).
//! - Part A: Parametric radical & absolute-value equations/inequalities with
//!   explicit `target_var = x` (`Answer::Conditional` case split over one parameter).
//!
//! Independently verified by `verify::param_v43_rad_abs_verify`.
#![forbid(unsafe_code)]

#[path = "param_v43_rad_abs_bipoly.rs"]
mod bipoly;
#[path = "param_v43_rad_abs_crit.rs"]
mod crit;
#[path = "param_v43_rad_abs_crit_rad.rs"]
mod crit_rad;
#[path = "param_v43_rad_abs_eval_poly.rs"]
mod eval_poly;
#[path = "param_v43_rad_abs_eval_rad.rs"]
mod eval_rad;
#[path = "param_v43_rad_abs_eval_x.rs"]
mod eval_x;
#[path = "param_v43_rad_abs_ir.rs"]
mod ir;
#[path = "param_v43_rad_abs_num.rs"]
mod num;
#[path = "param_v43_rad_abs_parse.rs"]
mod parse;
#[path = "param_v43_rad_abs_parse_2d.rs"]
mod parse_2d;
#[path = "param_v43_rad_abs_parse_2d_ext.rs"]
mod parse_2d_ext;
#[path = "param_v43_rad_abs_parse_expr.rs"]
mod parse_expr;
#[path = "param_v43_rad_abs_parse_set.rs"]
mod parse_set;
#[path = "param_v43_rad_abs_query.rs"]
mod query;
#[path = "param_v43_rad_abs_set.rs"]
mod set;
#[path = "param_v43_rad_abs_split.rs"]
mod split;
#[path = "param_v43_rad_abs_split_build.rs"]
mod split_build;
#[path = "param_v43_rad_abs_split_dom.rs"]
mod split_dom;
#[path = "param_v43_rad_abs_split_eval.rs"]
mod split_eval;

use crate::ast::{Expr, Opts, Report, Solution, Unsupported};

/// Attempts to solve a parametric radical or absolute-value query or case-split problem.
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
    if let Some(task) = parse::parse_query(input, opts.target_var())
        && let Some(res) = query::solve_query(input, &task)?
    {
        return Ok(Some(res));
    }
    if let Some(var) = infer_split_var(input, opts.target_var())
        && let Some(res) = split::try_solve_split(input, &var)?
    {
        return Ok(Some(res));
    }
    Ok(None)
}

fn infer_split_var(
    input: &Expr,
    target_var: Option<&crate::ast::SymbolId>,
) -> Option<crate::ast::SymbolId> {
    if let Some(v) = target_var {
        return Some(v.clone());
    }
    let syms = parse::math_free_symbols(input);
    if syms.len() != 2 {
        return None;
    }
    let x = crate::ast::SymbolId::new("x");
    if syms.contains(&x) && !syms.iter().any(|s| matches!(s.as_str(), "y" | "z" | "w")) {
        Some(x)
    } else {
        None
    }
}
