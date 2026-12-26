//! High-yield non-parametric 1-variable logarithmic, exponential, radical,
//! and absolute-value equation/inequality solver (`v43_lograd`).
//!
//! Strictly handles single-variable real relations (`syms.len() == 1`,
//! respecting `opts.target_var()`). Every emitted `Solution` is independently
//! verified via `crate::verify::verify` before returning.
#![forbid(unsafe_code)]

#[path = "v43_lograd_abs.rs"]
mod abs;
#[path = "v43_lograd_abs_bp.rs"]
mod abs_bp;
#[path = "v43_lograd_cells.rs"]
mod cells;
#[path = "v43_lograd_dom.rs"]
mod dom;
#[path = "v43_lograd_eval.rs"]
mod eval_num;
#[path = "v43_lograd_exp.rs"]
mod exp;
#[path = "v43_lograd_exp_homog.rs"]
mod exp_homog;
#[path = "v43_lograd_exp_sub.rs"]
mod exp_sub;
#[path = "v43_lograd_factored.rs"]
mod factored;
#[path = "v43_lograd_log.rs"]
mod log;
#[path = "v43_lograd_log_aux.rs"]
mod log_aux;
#[path = "v43_lograd_log_expand.rs"]
mod log_expand;
#[path = "v43_lograd_log_quad.rs"]
mod log_quad;
#[path = "v43_lograd_log_sub.rs"]
mod log_sub;
#[path = "v43_lograd_mono.rs"]
mod mono;
#[path = "v43_lograd_mono_dir.rs"]
mod mono_dir;
#[path = "v43_lograd_norm.rs"]
mod norm;
#[path = "v43_lograd_norm_log.rs"]
mod norm_log;
#[path = "v43_lograd_poly.rs"]
mod poly;
#[path = "v43_lograd_rad.rs"]
mod rad;
#[path = "v43_lograd_rad_multi.rs"]
mod rad_multi;
#[path = "v43_lograd_surd.rs"]
mod surd;

use crate::ast::{
    Expr, FuncKind, MathConst, MethodId, Opts, RelOp, Report, Solution, SymbolId, Unsupported,
};

use dom::{RawSet, build_cells_from_crits, eval_const_f64, finalize_solution};
use log::collect_endpoints;
use norm::presimplify;

const MAX_RECURSION_DEPTH: usize = 5;

/// Attempts to solve a single-variable real logarithmic, exponential, radical,
/// or absolute-value equation or inequality with independent TCB verification.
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
    let Expr::Rel(op, left, right) = input else {
        return Ok(None);
    };
    if *op == RelOp::Neq {
        return Ok(None);
    }
    let syms = input.free_symbols();
    let Some(var) = (syms.len() == 1).then(|| syms.into_iter().next()).flatten() else {
        return Ok(None);
    };
    if opts.target_var().is_some_and(|t| t != &var)
        || has_unsupported_node(input)
        || !has_lograd_feature(input, &var)
    {
        return Ok(None);
    }
    let (norm_l, norm_r) =
        log_expand::expand_shared_logs(&presimplify(left, &var), &presimplify(right, &var), &var);
    let Some((raw_set, rule, method)) = solve_sub(input, *op, &norm_l, &norm_r, &var, 0) else {
        return Ok(None);
    };
    // Re-filter endpoints directly against untouched original `input` whenever possible.
    let final_set =
        build_cells_from_crits(input, *op, left, right, &var, collect_endpoints(&raw_set))
            .unwrap_or(raw_set);
    Ok(finalize_solution(
        input, &var, *op, &final_set, rule, method,
    ))
}

/// Recursive dispatcher shared across `abs`, `factored`, `log`, `log_sub`,
/// `exp`, `rad`, `poly`, and `mono` routes.
fn solve_sub(
    raw_input: &Expr,
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
    depth: usize,
) -> Option<(RawSet, &'static str, MethodId)> {
    if depth > MAX_RECURSION_DEPTH {
        return None;
    }
    if !left.free_symbols().contains(var) && !right.free_symbols().contains(var) {
        return solve_constant_rel(op, left, right);
    }
    if let Some(res) = abs::try_solve_abs(raw_input, op, left, right, var, depth) {
        return Some(res);
    }
    if let Some(res) = factored::try_solve_factored(raw_input, op, left, right, var, depth) {
        return Some(res);
    }
    if let Some(res) = log::try_solve_log(raw_input, op, left, right, var, depth) {
        return Some(res);
    }
    if let Some(res) = log_sub::try_solve_log_sub(raw_input, op, left, right, var, depth) {
        return Some(res);
    }
    if let Some(res) = exp::try_solve_exp(raw_input, op, left, right, var, depth) {
        return Some(res);
    }
    if let Some(res) = rad::try_solve_rad(raw_input, op, left, right, var, depth) {
        return Some(res);
    }
    if let Some(set) = poly::solve_poly_or_rat(raw_input, op, left, right, var) {
        let (rule, method) = if op == RelOp::Eq {
            ("ineq_find_critical_points", MethodId::InequalitySignChart)
        } else {
            ("ineq_poly_sign_chart", MethodId::InequalitySignChart)
        };
        return Some((set, rule, method));
    }
    mono::try_solve_mono(raw_input, op, left, right, var)
}

fn solve_constant_rel(
    op: RelOp,
    left: &Expr,
    right: &Expr,
) -> Option<(RawSet, &'static str, MethodId)> {
    let lv = eval_const_f64(left)?;
    let rv = eval_const_f64(right)?;
    let d = lv - rv;
    let tol = 1e-10 * (1.0 + lv.abs() + rv.abs());
    let holds = match op {
        RelOp::Eq => d.abs() <= tol,
        RelOp::Neq => d.abs() > tol,
        RelOp::Lt => d < -tol,
        RelOp::Le => d <= tol,
        RelOp::Gt => d > tol,
        RelOp::Ge => d >= -tol,
    };
    let set = if holds {
        RawSet::all_reals()
    } else {
        RawSet::empty()
    };
    Some((set, "ineq_poly_sign_chart", MethodId::InequalitySignChart))
}

fn has_lograd_feature(expr: &Expr, var: &SymbolId) -> bool {
    match expr {
        Expr::Func(
            FuncKind::Log
            | FuncKind::Log10
            | FuncKind::Ln
            | FuncKind::Sqrt
            | FuncKind::Root
            | FuncKind::Abs,
            args,
        ) => args.iter().any(|a| a.free_symbols().contains(var)),
        Expr::Pow(_, exp) if exp.free_symbols().contains(var) => true,
        _ => expr.any_child(|c| has_lograd_feature(c, var)),
    }
}

fn has_unsupported_node(expr: &Expr) -> bool {
    match expr {
        Expr::Int(_) | Expr::Rat(_) | Expr::Symbol(_) => false,
        Expr::Const(MathConst::Pi | MathConst::E) => false,
        Expr::Const(MathConst::I | MathConst::Infinity) => true,
        Expr::Add(xs) | Expr::Mul(xs) => xs.iter().any(has_unsupported_node),
        Expr::Pow(b, e) | Expr::Rel(_, b, e) => has_unsupported_node(b) || has_unsupported_node(e),
        Expr::Func(
            FuncKind::Sqrt
            | FuncKind::Root
            | FuncKind::Abs
            | FuncKind::Ln
            | FuncKind::Log10
            | FuncKind::Log
            | FuncKind::Factorial
            | FuncKind::Mixed
            | FuncKind::Percent,
            args,
        ) => args.iter().any(has_unsupported_node),
        _ => true,
    }
}
