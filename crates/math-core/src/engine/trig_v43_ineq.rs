//! Extended v4.3.0 trigonometric and inverse-trigonometric inequality solver.
//!
//! Routes:
//! 1. Constant-trig-base log/exp/algebraic reduction (special angles & monotone bases).
//! 2. Inverse-trig inequalities (`trig(r*inv_trig(u))`, monotonic `f(A) op f(B)`,
//!    factored inv-trig + log + poly products).
//! 3. Boundedness contradictions and unique-point extrema locks.
//! 4. Single-trig-atom substitution (`sin`, `cos`, `tan`, `cot`, `sin +- cos`).
//! 5. Periodic unit-circle cell decomposition (`log_{trig}(trig)`, `sqrt(trig)`,
//!    products/quotients, auxiliary angles) and bounded-box mixed trig inequalities.

#![forbid(unsafe_code)]

#[path = "trig_v43_ineq_atom.rs"]
mod atom;
#[path = "trig_v43_ineq_atom_rw.rs"]
mod atom_rw;
#[path = "trig_v43_ineq_bound.rs"]
mod bound;
#[path = "trig_v43_ineq_cell.rs"]
mod cell;
#[path = "trig_v43_ineq_cell_eq.rs"]
mod cell_eq;
#[path = "trig_v43_ineq_cell_eq_ext.rs"]
mod cell_eq_ext;
#[path = "trig_v43_ineq_eval.rs"]
mod eval_num;
#[path = "trig_v43_ineq_ext.rs"]
mod ext;
#[path = "trig_v43_ineq_lift.rs"]
mod lift;
#[path = "trig_v43_ineq_mixed.rs"]
mod mixed;
#[path = "trig_v43_ineq_sub.rs"]
mod sub;
#[path = "trig_v43_ineq_sub_ext.rs"]
mod sub_ext;
#[path = "trig_v43_ineq_tsolve.rs"]
mod tsolve;
#[path = "trig_v43_ineq_tsolve_ext.rs"]
mod tsolve_ext;

use crate::ast::{Expr, Opts, RelOp, Report, Solution, Unsupported};

/// Attempts to solve an extended trigonometric or inverse-trigonometric inequality.
pub(crate) fn try_solve(
    input: &Expr,
    opts: &Opts,
) -> Result<Option<(Solution, Report)>, Unsupported> {
    if opts.allow_complex() {
        return Ok(None);
    }
    let Expr::Rel(op, left, right) = input else {
        return Ok(None);
    };
    if !matches!(op, RelOp::Lt | RelOp::Le | RelOp::Gt | RelOp::Ge) {
        return Ok(None);
    }
    let syms = input.free_symbols();
    let Some(var) = (syms.len() == 1).then(|| syms.into_iter().next()).flatten() else {
        return Ok(None);
    };
    if opts.target_var().is_some_and(|t| t != &var) || !eval_num::has_trig_or_inv(input) {
        return Ok(None);
    }
    if let Some(res) = sub::try_const_trig_reduce(input, *op, left, right, &var, opts)? {
        return Ok(Some(res));
    }
    if let Some(res) = sub::try_inv_trig(input, *op, left, right, &var, opts)? {
        return Ok(Some(res));
    }
    if let Some(res) = bound::try_bounded_ineq(input, *op, left, right, &var) {
        return Ok(Some(res));
    }
    if let Some(res) = atom::try_single_atom(input, *op, left, right, &var, opts)? {
        return Ok(Some(res));
    }
    if let Some(res) = cell::try_periodic_cells(input, *op, left, right, &var)? {
        return Ok(Some(res));
    }
    mixed::try_bounded_mixed(input, *op, left, right, &var, opts)
}
