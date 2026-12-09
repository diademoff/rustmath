//! Power-base exponential and same-base logarithmic inequality comparisons.

use core::cmp::Ordering;

use crate::ast::{Constraint, Expr, MathConst, RelOp, SymbolId, Unsupported};
use crate::canon::canon;
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use super::ineq_extra::{
    finish, flip_op, holds, intervals_from_checks, relation, roots_of, sorted_roots,
};
use super::ineq_trans::base_order;
use super::kernels::KernelOutcome;
use super::transcendental_eq::is_valid_base;

/// Returns `(p, q)` such that `left = g^p` and `right = g^q` for a real base `g > 1`.
pub(super) fn common_gt_one_exponents(left: &Expr, right: &Expr) -> Option<(i64, i64)> {
    if matches!(left, Expr::Const(MathConst::E)) && matches!(right, Expr::Const(MathConst::E)) {
        return Some((1, 1));
    }
    let rl = crate::canon::eval::as_rat(&canon(left).ok()?)?;
    let rr = crate::canon::eval::as_rat(&canon(right).ok()?)?;
    if !rl.is_positive() || rl.is_one() || !rr.is_positive() || rr.is_one() {
        return None;
    }
    let (a, sl) = normalize_gt_one(&rl)?;
    let (b, sr) = normalize_gt_one(&rr)?;
    if a == b {
        return Some((sl, sr));
    }
    if let Some(k) = rat_power_exp(&a, &b) {
        return Some((sl * k, sr));
    }
    if let Some(k) = rat_power_exp(&b, &a) {
        return Some((sl, sr * k));
    }
    let ai = a.is_integer().then(|| a.numer().to_i64()).flatten()?;
    let bi = b.is_integer().then(|| b.numer().to_i64()).flatten()?;
    for g in 2..=32_i64 {
        if let (Some(p), Some(q)) = (int_log_exact(ai, g), int_log_exact(bi, g)) {
            return Some((sl * p, sr * q));
        }
    }
    None
}

fn normalize_gt_one(value: &Rat) -> Option<(Rat, i64)> {
    if *value > Rat::one() {
        Some((value.clone(), 1))
    } else {
        Some((Rat::one().checked_div(value).ok()?, -1))
    }
}

fn rat_power_exp(target: &Rat, base: &Rat) -> Option<i64> {
    let mut acc = base.clone();
    for k in 2..=12_i64 {
        acc = acc.checked_mul(base).ok()?;
        if acc == *target {
            return Some(k);
        }
    }
    None
}

fn int_log_exact(value: i64, base: i64) -> Option<i64> {
    let mut acc = 1_i64;
    for k in 1..=12_i64 {
        acc = acc.checked_mul(base)?;
        if acc == value {
            return Some(k);
        }
        if acc > value {
            return None;
        }
    }
    None
}

/// Solves `b1^e1 op b2^e2` when `b1 = g^p` and `b2 = g^q` for a real base `g > 1`.
pub(super) fn exp_power_bases(
    current: &Expr,
    op: RelOp,
    base_l: &Expr,
    exp_l: &Expr,
    base_r: &Expr,
    exp_r: &Expr,
    var: &SymbolId,
) -> Result<Option<KernelOutcome>, Unsupported> {
    if !is_valid_base(base_l) || !is_valid_base(base_r) {
        return Ok(None);
    }
    let Some((p, q)) = common_gt_one_exponents(base_l, base_r) else {
        return Ok(None);
    };
    let diff_expr = Expr::add(vec![
        Expr::mul(vec![Expr::int(p), exp_l.clone()]),
        Expr::mul(vec![Expr::int(-q), exp_r.clone()]),
    ]);
    let Some(diff) = UniPoly::from_expr(&diff_expr, var)? else {
        return Ok(None);
    };
    let critical = sorted_roots(roots_of(&diff)?)?;
    let check = |point: &QuadSurd| Ok(holds(op, diff.eval_surd(point)?.sign_real()?));
    let intervals = intervals_from_checks(&critical, check, check)?;
    finish(current, var, intervals, Vec::new())
}

/// Solves `log_b(A) op log_b(B)` with matching valid base `b`.
pub(super) fn same_base_log(
    current: &Expr,
    problem: &Expr,
    op: RelOp,
    left_arg: &Expr,
    right_arg: &Expr,
    base: &Expr,
    var: &SymbolId,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some((original_op, _, _)) = relation(problem) else {
        return Ok(None);
    };
    if !is_valid_base(base) {
        return Ok(None);
    }
    let Some(poly_l) = UniPoly::from_expr(left_arg, var)? else {
        return Ok(None);
    };
    let Some(poly_r) = UniPoly::from_expr(right_arg, var)? else {
        return Ok(None);
    };
    let Some(order) = base_order(base)? else {
        return Ok(None);
    };
    let diff_expr = Expr::add(vec![
        left_arg.clone(),
        Expr::mul(vec![Expr::int(-1), right_arg.clone()]),
    ]);
    let Some(diff) = UniPoly::from_expr(&diff_expr, var)? else {
        return Ok(None);
    };
    let mut critical = roots_of(&poly_l)?;
    critical.extend(roots_of(&poly_r)?);
    critical.extend(roots_of(&diff)?);
    let critical = sorted_roots(critical)?;
    let effective = if order == Ordering::Greater {
        op
    } else {
        flip_op(op)
    };
    let check = |point: &QuadSurd| -> Result<bool, Unsupported> {
        let vl = poly_l.eval_surd(point)?;
        let vr = poly_r.eval_surd(point)?;
        if vl.sign_real()? != Ordering::Greater || vr.sign_real()? != Ordering::Greater {
            return Ok(false);
        }
        Ok(holds(effective, vl.checked_sub(&vr)?.sign_real()?))
    };
    let intervals = intervals_from_checks(&critical, check, check)?;
    let chart_points = super::m2_sign_chart::points_of(critical.iter().cloned());
    let chart_guards = vec![
        Constraint::positive(left_arg.clone()),
        Constraint::positive(right_arg.clone()),
    ];
    let result = finish(current, var, intervals, chart_guards.clone())?;
    super::m2_sign_chart::attach(
        result,
        problem,
        var,
        original_op,
        chart_points,
        &chart_guards,
    )
}
