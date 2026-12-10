//! Power-base exponential and same-base logarithmic inequality comparisons.

use core::cmp::Ordering;

use crate::ast::{Constraint, Expr, FuncKind, MathConst, RelOp, SymbolId, Unsupported};
use crate::canon::canon;
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use super::ineq_extra::{
    finish, flip_op, holds, intervals_from_checks, relation, roots_of, sorted_roots,
};
use super::ineq_trans::base_order;
use super::kernels::KernelOutcome;
use super::poly_extract::rat_expr;
use super::transcendental_eq::is_valid_base;

/// Returns `(p, q)` such that `left = g^p` and `right = g^q` for a real base `g > 1`.
pub(super) fn common_gt_one_exponents(left: &Expr, right: &Expr) -> Option<(i64, i64)> {
    if matches!(left, Expr::Const(MathConst::E)) && matches!(right, Expr::Const(MathConst::E)) {
        return Some((1, 1));
    }
    if let Some(pair) = reciprocal_pi_exponents(left, right) {
        return Some(pair);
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

fn reciprocal_pi_exponents(left: &Expr, right: &Expr) -> Option<(i64, i64)> {
    let lo_pi = Rat::new(
        crate::num::Int::from_i64(314),
        crate::num::Int::from_i64(100),
    )
    .ok()?;
    let hi_pi = Rat::new(
        crate::num::Int::from_i64(315),
        crate::num::Int::from_i64(100),
    )
    .ok()?;
    if let (Some((c1, p1)), Some((c2, p2))) = (pi_power_scale(left), pi_power_scale(right))
        && p1 == -p2
        && c1.is_positive()
        && c1.checked_mul(&c2).ok() == Some(Rat::one())
    {
        if p1 == 1 {
            if c1.checked_mul(&lo_pi).ok()? > Rat::one() {
                return Some((1, -1));
            }
            if c1.checked_mul(&hi_pi).ok()? < Rat::one() {
                return Some((-1, 1));
            }
        } else if p2 == 1 {
            if c2.checked_mul(&lo_pi).ok()? > Rat::one() {
                return Some((-1, 1));
            }
            if c2.checked_mul(&hi_pi).ok()? < Rat::one() {
                return Some((1, -1));
            }
        }
    }
    None
}

fn pi_power_scale(expr: &Expr) -> Option<(Rat, i8)> {
    let c = canon(expr).ok()?;
    if matches!(c, Expr::Const(MathConst::Pi)) {
        return Some((Rat::one(), 1));
    }
    if let Expr::Pow(b, e) = &c
        && matches!(b.as_ref(), Expr::Const(MathConst::Pi))
        && matches!(e.as_ref(), Expr::Int(v) if v.to_i64() == Some(-1))
    {
        return Some((Rat::one(), -1));
    }
    let Expr::Mul(items) = c else {
        return None;
    };
    let (mut coeff, mut pi_pow) = (Rat::one(), 0i8);
    for item in items {
        if matches!(item, Expr::Const(MathConst::Pi)) && pi_pow == 0 {
            pi_pow = 1;
        } else if let Expr::Pow(b, e) = &item
            && matches!(b.as_ref(), Expr::Const(MathConst::Pi))
            && matches!(e.as_ref(), Expr::Int(v) if v.to_i64() == Some(-1))
            && pi_pow == 0
        {
            pi_pow = -1;
        } else {
            coeff = coeff
                .checked_mul(&crate::canon::eval::as_rat(&item)?)
                .ok()?;
        }
    }
    (pi_pow != 0).then_some((coeff, pi_pow))
}

/// Parses `a * log_b(arg) + c op d` into `(eff_op, arg, base, (d - c) / a)`.
pub(super) fn affine_single_log(
    op: RelOp,
    left: &Expr,
    right: &Expr,
) -> Option<(RelOp, Expr, Expr, Expr)> {
    let mut terms = Vec::new();
    flatten_add_signed(left, 1, &mut terms);
    flatten_add_signed(right, -1, &mut terms);
    let mut found: Option<(Rat, Expr, Expr)> = None;
    let mut const_sum = Rat::zero();
    for (sign, term) in terms {
        if term.free_symbols().is_empty() {
            let val = crate::canon::eval::as_rat(&canon(term).ok()?)?;
            let signed = if sign < 0 { val.neg_val() } else { val };
            const_sum = const_sum.checked_add(&signed).ok()?;
            continue;
        }
        let (coeff, arg, base) = scaled_log_term(term)?;
        if !is_valid_base(&base) {
            return None;
        }
        let eff = if sign < 0 { coeff.neg_val() } else { coeff };
        match &mut found {
            None => found = Some((eff, arg, base)),
            Some((ec, ea, eb)) if *ea == arg && *eb == base => {
                *ec = ec.checked_add(&eff).ok()?;
            }
            _ => return None,
        }
    }
    let (coeff, arg, base) = found?;
    if coeff.is_zero() {
        return None;
    }
    let rhs = const_sum.neg_val().checked_div(&coeff).ok()?;
    let eff_op = if coeff.is_negative() { flip_op(op) } else { op };
    Some((eff_op, arg, base, rat_expr(&rhs)))
}

fn scaled_log_term(expr: &Expr) -> Option<(Rat, Expr, Expr)> {
    if let Some((arg, base)) = log_node(expr) {
        return Some((Rat::one(), arg, base));
    }
    let Expr::Mul(items) = expr else {
        return None;
    };
    let (mut coeff, mut found) = (Rat::one(), None);
    for item in items {
        if let Some(r) = crate::canon::eval::as_rat(item) {
            coeff = coeff.checked_mul(&r).ok()?;
        } else if found.is_none()
            && let Some(pair) = log_node(item)
        {
            found = Some(pair);
        } else {
            return None;
        }
    }
    let (arg, base) = found?;
    Some((coeff, arg, base))
}

fn log_node(expr: &Expr) -> Option<(Expr, Expr)> {
    match expr {
        Expr::Func(FuncKind::Ln, args) if args.len() == 1 => {
            Some((args[0].clone(), Expr::Const(MathConst::E)))
        }
        Expr::Func(FuncKind::Log10, args) if args.len() == 1 => {
            Some((args[0].clone(), Expr::int(10)))
        }
        Expr::Func(FuncKind::Log, args) if args.len() == 2 => {
            Some((args[0].clone(), args[1].clone()))
        }
        _ => None,
    }
}

fn flatten_add_signed<'a>(expr: &'a Expr, sign: i8, out: &mut Vec<(i8, &'a Expr)>) {
    match expr {
        Expr::Add(items) => {
            for item in items {
                flatten_add_signed(item, sign, out);
            }
        }
        other => out.push((sign, other)),
    }
}

/// Solves `log_b(|p(x)|) op k` for rational `b^k > 0` and polynomial `p(x)`.
#[allow(clippy::too_many_arguments)]
pub(super) fn abs_log_ineq(
    current: &Expr,
    problem: &Expr,
    op: RelOp,
    original_op: RelOp,
    inner: &Expr,
    base: &Expr,
    constant: &Expr,
    var: &SymbolId,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some(poly) = UniPoly::from_expr(inner, var)? else {
        return Ok(None);
    };
    let Some(bound) = QuadSurd::try_from_expr(&canon(&Expr::pow(base.clone(), constant.clone()))?)?
    else {
        return Ok(None);
    };
    if !bound.b().is_zero() {
        return Ok(None);
    }
    let Some(order) = base_order(base)? else {
        return Ok(None);
    };
    let mut critical = roots_of(&poly)?;
    for sign in [Expr::int(-1), Expr::int(1)] {
        let shifted = Expr::add(vec![inner.clone(), Expr::mul(vec![sign, bound.to_expr()])]);
        if let Some(sp) = UniPoly::from_expr(&shifted, var)? {
            critical.extend(roots_of(&sp)?);
        }
    }
    let critical = sorted_roots(critical)?;
    let effective = if order == Ordering::Greater {
        op
    } else {
        flip_op(op)
    };
    let neg_one = QuadSurd::from_rat(&Rat::from_i64(-1));
    let check = |point: &QuadSurd| -> Result<bool, Unsupported> {
        let mut val = poly.eval_surd(point)?;
        match val.sign_real()? {
            Ordering::Equal => return Ok(false),
            Ordering::Less => val = val.checked_mul(&neg_one)?,
            Ordering::Greater => {}
        }
        Ok(holds(effective, val.checked_sub(&bound)?.sign_real()?))
    };
    let intervals = intervals_from_checks(&critical, check, check)?;
    let guards = vec![Constraint::positive(Expr::func(
        FuncKind::Abs,
        vec![inner.clone()],
    ))];
    let chart_points = super::m2_sign_chart::points_of(critical);
    let result = finish(current, var, intervals, guards.clone())?;
    super::m2_sign_chart::attach(result, problem, var, original_op, chart_points, &guards)
}

/// Finishes `log_b(p(x)) op k` after reducing the RHS to an exact rational `bound`.
#[allow(clippy::too_many_arguments)]
pub(super) fn finish_log_poly(
    current: &Expr,
    problem: &Expr,
    original_op: RelOp,
    effective: RelOp,
    argument: &Expr,
    poly: &UniPoly,
    bound: &QuadSurd,
    var: &SymbolId,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let shifted_expr = Expr::add(vec![
        argument.clone(),
        Expr::mul(vec![Expr::int(-1), bound.to_expr()]),
    ]);
    let Some(shifted) = UniPoly::from_expr(&shifted_expr, var)? else {
        return Ok(None);
    };
    let mut critical = roots_of(poly)?;
    critical.extend(roots_of(&shifted)?);
    let critical = sorted_roots(critical)?;
    let check = |point: &QuadSurd| -> Result<bool, Unsupported> {
        let value = poly.eval_surd(point)?;
        Ok(value.sign_real()? == Ordering::Greater
            && holds(effective, value.checked_sub(bound)?.sign_real()?))
    };
    let intervals = intervals_from_checks(&critical, check, check)?;
    let chart_points = super::m2_sign_chart::points_of(critical);
    let chart_guards = vec![Constraint::positive(argument.clone())];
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
