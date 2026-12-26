//! Value-aware interval endpoints, coalescing and canonical guards.
//! Unorderable endpoints return `None`; nothing is guessed with floats.
pub(crate) mod domain;
pub(crate) mod query;
pub(crate) mod real_set;

use crate::ast::{
    Bound, Condition, Endpoint, Expr, FuncKind, Guard, Interval, MathConst, RelOp, Unsupported,
};
use crate::canon::eval::{as_int, as_rat, to_unsupported};
use crate::canon::surd::QuadSurd;
use crate::num::{Int, Rat};
use crate::poly::MultiPoly;
use core::cmp::Ordering;
/// Returns the exact sign of `r + k * sqrt(d)` with `d >= 1`.
pub(crate) fn sign_single(r: &Rat, k: &Rat, d: &Int) -> Result<Ordering, Unsupported> {
    if k.is_zero() {
        return Ok(r.cmp(&Rat::zero()));
    }
    let k_sign = k.cmp(&Rat::zero());
    if r.is_zero() {
        return Ok(k_sign);
    }
    let r_sign = r.cmp(&Rat::zero());
    if r_sign == k_sign {
        return Ok(r_sign);
    }
    let squared = squared_ratio(r, k, d)?;
    Ok(if r.is_positive() {
        squared
    } else {
        squared.reverse()
    })
}
fn squared_ratio(r: &Rat, k: &Rat, d: &Int) -> Result<Ordering, Unsupported> {
    let square_r = r.checked_mul(r).map_err(to_unsupported)?;
    let square_k = k.checked_mul(k).map_err(to_unsupported)?;
    let square_kd = square_k
        .checked_mul(&Rat::from_int(d.clone()))
        .map_err(to_unsupported)?;
    Ok(square_r.cmp(&square_kd))
}
/// Compares two quadratic surds exactly, without any floating point.
pub(crate) fn cmp_quads(lhs: &QuadSurd, rhs: &QuadSurd) -> Result<Ordering, Unsupported> {
    let constant = lhs.a().checked_sub(rhs.a()).map_err(to_unsupported)?;
    let p = lhs.b().clone();
    let q = rhs.b().neg_val();
    if lhs.d() == rhs.d() {
        let k = p.checked_add(&q).map_err(to_unsupported)?;
        return sign_single(&constant, &k, lhs.d());
    }
    if p.is_zero() {
        return sign_single(&constant, &q, rhs.d());
    }
    if q.is_zero() {
        return sign_single(&constant, &p, lhs.d());
    }
    let sign_x = sign_cross(&p, lhs.d(), &q, rhs.d())?;
    if constant.is_zero() {
        return Ok(sign_x);
    }
    if sign_x == Ordering::Equal {
        return Ok(constant.cmp(&Rat::zero()));
    }
    if sign_x == constant.cmp(&Rat::zero()) {
        return Ok(sign_x);
    }
    let difference = cross_square(&p, lhs.d(), &q, rhs.d())?
        .checked_sub(&constant.checked_mul(&constant).map_err(to_unsupported)?)
        .map_err(to_unsupported)?;
    let mixed = p
        .checked_mul(&q)
        .map_err(to_unsupported)?
        .checked_mul(&Rat::from_i64(2))
        .map_err(to_unsupported)?;
    let radicand = lhs.d().checked_mul(rhs.d()).map_err(to_unsupported)?;
    let squared = sign_single(&difference, &mixed, &radicand)?;
    Ok(if sign_x.is_gt() {
        squared
    } else {
        squared.reverse()
    })
}
/// Compares two finite endpoints when their values are exactly orderable.
pub fn cmp_endpoint(lhs: &Endpoint, rhs: &Endpoint, cond: &Condition) -> Option<Ordering> {
    match (lhs, rhs) {
        (Endpoint::NegInf, Endpoint::NegInf) | (Endpoint::PosInf, Endpoint::PosInf) => {
            Some(Ordering::Equal)
        }
        (Endpoint::NegInf, _) => Some(Ordering::Less),
        (_, Endpoint::NegInf) => Some(Ordering::Greater),
        (Endpoint::PosInf, _) => Some(Ordering::Greater),
        (_, Endpoint::PosInf) => Some(Ordering::Less),
        (Endpoint::Finite(left), Endpoint::Finite(right)) if left == right => Some(Ordering::Equal),
        (Endpoint::Finite(left), Endpoint::Finite(right)) => cmp_finite(left, right, cond),
    }
}
/// Sorts and merges overlapping or touching intervals.
///
/// # Errors
/// `unorderable_interval_endpoint` when endpoints cannot be ordered.
pub fn coalesce_intervals(
    intervals: Vec<Interval>,
    cond: &Condition,
) -> Result<Vec<Interval>, Unsupported> {
    let mut ordered = intervals;
    let mut unorderable = false;
    ordered.sort_by(|a, b| {
        let Some(primary) = cmp_endpoint(a.lower().endpoint(), b.lower().endpoint(), cond) else {
            unorderable = true;
            return Ordering::Equal;
        };
        primary.then_with(|| (!a.lower().is_inclusive()).cmp(&(!b.lower().is_inclusive())))
    });
    if unorderable {
        return Err(Unsupported::OutOfScope("unorderable_interval_endpoint"));
    }
    let mut merged: Vec<Interval> = Vec::with_capacity(ordered.len());
    for next in ordered {
        let Some(cur) = merged.last_mut() else {
            merged.push(next);
            continue;
        };
        let relation = cmp_endpoint(cur.upper().endpoint(), next.lower().endpoint(), cond);
        let relation = relation.ok_or(Unsupported::OutOfScope("unorderable_interval_endpoint"))?;
        let touches = relation == Ordering::Greater
            || (relation == Ordering::Equal
                && (cur.upper().is_inclusive() || next.lower().is_inclusive()));
        if !touches {
            merged.push(next);
            continue;
        }
        let upper = merge_upper(cur.upper(), next.upper(), cond)?;
        *cur = Interval::new(cur.lower().clone(), upper)?;
    }
    Ok(merged)
}
/// Canonicalizes `lhs <op> rhs` to a primitive polynomial guard.
///
/// # Errors
///
/// `non_polynomial_guard` for a non-polynomial difference, or a budget error.
pub fn canonical_guard(op: RelOp, lhs: Expr, rhs: Expr) -> Result<Guard, Unsupported> {
    let difference = Expr::add(vec![lhs, Expr::mul(vec![Expr::int(-1), rhs])]);
    let Some(poly) = MultiPoly::from_expr(&difference)? else {
        return Err(Unsupported::OutOfScope("non_polynomial_guard"));
    };
    let (content, primitive) = poly.primitive_canonical()?;
    let normalized = if content.is_negative() {
        flip_op(op)
    } else {
        op
    };
    Ok(Guard::new(normalized, primitive.to_expr()))
}
fn sign_cross(p: &Rat, d1: &Int, q: &Rat, d2: &Int) -> Result<Ordering, Unsupported> {
    let (p_sign, q_sign) = (p.cmp(&Rat::zero()), q.cmp(&Rat::zero()));
    if p_sign == q_sign {
        return Ok(p_sign);
    }
    let compared = square_radical(p, d1)?.cmp(&square_radical(q, d2)?);
    Ok(match p_sign {
        Ordering::Greater => compared,
        _ => compared.reverse(),
    })
}
fn cross_square(p: &Rat, d1: &Int, q: &Rat, d2: &Int) -> Result<Rat, Unsupported> {
    square_radical(p, d1)?
        .checked_add(&square_radical(q, d2)?)
        .map_err(to_unsupported)
}
fn square_radical(coeff: &Rat, d: &Int) -> Result<Rat, Unsupported> {
    let square = coeff.checked_mul(coeff).map_err(to_unsupported)?;
    square
        .checked_mul(&Rat::from_int(d.clone()))
        .map_err(to_unsupported)
}
fn cmp_finite(lhs: &Expr, rhs: &Expr, cond: &Condition) -> Option<Ordering> {
    cmp_surds(lhs, rhs)
        .or_else(|| cmp_odd_roots(lhs, rhs))
        .or_else(|| cmp_logs(lhs, rhs))
        .or_else(|| super::interval_exp::cmp_pos_exp(lhs, rhs))
        .or_else(|| cmp_shifted_exp(lhs, rhs))
        .or_else(|| cmp_parametric(lhs, rhs, cond))
}

fn cmp_shifted_exp(lhs: &Expr, rhs: &Expr) -> Option<Ordering> {
    let diff = crate::canon::canon(&Expr::add(vec![
        lhs.clone(),
        Expr::mul(vec![Expr::int(-1), rhs.clone()]),
    ]))
    .ok()?;
    let coeff = positive_exp_coeff(&diff)?;
    if coeff.is_zero() {
        Some(Ordering::Equal)
    } else if coeff.is_positive() {
        Some(Ordering::Greater)
    } else {
        Some(Ordering::Less)
    }
}

fn positive_exp_coeff(expr: &Expr) -> Option<Rat> {
    if is_positive_exp_atom(expr) {
        return Some(Rat::one());
    }
    let Expr::Mul(items) = expr else {
        return None;
    };
    let mut coeff = Rat::one();
    let mut saw_exp = false;
    for item in items {
        if let Some(q) = as_rat(item) {
            coeff = coeff.checked_mul(&q).ok()?;
        } else if is_positive_exp_atom(item) {
            saw_exp = true;
        } else {
            return None;
        }
    }
    saw_exp.then_some(coeff)
}

fn is_positive_exp_atom(expr: &Expr) -> bool {
    match expr {
        Expr::Const(MathConst::E) => true,
        Expr::Pow(base, exp) => {
            let valid_base = matches!(base.as_ref(), Expr::Const(MathConst::E))
                || as_rat(base).is_some_and(|v| v.is_positive());
            valid_base && as_rat(exp).is_some()
        }
        _ => false,
    }
}
fn cmp_surds(lhs: &Expr, rhs: &Expr) -> Option<Ordering> {
    let left = QuadSurd::try_from_expr(lhs).ok().flatten()?;
    let right = QuadSurd::try_from_expr(rhs).ok().flatten()?;
    left.cmp_real(&right).ok()
}
struct RootForm(Rat, u32, Rat);
fn as_root(expr: &Expr) -> Option<RootForm> {
    let (coeff, root) = split_rational_factor(expr)?;
    let Expr::Func(FuncKind::Root, args) = root else {
        return None;
    };
    if args.len() != 2 {
        return None;
    }
    let degree = as_int(&args[0])
        .and_then(|value| value.to_i64())
        .and_then(|value| u32::try_from(value).ok())?;
    if degree < 3 || degree % 2 == 0 {
        return None;
    }
    Some(RootForm(coeff, degree, as_rat(&args[1])?))
}
fn split_rational_factor(expr: &Expr) -> Option<(Rat, &Expr)> {
    match expr {
        Expr::Func(FuncKind::Root, _) => Some((Rat::one(), expr)),
        Expr::Mul(items) => {
            let (mut coeff, mut root) = (Rat::one(), None);
            for item in items {
                if let Some(value) = as_rat(item) {
                    coeff = coeff.checked_mul(&value).ok()?;
                } else if root.is_none() && matches!(item, Expr::Func(FuncKind::Root, _)) {
                    root = Some(item);
                } else {
                    return None;
                }
            }
            Some((coeff, root?))
        }
        _ => None,
    }
}
fn cmp_odd_roots(lhs: &Expr, rhs: &Expr) -> Option<Ordering> {
    let (left, right) = (as_root(lhs)?, as_root(rhs)?);
    if left.1 != right.1 {
        return None;
    }
    let exponent = i32::try_from(left.1).ok()?;
    let left_value = left
        .0
        .checked_pow(exponent)
        .ok()?
        .checked_mul(&left.2)
        .ok()?;
    let right_value = right
        .0
        .checked_pow(exponent)
        .ok()?
        .checked_mul(&right.2)
        .ok()?;
    Some(left_value.cmp(&right_value))
}
enum LogForm {
    Ln(Rat),
    Log10(Rat),
    Based(Rat, Rat),
}
fn as_log(expr: &Expr) -> Option<LogForm> {
    let Expr::Func(kind, args) = expr else {
        return None;
    };
    match kind {
        FuncKind::Ln if args.len() == 1 => Some(LogForm::Ln(as_rat(&args[0])?)),
        FuncKind::Log10 if args.len() == 1 => Some(LogForm::Log10(as_rat(&args[0])?)),
        FuncKind::Log if args.len() == 2 => {
            Some(LogForm::Based(as_rat(&args[0])?, as_rat(&args[1])?))
        }
        _ => None,
    }
}
fn cmp_logs(lhs: &Expr, rhs: &Expr) -> Option<Ordering> {
    match (as_log(lhs)?, as_log(rhs)?) {
        (LogForm::Ln(left), LogForm::Ln(right)) => positive_cmp(&left, &right),
        (LogForm::Log10(left), LogForm::Log10(right)) => positive_cmp(&left, &right),
        (LogForm::Based(left, base), LogForm::Based(right, other)) => {
            if base != other || !base.is_positive() || base.is_one() {
                return None;
            }
            let ordering = positive_cmp(&left, &right)?;
            Some(if base < Rat::one() {
                ordering.reverse()
            } else {
                ordering
            })
        }
        _ => None,
    }
}
fn positive_cmp(left: &Rat, right: &Rat) -> Option<Ordering> {
    (left.is_positive() && right.is_positive()).then(|| left.cmp(right))
}
fn cmp_parametric(lhs: &Expr, rhs: &Expr, cond: &Condition) -> Option<Ordering> {
    match (as_sqrt_multiple(lhs), as_sqrt_multiple(rhs)) {
        (Some((left, left_arg)), Some((right, right_arg)))
            if left_arg == right_arg && positive_guard(cond, left_arg) =>
        {
            Some(left.cmp(&right))
        }
        (Some((coeff, arg)), None) if is_zero(rhs) && positive_guard(cond, arg) => {
            Some(coeff.cmp(&Rat::zero()))
        }
        (None, Some((coeff, arg))) if is_zero(lhs) && positive_guard(cond, arg) => {
            Some(Rat::zero().cmp(&coeff))
        }
        _ => None,
    }
}
fn as_sqrt_multiple(expr: &Expr) -> Option<(Rat, &Expr)> {
    match expr {
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => Some((Rat::one(), &args[0])),
        Expr::Mul(items) => {
            let (mut coeff, mut arg) = (Rat::one(), None);
            for item in items {
                if let Some(value) = as_rat(item) {
                    coeff = coeff.checked_mul(&value).ok()?;
                } else if arg.is_none()
                    && let Expr::Func(FuncKind::Sqrt, args) = item
                    && args.len() == 1
                {
                    arg = Some(&args[0]);
                } else {
                    return None;
                }
            }
            Some((coeff, arg?))
        }
        _ => None,
    }
}
fn is_zero(expr: &Expr) -> bool {
    as_rat(expr).is_some_and(|value| value.is_zero())
}
fn positive_guard(cond: &Condition, value: &Expr) -> bool {
    cond.guards()
        .iter()
        .any(|guard| guard.op() == RelOp::Gt && guard.lhs() == value)
}
fn merge_upper(left: &Bound, right: &Bound, cond: &Condition) -> Result<Bound, Unsupported> {
    let relation = cmp_endpoint(left.endpoint(), right.endpoint(), cond)
        .ok_or(Unsupported::OutOfScope("unorderable_interval_endpoint"))?;
    Ok(match relation {
        Ordering::Greater => left.clone(),
        Ordering::Less => right.clone(),
        Ordering::Equal => make_bound(left.endpoint(), left.is_inclusive() || right.is_inclusive()),
    })
}
fn make_bound(endpoint: &Endpoint, inclusive: bool) -> Bound {
    match endpoint {
        Endpoint::NegInf => Bound::neg_inf(),
        Endpoint::PosInf => Bound::pos_inf(),
        Endpoint::Finite(value) if inclusive => Bound::closed(value.clone()),
        Endpoint::Finite(value) => Bound::open(value.clone()),
    }
}
fn flip_op(op: RelOp) -> RelOp {
    match op {
        RelOp::Lt => RelOp::Gt,
        RelOp::Gt => RelOp::Lt,
        RelOp::Le => RelOp::Ge,
        RelOp::Ge => RelOp::Le,
        RelOp::Eq => RelOp::Eq,
        RelOp::Neq => RelOp::Neq,
    }
}
