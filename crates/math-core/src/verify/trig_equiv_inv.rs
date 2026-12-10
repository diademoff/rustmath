//! Independent exact verification helpers for inverse-trigonometric
//! compositions (`cos(asin(u))`, `tan(acos(u))`, …) and rational-angle
//! principal-range reductions (`acos(cos(7))`, `acos(sin(2))`, …).

use core::cmp::Ordering;

use crate::ast::{Expr, FuncKind, MathConst};
use crate::canon::surd::QuadSurd;
use crate::num::{Int, Rat};

use super::exact_eval;

const PI_LO_NUM: i64 = 3_141_592_653_589_793;
const PI_HI_NUM: i64 = 3_141_592_653_589_794;
const PI_DEN: i64 = 1_000_000_000_000_000;

/// Evaluates an exact closed `trig(inv_trig(u))` or `inv_trig(trig(r))` call.
pub(super) fn exact_inv_composition(outer: FuncKind, argument: &Expr) -> Option<Expr> {
    let Expr::Func(inner, inner_args) = argument else {
        return None;
    };
    let [arg] = inner_args.as_slice() else {
        return None;
    };
    compose_trig_of_inv(outer, *inner, arg).or_else(|| reduce_inv_of_trig(outer, *inner, arg))
}

fn compose_trig_of_inv(outer: FuncKind, inner: FuncKind, arg: &Expr) -> Option<Expr> {
    if !matches!(
        outer,
        FuncKind::Sin
            | FuncKind::Cos
            | FuncKind::Tan
            | FuncKind::Cot
            | FuncKind::Sec
            | FuncKind::Csc
    ) || !matches!(inner, FuncKind::Asin | FuncKind::Acos | FuncKind::Atan)
    {
        return None;
    }
    let val = exact_eval::constant_expr_value(arg)?;
    let u = val.to_expr();
    if matches!(inner, FuncKind::Asin | FuncKind::Acos) {
        compose_asin_acos(outer, inner, u, &val)
    } else {
        compose_atan(outer, u, val.is_zero())
    }
}

fn compose_asin_acos(outer: FuncKind, inner: FuncKind, u: Expr, val: &QuadSurd) -> Option<Expr> {
    let one = QuadSurd::from_rat(&Rat::one());
    let cmp = one
        .checked_sub(&val.checked_mul(val).ok()?)
        .ok()?
        .sign_real()
        .ok()?;
    if cmp == Ordering::Less {
        return None;
    }
    let rad = Expr::func(
        FuncKind::Sqrt,
        vec![Expr::add(vec![
            Expr::int(1),
            Expr::mul(vec![Expr::int(-1), Expr::pow(u.clone(), Expr::int(2))]),
        ])],
    );
    let is_zero = val.is_zero();
    match (outer, inner) {
        (FuncKind::Sin, FuncKind::Asin) | (FuncKind::Cos, FuncKind::Acos) => Some(u),
        (FuncKind::Cos, FuncKind::Asin) | (FuncKind::Sin, FuncKind::Acos) => Some(rad),
        (FuncKind::Tan, FuncKind::Asin) | (FuncKind::Cot, FuncKind::Acos)
            if cmp == Ordering::Greater =>
        {
            Some(div_expr(u, rad))
        }
        (FuncKind::Cot, FuncKind::Asin) | (FuncKind::Tan, FuncKind::Acos) if !is_zero => {
            Some(div_expr(rad, u))
        }
        (FuncKind::Sec, FuncKind::Asin) | (FuncKind::Csc, FuncKind::Acos)
            if cmp == Ordering::Greater =>
        {
            Some(div_expr(Expr::int(1), rad))
        }
        (FuncKind::Csc, FuncKind::Asin) | (FuncKind::Sec, FuncKind::Acos) if !is_zero => {
            Some(div_expr(Expr::int(1), u))
        }
        _ => None,
    }
}

fn compose_atan(outer: FuncKind, u: Expr, is_zero: bool) -> Option<Expr> {
    let rad = Expr::func(
        FuncKind::Sqrt,
        vec![Expr::add(vec![
            Expr::int(1),
            Expr::pow(u.clone(), Expr::int(2)),
        ])],
    );
    match outer {
        FuncKind::Tan => Some(u),
        FuncKind::Sin => Some(div_expr(u, rad)),
        FuncKind::Cos => Some(div_expr(Expr::int(1), rad)),
        FuncKind::Sec => Some(rad),
        FuncKind::Cot if !is_zero => Some(div_expr(Expr::int(1), u)),
        FuncKind::Csc if !is_zero => Some(div_expr(rad, u)),
        _ => None,
    }
}

fn reduce_inv_of_trig(outer: FuncKind, inner: FuncKind, arg: &Expr) -> Option<Expr> {
    if !matches!(outer, FuncKind::Asin | FuncKind::Acos | FuncKind::Atan)
        || !matches!(inner, FuncKind::Sin | FuncKind::Cos | FuncKind::Tan)
    {
        return None;
    }
    let r = exact_eval::constant_rational(arg)?;
    let n = r.numer().to_i64()?;
    let d = r.denom().to_i64()?;
    if r.is_zero() || n.abs() > 1_000_000 || d > 1_000_000 {
        return None;
    }
    match (outer, inner) {
        (FuncKind::Acos, FuncKind::Cos) => reduce_acos_cos(&r),
        (FuncKind::Asin, FuncKind::Sin) => reduce_asin_sin(&r),
        (FuncKind::Atan, FuncKind::Tan) => reduce_atan_tan(&r),
        (FuncKind::Acos, FuncKind::Sin) => reduce_asin_sin(&r).map(half_pi_minus),
        (FuncKind::Asin, FuncKind::Cos) => reduce_acos_cos(&r).map(half_pi_minus),
        _ => None,
    }
}

fn reduce_acos_cos(r: &Rat) -> Option<Expr> {
    let (q_lo, q_hi) = div_by_pi_bounds(r)?;
    let two = Rat::from_i64(2);
    let k_lo = floor_int(&q_lo.checked_div(&two).ok()?)?;
    let k_hi = floor_int(&q_hi.checked_div(&two).ok()?)?;
    if k_lo != k_hi {
        return None;
    }
    let k = k_lo;
    let mid = Rat::from_i64(2 * k + 1);
    if q_hi < mid {
        Some(linear_r_pi(1, r, -2 * k))
    } else if q_lo > mid {
        Some(linear_r_pi(-1, r, 2 * k + 2))
    } else {
        None
    }
}

fn reduce_asin_sin(r: &Rat) -> Option<Expr> {
    let m = nearest_pi_int(r)?;
    if m % 2 == 0 {
        Some(linear_r_pi(1, r, -m))
    } else {
        Some(linear_r_pi(-1, r, m))
    }
}

fn reduce_atan_tan(r: &Rat) -> Option<Expr> {
    let m = nearest_pi_int(r)?;
    Some(linear_r_pi(1, r, -m))
}

fn nearest_pi_int(r: &Rat) -> Option<i64> {
    let (q_lo, q_hi) = div_by_pi_bounds(r)?;
    let half = Rat::new(Int::from_i64(1), Int::from_i64(2)).ok()?;
    let m_lo = floor_int(&q_lo.checked_add(&half).ok()?)?;
    let m_hi = floor_int(&q_hi.checked_add(&half).ok()?)?;
    (m_lo == m_hi).then_some(m_lo)
}

fn div_by_pi_bounds(r: &Rat) -> Option<(Rat, Rat)> {
    let pi_lo = Rat::new(Int::from_i64(PI_LO_NUM), Int::from_i64(PI_DEN)).ok()?;
    let pi_hi = Rat::new(Int::from_i64(PI_HI_NUM), Int::from_i64(PI_DEN)).ok()?;
    let a = r.checked_div(&pi_lo).ok()?;
    let b = r.checked_div(&pi_hi).ok()?;
    Some(if a <= b { (a, b) } else { (b, a) })
}

fn floor_int(q: &Rat) -> Option<i64> {
    let (n, d) = (q.numer().to_i64()?, q.denom().to_i64()?);
    (d > 0).then(|| n.div_euclid(d))
}

fn linear_r_pi(r_sign: i64, r: &Rat, pi_coeff: i64) -> Expr {
    let r_term = if r_sign < 0 {
        Expr::Rat(r.neg_val())
    } else {
        Expr::Rat(r.clone())
    };
    if pi_coeff == 0 {
        return r_term;
    }
    let pi_term = Expr::mul(vec![Expr::int(pi_coeff), Expr::constant(MathConst::Pi)]);
    Expr::add(vec![r_term, pi_term])
}

fn half_pi_minus(expr: Expr) -> Expr {
    Expr::add(vec![
        Expr::mul(vec![Expr::rat(1, 2), Expr::constant(MathConst::Pi)]),
        Expr::mul(vec![Expr::int(-1), expr]),
    ])
}

fn div_expr(num: Expr, den: Expr) -> Expr {
    Expr::mul(vec![num, Expr::pow(den, Expr::int(-1))])
}

/// Clears `tan(u) = sin(u)/cos(u)` denominators across a sum of products so
/// `trig_equiv`'s product-to-sum linearizer can prove tangent sum identities.
pub(super) fn clear_tan_for_linearize(left: &Expr, right: &Expr) -> Option<(Expr, Expr)> {
    let mut args = Vec::new();
    collect_tan_args(left, &mut args);
    collect_tan_args(right, &mut args);
    if args.is_empty() || args.len() > 3 {
        return None;
    }
    if args
        .iter()
        .any(|arg| super::trig_equiv_angles::is_closed_pole(FuncKind::Tan, arg))
    {
        return None;
    }
    Some((
        multiply_out_tans(left, &args)?,
        multiply_out_tans(right, &args)?,
    ))
}

fn collect_tan_args(expr: &Expr, out: &mut Vec<Expr>) {
    match expr {
        Expr::Func(FuncKind::Tan, args) if args.len() == 1 => {
            if !out.contains(&args[0]) {
                out.push(args[0].clone());
            }
        }
        Expr::Add(items) | Expr::Mul(items) => {
            for item in items {
                collect_tan_args(item, out);
            }
        }
        _ => {}
    }
}

fn multiply_out_tans(expr: &Expr, all_args: &[Expr]) -> Option<Expr> {
    let terms = match expr {
        Expr::Add(items) => items.as_slice(),
        other => core::slice::from_ref(other),
    };
    let mut out_terms = Vec::with_capacity(terms.len());
    for term in terms {
        let factors = match term {
            Expr::Mul(items) => items.as_slice(),
            other => core::slice::from_ref(other),
        };
        let mut used = vec![false; all_args.len()];
        let mut new_factors = Vec::new();
        for factor in factors {
            if let Expr::Func(FuncKind::Tan, args) = factor
                && args.len() == 1
                && let Some(pos) = all_args.iter().position(|a| a == &args[0])
                && !used[pos]
            {
                used[pos] = true;
                new_factors.push(Expr::func(FuncKind::Sin, vec![args[0].clone()]));
            } else {
                new_factors.push(factor.clone());
            }
        }
        for (idx, arg) in all_args.iter().enumerate() {
            if !used[idx] {
                new_factors.push(Expr::func(FuncKind::Cos, vec![arg.clone()]));
            }
        }
        out_terms.push(if new_factors.len() == 1 {
            new_factors.remove(0)
        } else {
            Expr::mul(new_factors)
        });
    }
    Some(if out_terms.len() == 1 {
        out_terms.remove(0)
    } else {
        Expr::add(out_terms)
    })
}
