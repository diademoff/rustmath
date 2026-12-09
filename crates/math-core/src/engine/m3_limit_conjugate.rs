//! Exact conjugate limits and rationalizations for quadratic radicals at infinity.

use crate::ast::{Expr, FuncKind, SymbolId, Unsupported};
use crate::canon::canon;
use crate::canon::eval::as_rat;
use crate::num::Rat;
use crate::poly::UniPoly;

use super::limits_helpers::{self, LimitValue};
use super::m3_limit_forms::ratio;

struct QuadRad {
    coeff: Rat,
    radicand: Expr,
    p: Rat,
    q: Rat,
    r: Rat,
}

struct QuadRadSum {
    radicals: Vec<QuadRad>,
    lin: Rat,
    constant: Rat,
}

/// Evaluates `A*sqrt(p*x^2+q*x+r) + B*x + C` or `A1*sqrt(P1) + A2*sqrt(P2) + C` at `±inf`.
pub(super) fn conjugate_infinity_limit(
    body: &Expr,
    var: &SymbolId,
    positive: bool,
) -> Option<LimitValue> {
    let sigma = Rat::from_i64(if positive { 1 } else { -1 });
    if let Some((scale, inner)) = split_x_factor(body, var) {
        return scaled_x_rad_limit(&scale, inner, var, &sigma);
    }
    let parsed = parse_quad_rad_sum(body, var)?;
    match parsed.radicals.as_slice() {
        [rad] if parsed.lin.is_zero() => Some(diverge_sign(rad.coeff.is_positive())),
        [rad] => single_rad_limit(rad, &parsed.lin, &parsed.constant, &sigma),
        [r1, r2] if parsed.lin.is_zero() => two_rad_limit(r1, r2, &parsed.constant, &sigma),
        _ => None,
    }
}

/// Rationalizes a cancelling `inf - inf` quadratic-radical sum at `±inf` via its conjugate.
pub(super) fn conjugate_infinity_body(
    body: &Expr,
    var: &SymbolId,
    positive: bool,
) -> Result<Option<Expr>, Unsupported> {
    let sigma = Rat::from_i64(if positive { 1 } else { -1 });
    if let Some((scale, inner)) = split_x_factor(body, var) {
        return scaled_x_rad_conjugate(&scale, inner, var, &sigma);
    }
    let Some(parsed) = parse_quad_rad_sum(body, var) else {
        return Ok(None);
    };
    match parsed.radicals.as_slice() {
        [rad] if !parsed.lin.is_zero() => {
            single_rad_conjugate(rad, &parsed.lin, &parsed.constant, &sigma, var)
        }
        [r1, r2] if parsed.lin.is_zero() => two_rad_conjugate(r1, r2, &parsed.constant, var),
        _ => Ok(None),
    }
}

fn split_x_factor<'a>(body: &'a Expr, var: &SymbolId) -> Option<(Rat, &'a Expr)> {
    let mut factors = Vec::new();
    flatten_mul(body, &mut factors);
    if factors.len() < 2 {
        return None;
    }
    let mut scale = Rat::one();
    let mut seen_x = false;
    let mut sum_expr = None;
    for factor in factors {
        if let Some(val) = as_rat(factor) {
            scale = scale.checked_mul(&val).ok()?;
        } else if matches!(factor, Expr::Symbol(name) if name == var) && !seen_x {
            seen_x = true;
        } else if sum_expr.is_none() && matches!(factor, Expr::Add(_)) {
            sum_expr = Some(factor);
        } else {
            return None;
        }
    }
    (seen_x && !scale.is_zero()).then_some((scale, sum_expr?))
}

fn scaled_x_rad_limit(
    scale: &Rat,
    inner: &Expr,
    var: &SymbolId,
    sigma: &Rat,
) -> Option<LimitValue> {
    let parsed = parse_quad_rad_sum(inner, var)?;
    let [rad] = parsed.radicals.as_slice() else {
        return None;
    };
    if parsed.lin.is_zero() || !parsed.constant.is_zero() || !rad.q.is_zero() {
        return None;
    }
    let a2 = rad.coeff.checked_mul(&rad.coeff).ok()?;
    let b2 = parsed.lin.checked_mul(&parsed.lin).ok()?;
    let sb = sigma.checked_mul(&parsed.lin).ok()?;
    if a2.checked_mul(&rad.p).ok()? != b2 || rad.coeff.is_positive() == sb.is_positive() {
        return None;
    }
    let numer = scale
        .checked_mul(&a2)
        .ok()?
        .checked_mul(&rad.r)
        .ok()?
        .neg_val();
    let denom = Rat::from_i64(2).checked_mul(&parsed.lin).ok()?;
    Some(LimitValue::Finite(limits_helpers::rat_expr(
        &numer.checked_div(&denom).ok()?,
    )))
}

fn scaled_x_rad_conjugate(
    scale: &Rat,
    inner: &Expr,
    var: &SymbolId,
    sigma: &Rat,
) -> Result<Option<Expr>, Unsupported> {
    let Some(parsed) = parse_quad_rad_sum(inner, var) else {
        return Ok(None);
    };
    let [rad] = parsed.radicals.as_slice() else {
        return Ok(None);
    };
    if parsed.lin.is_zero() || !parsed.constant.is_zero() || !rad.q.is_zero() {
        return Ok(None);
    }
    let Some(conj) = single_rad_conjugate(rad, &parsed.lin, &parsed.constant, sigma, var)? else {
        return Ok(None);
    };
    let factor = linear_expr(scale, &Rat::zero(), var);
    canon(&Expr::mul(vec![factor, conj])).map(Some)
}

fn single_rad_limit(rad: &QuadRad, b: &Rat, c: &Rat, sigma: &Rat) -> Option<LimitValue> {
    let a = &rad.coeff;
    let a2 = a.checked_mul(a).ok()?;
    let b2 = b.checked_mul(b).ok()?;
    let a2p = a2.checked_mul(&rad.p).ok()?;
    let sb = sigma.checked_mul(b).ok()?;
    if a2p == b2 && a.is_positive() != sb.is_positive() {
        let num = a2.checked_mul(&rad.q).ok()?;
        let den = Rat::from_i64(2).checked_mul(b).ok()?;
        let val = c.checked_sub(&num.checked_div(&den).ok()?).ok()?;
        return Some(LimitValue::Finite(limits_helpers::rat_expr(&val)));
    }
    let pos = if a.is_positive() == sb.is_positive() || a2p > b2 {
        a.is_positive()
    } else {
        sb.is_positive()
    };
    Some(diverge_sign(pos))
}

fn two_rad_limit(r1: &QuadRad, r2: &QuadRad, c: &Rat, sigma: &Rat) -> Option<LimitValue> {
    let a1_sq = r1.coeff.checked_mul(&r1.coeff).ok()?;
    let a2_sq = r2.coeff.checked_mul(&r2.coeff).ok()?;
    let lhs = a1_sq.checked_mul(&r1.p).ok()?;
    let rhs = a2_sq.checked_mul(&r2.p).ok()?;
    if lhs == rhs && r1.coeff.is_positive() != r2.coeff.is_positive() {
        return two_rad_finite_limit(r1, r2, &a1_sq, &a2_sq, c, sigma);
    }
    let pos = if r1.coeff.is_positive() == r2.coeff.is_positive() || lhs > rhs {
        r1.coeff.is_positive()
    } else {
        r2.coeff.is_positive()
    };
    Some(diverge_sign(pos))
}

fn two_rad_finite_limit(
    r1: &QuadRad,
    r2: &QuadRad,
    a1_sq: &Rat,
    a2_sq: &Rat,
    c: &Rat,
    sigma: &Rat,
) -> Option<LimitValue> {
    let delta_q = a1_sq
        .checked_mul(&r1.q)
        .ok()?
        .checked_sub(&a2_sq.checked_mul(&r2.q).ok()?)
        .ok()?;
    let signed = sigma.checked_mul(&delta_q).ok()?;
    if let Some(s1) = r1.p.checked_exact_sqrt().ok().flatten() {
        let den = Rat::from_i64(2)
            .checked_mul(&r1.coeff)
            .ok()?
            .checked_mul(&s1)
            .ok()?;
        let val = c.checked_add(&signed.checked_div(&den).ok()?).ok()?;
        return Some(LimitValue::Finite(limits_helpers::rat_expr(&val)));
    }
    let den = Rat::from_i64(2)
        .checked_mul(&r1.coeff)
        .ok()?
        .checked_mul(&r1.p)
        .ok()?;
    let scale = signed.checked_div(&den).ok()?;
    let rad_term = Expr::mul(vec![
        limits_helpers::rat_expr(&scale),
        Expr::func(FuncKind::Sqrt, vec![limits_helpers::rat_expr(&r1.p)]),
    ]);
    let expr = if c.is_zero() {
        rad_term
    } else {
        Expr::add(vec![limits_helpers::rat_expr(c), rad_term])
    };
    canon(&expr).ok().map(LimitValue::Finite)
}

fn single_rad_conjugate(
    rad: &QuadRad,
    b: &Rat,
    c: &Rat,
    sigma: &Rat,
    var: &SymbolId,
) -> Result<Option<Expr>, Unsupported> {
    let a = &rad.coeff;
    let (Ok(a2), Ok(b2), Ok(sb)) = (a.checked_mul(a), b.checked_mul(b), sigma.checked_mul(b))
    else {
        return Ok(None);
    };
    let Ok(a2p) = a2.checked_mul(&rad.p) else {
        return Ok(None);
    };
    if a2p != b2 || a.is_positive() == sb.is_positive() {
        return Ok(None);
    }
    let (Ok(a2q), Ok(a2r), Ok(two_bc), Ok(c2)) = (
        a2.checked_mul(&rad.q),
        a2.checked_mul(&rad.r),
        Rat::from_i64(2)
            .checked_mul(b)
            .and_then(|v| v.checked_mul(c)),
        c.checked_mul(c),
    ) else {
        return Ok(None);
    };
    let (Ok(lin_num), Ok(const_num)) = (a2q.checked_sub(&two_bc), a2r.checked_sub(&c2)) else {
        return Ok(None);
    };
    let (lin_num, const_num, lin_den, const_den) = if a.is_negative() {
        (lin_num.neg_val(), const_num.neg_val(), b.clone(), c.clone())
    } else {
        (lin_num, const_num, b.neg_val(), c.neg_val())
    };
    let numer = canon(&linear_expr(&lin_num, &const_num, var))?;
    let denom = canon(&Expr::add(vec![
        scaled_sqrt(&a.abs(), &rad.radicand),
        linear_expr(&lin_den, &const_den, var),
    ]))?;
    canon(&ratio(numer, denom)).map(Some)
}

fn two_rad_conjugate(
    r1: &QuadRad,
    r2: &QuadRad,
    c: &Rat,
    var: &SymbolId,
) -> Result<Option<Expr>, Unsupported> {
    let (Ok(a1_sq), Ok(a2_sq)) = (
        r1.coeff.checked_mul(&r1.coeff),
        r2.coeff.checked_mul(&r2.coeff),
    ) else {
        return Ok(None);
    };
    let (Ok(lhs), Ok(rhs)) = (a1_sq.checked_mul(&r1.p), a2_sq.checked_mul(&r2.p)) else {
        return Ok(None);
    };
    if lhs != rhs || r1.coeff.is_positive() == r2.coeff.is_positive() {
        return Ok(None);
    }
    let (Ok(q1), Ok(q2), Ok(r1c), Ok(r2c)) = (
        a1_sq.checked_mul(&r1.q),
        a2_sq.checked_mul(&r2.q),
        a1_sq.checked_mul(&r1.r),
        a2_sq.checked_mul(&r2.r),
    ) else {
        return Ok(None);
    };
    let (Ok(dq), Ok(dr)) = (q1.checked_sub(&q2), r1c.checked_sub(&r2c)) else {
        return Ok(None);
    };
    let (dq, dr) = if r1.coeff.is_negative() {
        (dq.neg_val(), dr.neg_val())
    } else {
        (dq, dr)
    };
    let numer = canon(&linear_expr(&dq, &dr, var))?;
    let denom = canon(&Expr::add(vec![
        scaled_sqrt(&r1.coeff.abs(), &r1.radicand),
        scaled_sqrt(&r2.coeff.abs(), &r2.radicand),
    ]))?;
    let frac = ratio(numer, denom);
    let combined = if c.is_zero() {
        frac
    } else {
        Expr::add(vec![limits_helpers::rat_expr(c), frac])
    };
    canon(&combined).map(Some)
}

fn parse_quad_rad_sum(body: &Expr, var: &SymbolId) -> Option<QuadRadSum> {
    let mut items = Vec::new();
    flatten_add(body, &mut items);
    let mut radicals = Vec::new();
    let mut lin = Rat::zero();
    let mut constant = Rat::zero();
    for item in items {
        if let Some(rad) = parse_quad_rad_term(item, var) {
            radicals.push(rad);
            continue;
        }
        let poly = UniPoly::from_expr(item, var).ok()??;
        if poly.degree().unwrap_or(0) > 1 {
            return None;
        }
        constant = constant.checked_add(&poly.coeff(0)).ok()?;
        lin = lin.checked_add(&poly.coeff(1)).ok()?;
    }
    (!radicals.is_empty()).then_some(QuadRadSum {
        radicals,
        lin,
        constant,
    })
}

fn parse_quad_rad_term(expr: &Expr, var: &SymbolId) -> Option<QuadRad> {
    let mut factors = Vec::new();
    flatten_mul(expr, &mut factors);
    let mut coeff = Rat::one();
    let mut radicand = None;
    for factor in factors {
        if let Some(val) = as_rat(factor) {
            coeff = coeff.checked_mul(&val).ok()?;
        } else {
            let inner = sqrt_radicand(factor)?;
            if radicand.is_some() {
                return None;
            }
            radicand = Some(inner);
        }
    }
    let radicand = radicand?;
    if coeff.is_zero() {
        return None;
    }
    let poly = UniPoly::from_expr(&radicand, var).ok()??;
    if poly.degree() != Some(2) || !poly.coeff(2).is_positive() {
        return None;
    }
    Some(QuadRad {
        coeff,
        radicand,
        p: poly.coeff(2),
        q: poly.coeff(1),
        r: poly.coeff(0),
    })
}

fn sqrt_radicand(expr: &Expr) -> Option<Expr> {
    match expr {
        Expr::Func(FuncKind::Sqrt, args) => {
            let [arg] = args.as_slice() else {
                return None;
            };
            Some(arg.clone())
        }
        Expr::Pow(base, exponent)
            if as_rat(exponent).is_some_and(|value| {
                value.numer().to_i64() == Some(1) && value.denom().to_i64() == Some(2)
            }) =>
        {
            Some(base.as_ref().clone())
        }
        _ => None,
    }
}

fn diverge_sign(positive: bool) -> LimitValue {
    if positive {
        LimitValue::PosInfinity
    } else {
        LimitValue::NegInfinity
    }
}

fn scaled_sqrt(coeff: &Rat, radicand: &Expr) -> Expr {
    let root = Expr::func(FuncKind::Sqrt, vec![radicand.clone()]);
    if coeff.is_one() {
        root
    } else {
        Expr::mul(vec![limits_helpers::rat_expr(coeff), root])
    }
}

fn linear_expr(lin: &Rat, constant: &Rat, var: &SymbolId) -> Expr {
    let mut terms = Vec::new();
    if !lin.is_zero() {
        terms.push(if lin.is_one() {
            Expr::Symbol(var.clone())
        } else {
            Expr::mul(vec![
                limits_helpers::rat_expr(lin),
                Expr::Symbol(var.clone()),
            ])
        });
    }
    if !constant.is_zero() {
        terms.push(limits_helpers::rat_expr(constant));
    }
    match terms.len() {
        0 => Expr::int(0),
        1 => terms.remove(0),
        _ => Expr::add(terms),
    }
}

fn flatten_add<'a>(expr: &'a Expr, out: &mut Vec<&'a Expr>) {
    match expr {
        Expr::Add(items) => {
            for item in items {
                flatten_add(item, out);
            }
        }
        other => out.push(other),
    }
}

fn flatten_mul<'a>(expr: &'a Expr, out: &mut Vec<&'a Expr>) {
    match expr {
        Expr::Mul(items) => {
            for item in items {
                flatten_mul(item, out);
            }
        }
        other => out.push(other),
    }
}
