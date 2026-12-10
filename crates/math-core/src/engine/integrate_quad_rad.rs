//! Ostrogradsky reduction for `P(x) / sqrt(a*x^2 + b*x + c)` and Chebyshev
//! radical integrals `c * sqrt(x^2 + a) / x^m` (`a > 0`, `m = 1` or even `m >= 4`).

#![forbid(unsafe_code)]

use crate::ast::{Expr, FuncKind, SymbolId, Unsupported};
use crate::canon::canon;
use crate::canon::eval::{as_rat, rat_to_expr};
use crate::num::{Int, NumError, Rat};
use crate::poly::unipoly::UniPoly;

use super::integrate_trig_sub;

/// Integrates `P(x) / sqrt(Q(x))` or `c * sqrt(x^2 + a) / x^m`.
pub(crate) fn integrate(body: &Expr, var: &SymbolId) -> Result<Option<Expr>, Unsupported> {
    if let Some(value) = poly_over_sqrt_quad(body, var)? {
        return Ok(Some(value));
    }
    chebyshev_sqrt_over_x_pow(body, var)
}

/// Ostrogradsky reduction: `∫ P(x)/sqrt(Q) dx = R(x)*sqrt(Q) + c_0 * ∫ 1/sqrt(Q) dx`.
fn poly_over_sqrt_quad(body: &Expr, var: &SymbolId) -> Result<Option<Expr>, Unsupported> {
    let Some((num_poly, quad_expr, quad_poly)) = parse_poly_over_sqrt_quad(body, var)? else {
        return Ok(None);
    };
    let deg = num_poly.degree().unwrap_or(0);
    if deg == 0 || deg > 6 {
        return Ok(None);
    }
    let a = quad_poly.coeff(2);
    let b = quad_poly.coeff(1);
    let c = quad_poly.coeff(0);
    if a.is_zero() {
        return Ok(None);
    }
    let mut rem: Vec<Rat> = (0..=deg).map(|i| num_poly.coeff(i)).collect();
    let mut r_coeffs = vec![Rat::zero(); deg];
    for k in (1..=deg).rev() {
        let pk = rem[k].clone();
        if pk.is_zero() {
            continue;
        }
        let k_rat = Rat::from_i64(i64::try_from(k).unwrap_or(1));
        let ak = a.checked_mul(&k_rat).map_err(num)?;
        let rk = pk.checked_div(&ak).map_err(num)?;
        r_coeffs[k - 1] = rk.clone();
        rem[k] = Rat::zero();
        let half_b = Rat::from_i64(2 * i64::try_from(k).unwrap_or(1) - 1)
            .checked_div(&Rat::from_i64(2))
            .map_err(num)?
            .checked_mul(&b)
            .map_err(num)?
            .checked_mul(&rk)
            .map_err(num)?;
        rem[k - 1] = rem[k - 1].checked_sub(&half_b).map_err(num)?;
        if k >= 2 {
            let sub_c = Rat::from_i64(i64::try_from(k - 1).unwrap_or(1))
                .checked_mul(&c)
                .map_err(num)?
                .checked_mul(&rk)
                .map_err(num)?;
            rem[k - 2] = rem[k - 2].checked_sub(&sub_c).map_err(num)?;
        }
    }
    let r_poly = UniPoly::from_coeffs(r_coeffs)?;
    let sqrt_q = Expr::func(FuncKind::Sqrt, vec![quad_expr.clone()]);
    let mut parts = Vec::new();
    if !r_poly.is_zero() {
        parts.push(Expr::mul(vec![r_poly.to_expr(var), sqrt_q]));
    }
    let c0 = rem[0].clone();
    if !c0.is_zero() {
        let base_integrand = Expr::pow(Expr::func(FuncKind::Sqrt, vec![quad_expr]), Expr::int(-1));
        let Some(base_int) = integrate_trig_sub::integrate(&base_integrand, var)? else {
            return Ok(None);
        };
        parts.push(scaled(base_int, &c0));
    }
    Ok(Some(canon(&Expr::add(parts))?))
}

fn parse_poly_over_sqrt_quad(
    body: &Expr,
    var: &SymbolId,
) -> Result<Option<(UniPoly, Expr, UniPoly)>, Unsupported> {
    let mut num_factors = Vec::new();
    let mut quad: Option<(Expr, UniPoly)> = None;
    for factor in flat_mul(body) {
        if let Some(q_expr) = inv_sqrt_radicand(&factor)
            && let Some(q_poly) = UniPoly::from_expr(&q_expr, var)?
            && q_poly.degree() == Some(2)
        {
            if quad.is_some() {
                return Ok(None);
            }
            quad = Some((q_expr, q_poly));
        } else {
            num_factors.push(factor);
        }
    }
    let Some((q_expr, q_poly)) = quad else {
        return Ok(None);
    };
    let numer_expr = match num_factors.len() {
        0 => Expr::int(1),
        1 => num_factors.remove(0),
        _ => Expr::mul(num_factors),
    };
    let Some(num_poly) = UniPoly::from_expr(&numer_expr, var)? else {
        return Ok(None);
    };
    Ok(Some((num_poly, q_expr, q_poly)))
}

/// Integrates `c * sqrt(x^2 + a) / x^m` for rational `a > 0` and `m = 1` or even `m in 4..=8`.
fn chebyshev_sqrt_over_x_pow(body: &Expr, var: &SymbolId) -> Result<Option<Expr>, Unsupported> {
    let Some((scale, a, m)) = parse_sqrt_x2_plus_a_over_x_pow(body, var)? else {
        return Ok(None);
    };
    let x = Expr::Symbol(var.clone());
    let q = Expr::add(vec![Expr::pow(x.clone(), Expr::int(2)), rat_to_expr(&a)]);
    let sqrt_q = Expr::func(FuncKind::Sqrt, vec![q.clone()]);
    if m == 1 {
        let sqrt_a = sqrt_rat(&a);
        let sum_term = Expr::add(vec![sqrt_q.clone(), sqrt_a.clone()]);
        let raw = Expr::add(vec![
            sqrt_q,
            Expr::mul(vec![Expr::int(-1), sqrt_a.clone(), Expr::ln(sum_term)]),
            Expr::mul(vec![sqrt_a, Expr::ln(Expr::func(FuncKind::Abs, vec![x]))]),
        ]);
        return Ok(Some(canon(&scaled(raw, &scale))?));
    }
    if !(4..=8).contains(&m) || m % 2 != 0 {
        return Ok(None);
    }
    let k = m / 2;
    let deg = k - 2;
    let mut terms = Vec::new();
    for j in 0..=deg {
        let mut c = binom(deg, j)?;
        if (deg - j) % 2 == 1 {
            c = c.neg_val();
        }
        let exp = 2 * j + 3;
        let coeff = c.checked_div(&Rat::from_i64(exp)).map_err(num)?;
        let q_pow = if j + 1 == 1 {
            q.clone()
        } else {
            Expr::pow(q.clone(), Expr::int(j + 1))
        };
        let x_pow = Expr::pow(x.clone(), Expr::int(-exp));
        terms.push(Expr::mul(vec![rat_to_expr(&coeff), q_pow, x_pow]));
    }
    let a_pow = a
        .checked_pow(i32::try_from(k - 1).unwrap_or(1))
        .map_err(num)?;
    let outer = scale.neg_val().checked_div(&a_pow).map_err(num)?;
    let raw = Expr::mul(vec![rat_to_expr(&outer), Expr::add(terms), sqrt_q]);
    Ok(Some(canon(&raw)?))
}

fn parse_sqrt_x2_plus_a_over_x_pow(
    body: &Expr,
    var: &SymbolId,
) -> Result<Option<(Rat, Rat, i64)>, Unsupported> {
    let mut scale = Rat::one();
    let mut x_neg_pow: i64 = 0;
    let mut a_val: Option<Rat> = None;
    for factor in flat_mul(body) {
        if !factor.free_symbols().contains(var) {
            let Some(r) = as_rat(&factor).or_else(|| canon(&factor).ok().and_then(|e| as_rat(&e)))
            else {
                return Ok(None);
            };
            scale = scale.checked_mul(&r).map_err(num)?;
            continue;
        }
        if let Some(rad) = pos_sqrt_radicand(&factor)
            && let Some(poly) = UniPoly::from_expr(&rad, var)?
            && poly.degree() == Some(2)
            && poly.coeff(2).is_one()
            && poly.coeff(1).is_zero()
            && poly.coeff(0).is_positive()
        {
            if a_val.is_some() {
                return Ok(None);
            }
            a_val = Some(poly.coeff(0));
            continue;
        }
        if let Expr::Pow(base, exp) = &factor
            && base.as_ref() == &Expr::Symbol(var.clone())
            && let Some(r) = as_rat(exp)
            && r.is_integer()
            && r.is_negative()
        {
            x_neg_pow = x_neg_pow.saturating_add(-r.numer().to_i64().unwrap_or(0));
            continue;
        }
        return Ok(None);
    }
    let Some(a) = a_val else {
        return Ok(None);
    };
    Ok((x_neg_pow >= 1).then_some((scale, a, x_neg_pow)))
}

fn inv_sqrt_radicand(expr: &Expr) -> Option<Expr> {
    let Expr::Pow(base, exp) = expr else {
        return None;
    };
    let r = const_rat(exp)?;
    if r == Rat::from_i64(-1)
        && let Expr::Func(FuncKind::Sqrt, args) = base.as_ref()
        && args.len() == 1
    {
        return Some(args[0].clone());
    }
    if r == Rat::new(Int::from_i64(-1), Int::from_i64(2)).ok()? {
        return Some(base.as_ref().clone());
    }
    None
}

fn pos_sqrt_radicand(expr: &Expr) -> Option<Expr> {
    if let Expr::Func(FuncKind::Sqrt, args) = expr
        && args.len() == 1
    {
        return Some(args[0].clone());
    }
    if let Expr::Pow(base, exp) = expr
        && const_rat(exp) == Rat::new(Int::one(), Int::from_i64(2)).ok()
    {
        return Some(base.as_ref().clone());
    }
    None
}

fn const_rat(expr: &Expr) -> Option<Rat> {
    as_rat(expr).or_else(|| canon(expr).ok().and_then(|e| as_rat(&e)))
}

fn sqrt_rat(value: &Rat) -> Expr {
    match value.checked_exact_sqrt().ok().flatten() {
        Some(root) => rat_to_expr(&root),
        None => Expr::func(FuncKind::Sqrt, vec![rat_to_expr(value)]),
    }
}

fn binom(n: i64, k: i64) -> Result<Rat, Unsupported> {
    let mut acc = Rat::one();
    for i in 1..=k {
        acc = acc
            .checked_mul(&Rat::from_i64(n - i + 1))
            .map_err(num)?
            .checked_div(&Rat::from_i64(i))
            .map_err(num)?;
    }
    Ok(acc)
}

fn flat_mul(expr: &Expr) -> Vec<Expr> {
    let mut out = Vec::new();
    push_mul(expr, &mut out);
    out
}

fn push_mul(expr: &Expr, out: &mut Vec<Expr>) {
    match expr {
        Expr::Mul(items) => items.iter().for_each(|i| push_mul(i, out)),
        Expr::Pow(base, exp)
            if let Some(p) = const_rat(exp)
                .filter(Rat::is_integer)
                .and_then(|r| r.numer().to_i64()) =>
        {
            match base.as_ref() {
                Expr::Mul(items) => {
                    for item in items {
                        push_mul(&Expr::pow(item.clone(), Expr::int(p)), out);
                    }
                }
                Expr::Pow(inner, inner_exp)
                    if let Some(q) = const_rat(inner_exp)
                        .filter(Rat::is_integer)
                        .and_then(|r| r.numer().to_i64()) =>
                {
                    if let Some(prod) = p.checked_mul(q) {
                        push_mul(&Expr::pow(inner.as_ref().clone(), Expr::int(prod)), out);
                    } else {
                        out.push(expr.clone());
                    }
                }
                _ => out.push(expr.clone()),
            }
        }
        other => out.push(other.clone()),
    }
}

fn scaled(value: Expr, scale: &Rat) -> Expr {
    if scale.is_one() {
        value
    } else {
        Expr::mul(vec![rat_to_expr(scale), value])
    }
}

fn num(error: NumError) -> Unsupported {
    crate::canon::eval::to_unsupported(error)
}
