//! Independent exact quadratic-radical conjugate limit checks at `±inf`.

use crate::ast::{DivergenceKind, Expr, FuncKind, SymbolId};
use crate::num::Rat;

use super::{eval, exact_eval, rational_eval, trig_equiv};

struct QuadTerm {
    coeff: Rat,
    p: Rat,
    q: Rat,
    r: Rat,
}

/// Independently proves exact finite quadratic-radical conjugate limits at `±inf`.
pub(crate) fn radical_conjugate_matches(
    body: &Expr,
    var: &SymbolId,
    point: &Expr,
    claimed: &Expr,
) -> bool {
    let Some(value) = radical_conjugate_value(body, var, point) else {
        return false;
    };
    eval::eval_diff_is_zero(claimed, &value) || trig_equiv::equivalent(claimed, &value)
}

/// Independently proves exact divergence of non-cancelling quadratic-radical sums at `±inf`.
pub(crate) fn radical_conjugate_divergence(
    body: &Expr,
    var: &SymbolId,
    point: &Expr,
    kind: DivergenceKind,
) -> bool {
    let Some(positive) = signed_inf(point) else {
        return false;
    };
    let Some((radicals, lin, _)) = split_quad_rad_sum(body, var) else {
        return false;
    };
    let sigma = Rat::from_i64(if positive { 1 } else { -1 });
    let Some(diverges_pos) = quad_rad_divergence_sign(&radicals, &lin, &sigma) else {
        return false;
    };
    (diverges_pos && kind == DivergenceKind::PosInfinity)
        || (!diverges_pos && kind == DivergenceKind::NegInfinity)
}

fn radical_conjugate_value(body: &Expr, var: &SymbolId, point: &Expr) -> Option<Expr> {
    let positive = signed_inf(point)?;
    let sigma = Rat::from_i64(if positive { 1 } else { -1 });
    if let Some((scale, inner)) = split_x_factor(body, var) {
        return scaled_x_rad_finite(&scale, inner, var, &sigma);
    }
    let (radicals, lin, constant) = split_quad_rad_sum(body, var)?;
    match radicals.as_slice() {
        [rad] if !lin.is_zero() => single_rad_finite(rad, &lin, &constant, &sigma),
        [r1, r2] if lin.is_zero() => two_rad_finite(r1, r2, &constant, &sigma),
        _ => None,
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
        if let Some(val) = exact_eval::constant_rational(factor) {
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

fn scaled_x_rad_finite(scale: &Rat, inner: &Expr, var: &SymbolId, sigma: &Rat) -> Option<Expr> {
    let (radicals, lin, constant) = split_quad_rad_sum(inner, var)?;
    let [rad] = radicals.as_slice() else {
        return None;
    };
    if lin.is_zero() || !constant.is_zero() || !rad.q.is_zero() {
        return None;
    }
    let a2 = rad.coeff.checked_mul(&rad.coeff).ok()?;
    let b2 = lin.checked_mul(&lin).ok()?;
    let sb = sigma.checked_mul(&lin).ok()?;
    if a2.checked_mul(&rad.p).ok()? != b2 || rad.coeff.is_positive() == sb.is_positive() {
        return None;
    }
    let num = scale
        .checked_mul(&a2)
        .ok()?
        .checked_mul(&rad.r)
        .ok()?
        .neg_val();
    let den = Rat::from_i64(2).checked_mul(&lin).ok()?;
    Some(rat_expr(&num.checked_div(&den).ok()?))
}

fn single_rad_finite(rad: &QuadTerm, lin: &Rat, constant: &Rat, sigma: &Rat) -> Option<Expr> {
    let a2 = rad.coeff.checked_mul(&rad.coeff).ok()?;
    let b2 = lin.checked_mul(lin).ok()?;
    let sb = sigma.checked_mul(lin).ok()?;
    if a2.checked_mul(&rad.p).ok()? != b2 || rad.coeff.is_positive() == sb.is_positive() {
        return None;
    }
    let num = a2.checked_mul(&rad.q).ok()?;
    let den = Rat::from_i64(2).checked_mul(lin).ok()?;
    let val = constant.checked_sub(&num.checked_div(&den).ok()?).ok()?;
    Some(rat_expr(&val))
}

fn two_rad_finite(r1: &QuadTerm, r2: &QuadTerm, constant: &Rat, sigma: &Rat) -> Option<Expr> {
    let a1_sq = r1.coeff.checked_mul(&r1.coeff).ok()?;
    let a2_sq = r2.coeff.checked_mul(&r2.coeff).ok()?;
    if a1_sq.checked_mul(&r1.p).ok()? != a2_sq.checked_mul(&r2.p).ok()?
        || r1.coeff.is_positive() == r2.coeff.is_positive()
    {
        return None;
    }
    let dq = a1_sq
        .checked_mul(&r1.q)
        .ok()?
        .checked_sub(&a2_sq.checked_mul(&r2.q).ok()?)
        .ok()?;
    let signed = sigma.checked_mul(&dq).ok()?;
    if let Some(s1) = r1.p.checked_exact_sqrt().ok().flatten() {
        let den = Rat::from_i64(2)
            .checked_mul(&r1.coeff)
            .ok()?
            .checked_mul(&s1)
            .ok()?;
        let val = constant.checked_add(&signed.checked_div(&den).ok()?).ok()?;
        return Some(rat_expr(&val));
    }
    let den = Rat::from_i64(2)
        .checked_mul(&r1.coeff)
        .ok()?
        .checked_mul(&r1.p)
        .ok()?;
    let scale = signed.checked_div(&den).ok()?;
    let rad = Expr::mul(vec![
        rat_expr(&scale),
        Expr::func(FuncKind::Sqrt, vec![rat_expr(&r1.p)]),
    ]);
    Some(if constant.is_zero() {
        rad
    } else {
        Expr::add(vec![rat_expr(constant), rad])
    })
}

fn quad_rad_divergence_sign(radicals: &[QuadTerm], lin: &Rat, sigma: &Rat) -> Option<bool> {
    match radicals {
        [rad] if lin.is_zero() => Some(rad.coeff.is_positive()),
        [rad] => {
            let a2p = rad
                .coeff
                .checked_mul(&rad.coeff)
                .ok()?
                .checked_mul(&rad.p)
                .ok()?;
            let b2 = lin.checked_mul(lin).ok()?;
            let sb = sigma.checked_mul(lin).ok()?;
            if a2p == b2 && rad.coeff.is_positive() != sb.is_positive() {
                return None;
            }
            Some(if rad.coeff.is_positive() == sb.is_positive() || a2p > b2 {
                rad.coeff.is_positive()
            } else {
                sb.is_positive()
            })
        }
        [r1, r2] if lin.is_zero() => {
            let lhs = r1
                .coeff
                .checked_mul(&r1.coeff)
                .ok()?
                .checked_mul(&r1.p)
                .ok()?;
            let rhs = r2
                .coeff
                .checked_mul(&r2.coeff)
                .ok()?
                .checked_mul(&r2.p)
                .ok()?;
            if lhs == rhs && r1.coeff.is_positive() != r2.coeff.is_positive() {
                return None;
            }
            Some(
                if r1.coeff.is_positive() == r2.coeff.is_positive() || lhs > rhs {
                    r1.coeff.is_positive()
                } else {
                    r2.coeff.is_positive()
                },
            )
        }
        _ => None,
    }
}

fn split_quad_rad_sum(body: &Expr, var: &SymbolId) -> Option<(Vec<QuadTerm>, Rat, Rat)> {
    let mut items = Vec::new();
    flatten_add(body, &mut items);
    let mut radicals = Vec::new();
    let mut lin = Rat::zero();
    let mut constant = Rat::zero();
    for item in items {
        if let Some(rad) = extract_quad_rad_term(item, var) {
            radicals.push(rad);
            continue;
        }
        let poly = eval::polynomial(item).ok()??;
        let coeffs = rational_eval::univariate(&poly, var)?;
        for (deg, surd) in coeffs {
            if deg > 1 || !surd.b().is_zero() {
                return None;
            }
            if deg == 0 {
                constant = constant.checked_add(surd.a()).ok()?;
            } else {
                lin = lin.checked_add(surd.a()).ok()?;
            }
        }
    }
    (!radicals.is_empty()).then_some((radicals, lin, constant))
}

fn extract_quad_rad_term(expr: &Expr, var: &SymbolId) -> Option<QuadTerm> {
    let mut factors = Vec::new();
    flatten_mul(expr, &mut factors);
    let mut coeff = Rat::one();
    let mut radicand = None;
    for factor in factors {
        if let Some(val) = exact_eval::constant_rational(factor) {
            coeff = coeff.checked_mul(&val).ok()?;
        } else {
            let inner = sqrt_inner(factor)?;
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
    let poly = eval::polynomial(radicand).ok()??;
    let coeffs = rational_eval::univariate(&poly, var)?;
    if coeffs.keys().next_back().copied() != Some(2) {
        return None;
    }
    let (mut p, mut q, mut r) = (Rat::zero(), Rat::zero(), Rat::zero());
    for (deg, surd) in coeffs {
        if !surd.b().is_zero() {
            return None;
        }
        if deg == 2 {
            p = surd.a().clone();
        } else if deg == 1 {
            q = surd.a().clone();
        } else if deg == 0 {
            r = surd.a().clone();
        }
    }
    p.is_positive().then_some(QuadTerm { coeff, p, q, r })
}

fn sqrt_inner(expr: &Expr) -> Option<&Expr> {
    match expr {
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => Some(&args[0]),
        Expr::Pow(base, exponent)
            if exact_eval::constant_rational(exponent).is_some_and(|val| {
                val.numer().to_i64() == Some(1) && val.denom().to_i64() == Some(2)
            }) =>
        {
            Some(base.as_ref())
        }
        _ => None,
    }
}

fn signed_inf(point: &Expr) -> Option<bool> {
    if point.is_pos_infinity() {
        Some(true)
    } else if point.is_neg_infinity() {
        Some(false)
    } else {
        None
    }
}

pub(crate) fn rat_expr(value: &Rat) -> Expr {
    if value.is_integer() {
        Expr::Int(value.numer().clone())
    } else {
        Expr::Rat(value.clone())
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
