//! Independent TCB verification for extended power-series radius and interval certificates:
//! covers `R = 0`, `R = +inf`, `x^{m*n + b}` (`m in 1..=4`), factorials, `n^n`,
//! `(ln n)^n`, rational-degree endpoints, fractional p-series, and log endpoints.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{Endpoint, Expr, FuncKind, Interval, SeriesConvergence, SymbolId};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use super::domain_check::substitute_expr;
use super::exact_eval::constant_rational;
use super::m4_support::{int_value, same};
use super::numeric_eval::rat_expr;
use super::series_power_end::{
    combine_mul, endpoint_converges, flatten_mul, linear_int_exp, peel_int_pow, peel_rat_pow,
    rational_base_ratio,
};
use super::series_verify::SumParts;

#[derive(Debug, Clone)]
enum Radius {
    Zero,
    Finite(Rat),
    Inf,
}

struct PowerParts {
    coeff: Expr,
    x_var: SymbolId,
    center: Rat,
    scale: Rat,
    stride: i64,
}

/// Independently verifies extended power-series radius and interval claims.
pub(super) fn verify_extended(parts: &SumParts, series: &SeriesConvergence) -> Option<bool> {
    let lower = int_value(&parts.lower)?;
    let pp = extract_general_power(&parts.body, &parts.var, lower)?;
    if super::series_classical_sums::body_has_pole_from(&pp.coeff, &parts.var, lower) {
        return Some(false);
    }
    let radius_claimed = series.radius.as_ref()?;
    let interval = series.interval.as_ref()?;
    let r_u = coeff_radius(&pp.coeff, &parts.var, lower)?;
    match r_u {
        Radius::Inf => Some(
            radius_claimed.is_pos_infinity()
                && matches!(interval.lower().endpoint(), Endpoint::NegInf)
                && !interval.lower().is_inclusive()
                && matches!(interval.upper().endpoint(), Endpoint::PosInf)
                && !interval.upper().is_inclusive(),
        ),
        Radius::Zero => {
            let c = rat_expr(&pp.center);
            let (Endpoint::Finite(lo), Endpoint::Finite(hi)) =
                (interval.lower().endpoint(), interval.upper().endpoint())
            else {
                return Some(false);
            };
            Some(
                same(radius_claimed, &Expr::int(0))
                    && interval.lower().is_inclusive()
                    && interval.upper().is_inclusive()
                    && same(lo, &c)
                    && same(hi, &c),
            )
        }
        Radius::Finite(ru) => {
            verify_finite_radius(&pp, &ru, parts, lower, radius_claimed, interval)
        }
    }
}

fn verify_finite_radius(
    pp: &PowerParts,
    ru: &Rat,
    parts: &SumParts,
    lower: i64,
    radius_claimed: &Expr,
    interval: &Interval,
) -> Option<bool> {
    let (Endpoint::Finite(lo), Endpoint::Finite(hi)) =
        (interval.lower().endpoint(), interval.upper().endpoint())
    else {
        return Some(false);
    };
    if let Some(root) = exact_nth_root_rat(ru, pp.stride) {
        let r_x = root.checked_div(&pp.scale.abs()).ok()?;
        if !same(radius_claimed, &rat_expr(&r_x)) {
            return Some(false);
        }
        let exp_lo = rat_expr(&pp.center.checked_sub(&r_x).ok()?);
        let exp_hi = rat_expr(&pp.center.checked_add(&r_x).ok()?);
        if !same(lo, &exp_lo) || !same(hi, &exp_hi) {
            return Some(false);
        }
        let lo_conv = endpoint_converges(
            &substitute_expr(&parts.body, &pp.x_var, &exp_lo),
            &parts.var,
            lower,
        )?;
        let hi_conv = endpoint_converges(
            &substitute_expr(&parts.body, &pp.x_var, &exp_hi),
            &parts.var,
            lower,
        )?;
        return Some(
            lo_conv == interval.lower().is_inclusive()
                && hi_conv == interval.upper().is_inclusive(),
        );
    }
    if pp.stride == 2 && ru.is_positive() {
        let r_surd = QuadSurd::from_sqrt_rat(ru)
            .ok()?
            .checked_div(&QuadSurd::from_rat(&pp.scale.abs()))
            .ok()?;
        let c_surd = QuadSurd::from_rat(&pp.center);
        let exp_lo = c_surd.checked_sub(&r_surd).ok()?.to_expr();
        let exp_hi = c_surd.checked_add(&r_surd).ok()?.to_expr();
        if !same(radius_claimed, &r_surd.to_expr()) || !same(lo, &exp_lo) || !same(hi, &exp_hi) {
            return Some(false);
        }
        let end_term = Expr::mul(vec![
            pp.coeff.clone(),
            Expr::pow(rat_expr(ru), Expr::Symbol(parts.var.clone())),
        ]);
        let end_conv = endpoint_converges(&end_term, &parts.var, lower)?;
        return Some(
            end_conv == interval.lower().is_inclusive()
                && end_conv == interval.upper().is_inclusive(),
        );
    }
    None
}

fn extract_general_power(body: &Expr, index: &SymbolId, lower: i64) -> Option<PowerParts> {
    let mut syms = body.free_symbols().into_iter().filter(|s| s != index);
    let x_var = syms.next()?;
    if syms.next().is_some() {
        return None;
    }
    let mut factors = Vec::new();
    flatten_mul(body, &mut factors);
    let mut kept = Vec::new();
    let mut found: Option<(Rat, Rat, i64)> = None;
    for f in &factors {
        if !f.free_symbols().contains(&x_var) {
            kept.push(f.clone());
            continue;
        }
        if found.is_some() {
            return None;
        }
        let Expr::Pow(base, exp) = f else {
            return None;
        };
        if base.free_symbols().contains(index) {
            return None;
        }
        let (stride, offset) = linear_int_exp(exp, index)?;
        if !(1..=4).contains(&stride) || stride.checked_mul(lower)?.checked_add(offset)? < 0 {
            return None;
        }
        let poly = UniPoly::from_expr(base, &x_var).ok()??;
        if poly.degree() != Some(1) {
            return None;
        }
        let slope = poly.coeff(1);
        let center = poly.coeff(0).neg_val().checked_div(&slope).ok()?;
        found = Some((center, slope, stride));
    }
    let (center, scale, stride) = found?;
    Some(PowerParts {
        coeff: combine_mul(kept),
        x_var,
        center,
        scale,
        stride,
    })
}

fn coeff_radius(coeff: &Expr, var: &SymbolId, lower: i64) -> Option<Radius> {
    if let Some(root_r) = root_growth_radius(coeff, var, lower) {
        return Some(root_r);
    }
    let (const_ratio, num, den) = ratio_limit_parts(coeff, var, lower)?;
    if const_ratio.is_zero() {
        return None;
    }
    match num.degree()?.cmp(&den.degree()?) {
        Ordering::Less => Some(Radius::Inf),
        Ordering::Greater => Some(Radius::Zero),
        Ordering::Equal => {
            let lead = num
                .leading_coeff()?
                .checked_div(den.leading_coeff()?)
                .ok()?;
            let limit = const_ratio.checked_mul(&lead).ok()?.abs();
            (!limit.is_zero())
                .then(|| limit.checked_recip().ok())
                .flatten()
                .map(Radius::Finite)
        }
    }
}

fn root_growth_radius(coeff: &Expr, var: &SymbolId, lower: i64) -> Option<Radius> {
    let mut factors = Vec::new();
    flatten_mul(coeff, &mut factors);
    let mut growth_exp = 0i64;
    for f in &factors {
        if !f.free_symbols().contains(var) {
            if constant_rational(f).is_some_and(|r| r.is_zero()) {
                return None;
            }
            continue;
        }
        if let Some((base, outer_p)) = peel_int_pow(f)
            && let Expr::Pow(b, e) = base
            && let Some((slope, _)) = linear_int_exp(e, var)
        {
            let eff = slope.checked_mul(outer_p)?;
            if b.free_symbols().is_empty() {
                continue;
            }
            if is_unbounded_pos_base(b, var, lower) {
                growth_exp = growth_exp.checked_add(eff)?;
                continue;
            }
            return None;
        }
        if !is_slow_or_const(f, var, lower) {
            return None;
        }
    }
    match growth_exp.cmp(&0) {
        Ordering::Less => Some(Radius::Inf),
        Ordering::Greater => Some(Radius::Zero),
        Ordering::Equal => None,
    }
}

fn is_unbounded_pos_base(base: &Expr, var: &SymbolId, lower: i64) -> bool {
    if let Ok(Some(poly)) = UniPoly::from_expr(base, var) {
        return poly.degree().is_some_and(|d| d >= 1)
            && poly.leading_coeff().is_some_and(|c| c.is_positive())
            && poly
                .eval_rat(&Rat::from_i64(lower))
                .is_ok_and(|v| v.is_positive());
    }
    if let Expr::Func(FuncKind::Ln, args) = base
        && args.len() == 1
        && let Ok(Some(poly)) = UniPoly::from_expr(&args[0], var)
    {
        return poly.degree() == Some(1)
            && poly.coeff(1).is_positive()
            && poly
                .eval_rat(&Rat::from_i64(lower))
                .is_ok_and(|v| v > Rat::one());
    }
    false
}

fn is_slow_or_const(f: &Expr, var: &SymbolId, lower: i64) -> bool {
    if !f.free_symbols().contains(var) {
        return true;
    }
    if let Some((base, exp)) = peel_rat_pow(f) {
        if let Ok(Some(poly)) = UniPoly::from_expr(base, var) {
            return !poly.is_zero();
        }
        if let Expr::Func(FuncKind::Ln, args) = base
            && args.len() == 1
            && let Ok(Some(poly)) = UniPoly::from_expr(&args[0], var)
        {
            return poly.degree() == Some(1)
                && poly.coeff(1).is_positive()
                && poly.eval_rat(&Rat::from_i64(lower)).is_ok_and(|v| {
                    if exp.is_positive() {
                        v >= Rat::one()
                    } else {
                        v > Rat::one()
                    }
                });
        }
    }
    false
}

pub(super) fn ratio_limit_parts(
    coeff: &Expr,
    var: &SymbolId,
    lower: i64,
) -> Option<(Rat, UniPoly, UniPoly)> {
    let mut factors = Vec::new();
    flatten_mul(coeff, &mut factors);
    let mut const_ratio = Rat::one();
    let mut num = UniPoly::constant(Rat::one());
    let mut den = UniPoly::constant(Rat::one());
    for f in &factors {
        if !f.free_symbols().contains(var) {
            if constant_rational(f).is_some_and(|r| r.is_zero()) {
                return None;
            }
            continue;
        }
        if let Some((base, p)) = peel_int_pow(f) {
            if let Expr::Func(FuncKind::Factorial, args) = base
                && args.len() == 1
            {
                let step = factorial_step(&args[0], var, lower)?;
                apply_poly_pow(&mut num, &mut den, &step, p)?;
                continue;
            }
            if let Expr::Pow(b, e) = base
                && let Some((slope, _)) = linear_int_exp(e, var)
            {
                let bv = if !b.free_symbols().contains(var) {
                    constant_rational(b)?
                } else {
                    rational_base_ratio(b, var, lower)?
                };
                if bv.is_zero() {
                    return None;
                }
                let eff = i32::try_from(slope.checked_mul(p)?).ok()?;
                const_ratio = const_ratio
                    .checked_mul(&bv.abs().checked_pow(eff).ok()?)
                    .ok()?;
                continue;
            }
        }
        if is_slow_or_const(f, var, lower) {
            continue;
        }
        return None;
    }
    Some((const_ratio, num, den))
}

fn factorial_step(arg: &Expr, var: &SymbolId, lower: i64) -> Option<UniPoly> {
    let (k, c) = linear_int_exp(arg, var)?;
    if !(1..=4).contains(&k) || k.checked_mul(lower)?.checked_add(c)? < 0 {
        return None;
    }
    let mut prod = UniPoly::constant(Rat::one());
    for j in 1..=k {
        let lin =
            UniPoly::from_coeffs(vec![Rat::from_i64(c.checked_add(j)?), Rat::from_i64(k)]).ok()?;
        prod = prod.checked_mul(&lin).ok()?;
    }
    Some(prod)
}

fn apply_poly_pow(num: &mut UniPoly, den: &mut UniPoly, step: &UniPoly, p: i64) -> Option<()> {
    if p.unsigned_abs() > 4 {
        return None;
    }
    let target = if p > 0 { num } else { den };
    for _ in 0..p.unsigned_abs() {
        *target = target.checked_mul(step).ok()?;
    }
    Some(())
}

fn exact_nth_root_rat(r: &Rat, m: i64) -> Option<Rat> {
    if !r.is_positive() {
        return None;
    }
    if m == 1 {
        return Some(r.clone());
    }
    let m_u32 = u32::try_from(m).ok()?;
    let n_root = exact_nth_root_i64(r.numer().to_i64()?, m_u32)?;
    let d_root = exact_nth_root_i64(r.denom().to_i64()?, m_u32)?;
    Rat::from_i64(n_root)
        .checked_div(&Rat::from_i64(d_root))
        .ok()
}

fn exact_nth_root_i64(v: i64, m: u32) -> Option<i64> {
    if v <= 0 {
        return None;
    }
    if v == 1 {
        return Some(1);
    }
    let est = (v as f64).powf(1.0 / f64::from(m)).round() as i64;
    ((est.saturating_sub(2).max(1))..=(est.saturating_add(2)))
        .find(|&cand| cand.checked_pow(m) == Some(v))
}
