//! Extended power-series radius and interval solver:
//! handles `R = 0`, `R = +inf`, `x^{m*n + b}` (`m in 1..=4`), factorials, `n^n`,
//! `(ln n)^n`, rational-degree endpoints, fractional p-series, and log endpoints.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{
    Bound, ConvergenceVerdict, Expr, FuncKind, Interval, SeriesCheckKind, SeriesConvergence,
    SeriesTestKind, SymbolId, Unsupported,
};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use super::kernels::KernelOutcome;
use super::limits_helpers::{rat_expr, substitute};
use super::m4_series_conic_steps::{radius_detail, two_step_series};
use super::series_power_end::{
    combine_mul, const_rat, endpoint_converges, flatten_mul, linear_int_exp, peel_int_pow,
    peel_rat_pow, rational_base_ratio,
};

#[derive(Debug, Clone)]
pub(super) struct PowerParts {
    pub(super) coeff: Expr,
    pub(super) center: Rat,
    pub(super) scale: Rat,
    pub(super) stride: i64,
}

#[derive(Debug, Clone)]
enum Radius {
    Zero,
    Finite(Rat),
    Inf,
}

/// Solves extended power series when the core `series_power` path declines.
pub(super) fn solve_extended(
    node: &Expr,
    body: &Expr,
    var: &SymbolId,
    center_var: &SymbolId,
    lower: i64,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some(parts) = split_general_power(body, var, center_var, lower) else {
        return Ok(None);
    };
    if super::series_conv::undefined_in_range(&parts.coeff, var, lower)? {
        return Err(Unsupported::OutOfScope("series_undefined_term"));
    }
    let Some(r_u) = coeff_radius(&parts.coeff, var, lower) else {
        return Ok(None);
    };
    let Some((radius_expr, interval)) =
        build_radius_interval(&parts, r_u, body, var, center_var, lower)
    else {
        return Ok(None);
    };
    let answer = SeriesConvergence {
        verdict: ConvergenceVerdict::ConvergesAbsolutely,
        test: SeriesTestKind::RatioTest,
        radius: Some(radius_expr),
        interval: Some(interval),
        sum: None,
    };
    let args = super::steps_m4_series::series_shapes(body, var, None);
    let detail = radius_detail(&parts.coeff, var);
    Ok(two_step_series(
        node,
        SeriesCheckKind::PowerRadiusAndInterval,
        detail,
        args,
        "series_power_radius",
        answer,
    ))
}

fn build_radius_interval(
    parts: &PowerParts,
    r_u: Radius,
    body: &Expr,
    var: &SymbolId,
    x_var: &SymbolId,
    lower: i64,
) -> Option<(Expr, Interval)> {
    match r_u {
        Radius::Inf => {
            let iv = Interval::new(Bound::neg_inf(), Bound::pos_inf()).ok()?;
            Some((Expr::infinity(), iv))
        }
        Radius::Zero => {
            let c = rat_expr(&parts.center);
            let iv = Interval::new(Bound::closed(c.clone()), Bound::closed(c)).ok()?;
            Some((Expr::int(0), iv))
        }
        Radius::Finite(ru) => {
            if let Some(root) = exact_nth_root_rat(&ru, parts.stride) {
                let r_x = root.checked_div(&parts.scale.abs()).ok()?;
                let lo = parts.center.checked_sub(&r_x).ok()?;
                let hi = parts.center.checked_add(&r_x).ok()?;
                let lo_term = substitute(body, x_var, &rat_expr(&lo));
                let hi_term = substitute(body, x_var, &rat_expr(&hi));
                let left_conv = endpoint_converges(&lo_term, var, lower)?;
                let right_conv = endpoint_converges(&hi_term, var, lower)?;
                let lo_b = bound_from(rat_expr(&lo), left_conv);
                let hi_b = bound_from(rat_expr(&hi), right_conv);
                return Some((rat_expr(&r_x), Interval::new(lo_b, hi_b).ok()?));
            }
            if parts.stride == 2 && ru.is_positive() {
                let r_surd = QuadSurd::from_sqrt_rat(&ru)
                    .ok()?
                    .checked_div(&QuadSurd::from_rat(&parts.scale.abs()))
                    .ok()?;
                let c_surd = QuadSurd::from_rat(&parts.center);
                let lo_e = c_surd.checked_sub(&r_surd).ok()?.to_expr();
                let hi_e = c_surd.checked_add(&r_surd).ok()?.to_expr();
                let end_term = Expr::mul(vec![
                    parts.coeff.clone(),
                    Expr::pow(rat_expr(&ru), Expr::Symbol(var.clone())),
                ]);
                let end_conv = endpoint_converges(&end_term, var, lower)?;
                let iv =
                    Interval::new(bound_from(lo_e, end_conv), bound_from(hi_e, end_conv)).ok()?;
                return Some((r_surd.to_expr(), iv));
            }
            None
        }
    }
}

fn bound_from(value: Expr, closed: bool) -> Bound {
    if closed {
        Bound::closed(value)
    } else {
        Bound::open(value)
    }
}

pub(super) fn split_general_power(
    body: &Expr,
    var: &SymbolId,
    x_var: &SymbolId,
    lower: i64,
) -> Option<PowerParts> {
    let mut factors = Vec::new();
    flatten_mul(body, &mut factors);
    let mut kept = Vec::new();
    let mut found: Option<(Rat, Rat, i64)> = None;
    for factor in &factors {
        if !factor.free_symbols().contains(x_var) {
            kept.push(factor.clone());
            continue;
        }
        if found.is_some() {
            return None;
        }
        let Expr::Pow(base, exp) = factor else {
            return None;
        };
        if base.free_symbols().contains(var) {
            return None;
        }
        let (stride, offset) = linear_int_exp(exp, var)?;
        if !(1..=4).contains(&stride) || stride.checked_mul(lower)?.checked_add(offset)? < 0 {
            return None;
        }
        let poly = UniPoly::from_expr(base, x_var).ok()??;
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
        center,
        scale,
        stride,
    })
}

fn coeff_radius(coeff: &Expr, var: &SymbolId, lower: i64) -> Option<Radius> {
    if let Some(root_r) = root_growth_radius(coeff, var, lower) {
        return Some(root_r);
    }
    let (const_ratio, num_poly, den_poly) = ratio_limit_parts(coeff, var, lower)?;
    if const_ratio.is_zero() {
        return None;
    }
    match num_poly.degree()?.cmp(&den_poly.degree()?) {
        Ordering::Less => Some(Radius::Inf),
        Ordering::Greater => Some(Radius::Zero),
        Ordering::Equal => {
            let lead = num_poly
                .leading_coeff()?
                .checked_div(den_poly.leading_coeff()?)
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
            if const_rat(f).is_some_and(|r| r.is_zero()) {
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
            if const_rat(f).is_some_and(|r| r.is_zero()) {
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
                    const_rat(b)?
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
