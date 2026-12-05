//! M4-08 power-series radius and interval plus shared analysis primitives.
//!
//! The radius solver, the endpoint recheck and the Leibniz, comparison and
//! telescoping detectors shared with the convergence battery live here.
#![forbid(unsafe_code)]
use core::cmp::Ordering;

use crate::ast::{
    Answer, Bound, ConvergenceVerdict, Expr, Interval, Obligation, SeriesCheckKind,
    SeriesConvergence, SeriesTestKind, SymbolId, Unsupported,
};
use crate::canon::canon;
use crate::num::Rat;
use crate::poly::rational::extract_rational;
use crate::poly::unipoly::UniPoly;

use super::kernels::{KernelOutcome, outcome};
use super::limits_helpers::{rat_expr, substitute};
use super::series_conv::{
    ConvResult, InfLimit, absolute, diverges, geometric_parts, int_value, limit_at_inf, npow,
    pseries_power,
};

/// Shifts of `c / ((k + a)(k + b))` with an exact factor.
pub(crate) struct TeleParts {
    pub(crate) coeff: Rat,
    pub(crate) shift_a: i64,
    pub(crate) shift_b: i64,
}

/// Detects a telescoping fraction with integer shifts.
pub(crate) fn telescope_parts(body: &Expr, var: &SymbolId) -> Option<TeleParts> {
    let form = extract_rational(body, var).ok()??;
    if form.numer.degree().is_some_and(|degree| degree > 0) || form.denom.degree() != Some(2) {
        return None;
    }
    let coeff = form.numer.leading_coeff()?.clone();
    let (linear, constant) = (form.denom.coeff(1), form.denom.coeff(0));
    let disc = linear
        .checked_mul(&linear)
        .ok()?
        .checked_sub(&constant.checked_mul(&Rat::from_i64(4)).ok()?)
        .ok()?;
    let root = disc.checked_exact_sqrt().ok()??;
    let two = Rat::from_i64(2);
    let neg_b = form.denom.coeff(1).neg_val();
    let first = neg_b.checked_add(&root).ok()?.checked_div(&two).ok()?;
    let second = neg_b.checked_sub(&root).ok()?.checked_div(&two).ok()?;
    if !first.is_integer() || !second.is_integer() {
        return None;
    }
    let (mut low, mut high) = (
        first.numer().to_i64()?.checked_neg()?,
        second.numer().to_i64()?.checked_neg()?,
    );
    if low == high {
        return None;
    }
    if low > high {
        core::mem::swap(&mut low, &mut high);
    }
    Some(TeleParts {
        coeff,
        shift_a: low,
        shift_b: high,
    })
}

/// Alternating factor split, mirroring the independent certificate.
pub(crate) fn alternating_base(body: &Expr, var: &SymbolId) -> Option<Expr> {
    let Expr::Mul(items) = body else {
        return None;
    };
    let mut kept = Vec::new();
    let mut found = false;
    for item in items {
        let alt = match item {
            Expr::Pow(base, exponent) => {
                super::series_conv::rat_value(base).is_some_and(|value| value == Rat::from_i64(-1))
                    && matches!(exponent.as_ref(), Expr::Symbol(name) if name == var)
            }
            _ => false,
        };
        if alt {
            found = true;
        } else {
            kept.push(item.clone());
        }
    }
    if !found {
        return None;
    }
    if kept.len() == 1 {
        return kept.pop();
    }
    Some(if kept.is_empty() {
        Expr::int(1)
    } else {
        Expr::mul(kept)
    })
}
/// True when `base` provably decreases for `var >= start`.
pub(crate) fn decreasing(base: &Expr, var: &SymbolId, start: i64) -> bool {
    let shifted = Expr::add(vec![Expr::Symbol(var.clone()), Expr::int(1)]);
    let change = Expr::add(vec![
        substitute(base, var, &shifted),
        Expr::mul(vec![Expr::int(-1), base.clone()]),
    ]);
    tail_nonpositive(&change, var, start)
}
/// True when `expr <= 0` for all `var >= start`, by exact tail signs.
fn tail_nonpositive(expr: &Expr, var: &SymbolId, start: i64) -> bool {
    let tail = SymbolId::new("leibniz_tail");
    if expr.free_symbols().contains(&tail) {
        return false;
    }
    let shifted = substitute(
        expr,
        var,
        &Expr::add(vec![Expr::Symbol(tail.clone()), Expr::int(start)]),
    );
    let Ok(Some(form)) = extract_rational(&shifted, &tail) else {
        return false;
    };
    if form.denom.coeff(0).is_zero() {
        return false;
    }
    let (top, bottom) = (sign_of(form.numer.coeffs()), sign_of(form.denom.coeffs()));
    matches!(
        (top, bottom),
        (Some(Ordering::Less), Some(Ordering::Greater))
            | (Some(Ordering::Greater), Some(Ordering::Less))
            | (Some(Ordering::Equal), Some(Ordering::Greater))
            | (Some(Ordering::Equal), Some(Ordering::Less))
    )
}
fn sign_of(coeffs: &[Rat]) -> Option<Ordering> {
    let mut seen = (false, false);
    for coeff in coeffs {
        if coeff.is_zero() {
            continue;
        }
        if coeff.is_positive() {
            seen.0 = true;
        } else {
            seen.1 = true;
        }
    }
    match seen {
        (true, true) => None,
        (true, false) => Some(Ordering::Greater),
        (false, true) => Some(Ordering::Less),
        (false, false) => Some(Ordering::Equal),
    }
}
/// Limit comparison against `1 / n^p`, with an exact positive limit.
pub(crate) fn comparison_term(body: &Expr, var: &SymbolId) -> Option<ConvResult> {
    let form = extract_rational(body, var).ok()??;
    if form.numer.is_zero() {
        return None;
    }
    let gap = form.denom.degree()?.checked_sub(form.numer.degree()?)?;
    if gap < 1 {
        return None;
    }
    let power = i64::try_from(gap).ok()?;
    let scaled = canon(&Expr::mul(vec![body.clone(), npow(var, power)])).ok()?;
    let InfLimit::Finite(limit) = limit_at_inf(&scaled, var)? else {
        return None;
    };
    if !limit.is_positive() {
        return None;
    }
    let base = if gap > 1 {
        absolute(SeriesTestKind::LimitComparison, None)
    } else {
        diverges(SeriesTestKind::LimitComparison)
    };
    Some(ConvResult {
        comparison: Some(npow(var, -power)),
        ..base
    })
}
/// Endpoint recheck mirroring the independent certificate exactly.
pub(crate) fn endpoint_converges(term: &Expr, var: &SymbolId, lower: i64) -> Option<bool> {
    if let Some(parts) = geometric_parts(term, var) {
        return Some(super::series_conv::abs_compare_one(&parts.ratio)? == Ordering::Greater);
    }
    if let Some(power) = pseries_power(term, var) {
        return Some(power.checked_sub(&Rat::one()).ok()?.is_positive());
    }
    if let Some(base) = alternating_base(term, var) {
        match limit_at_inf(&base, var)? {
            InfLimit::Zero => return Some(decreasing(&base, var, lower)),
            _ => return Some(false),
        }
    }
    None
}
/// Solves a power series radius with both endpoints tested.
pub(crate) fn kernel(problem: &Expr, current: &Expr) -> Result<Option<KernelOutcome>, Unsupported> {
    let node = match current {
        Expr::Sum { .. } => current,
        _ => problem,
    };
    let Expr::Sum {
        body,
        var,
        lower,
        upper,
    } = node
    else {
        return Ok(None);
    };
    if !upper.is_pos_infinity() {
        return Ok(None);
    }
    let Some(center_var) = ({
        let mut names = body.free_symbols();
        names.remove(var);
        (names.len() == 1)
            .then(|| names.into_iter().next())
            .flatten()
    }) else {
        return Ok(None);
    };
    let Some(lower) = int_value(lower) else {
        return Ok(None);
    };
    let Some((coeff, center)) = split_power(body, var, &center_var) else {
        return Ok(None);
    };
    let Some(radius) = radius_of(&coeff, var) else {
        return Ok(None);
    };
    let Some(interval) = interval_of(&center, &radius, body, var, &center_var, lower) else {
        return Ok(None);
    };
    let answer = SeriesConvergence {
        verdict: ConvergenceVerdict::ConvergesAbsolutely,
        test: SeriesTestKind::RatioTest,
        radius: Some(radius),
        interval: Some(interval),
        sum: None,
    };
    let args = super::steps_m4_series::series_shapes(body, var, None);
    Ok(Some(outcome(
        node.clone(),
        Obligation::SeriesCheck {
            kind: SeriesCheckKind::PowerRadiusAndInterval,
        },
        Some(Answer::Series(answer)),
        args,
    )))
}
fn split_power(body: &Expr, var: &SymbolId, center_var: &SymbolId) -> Option<(Expr, Expr)> {
    match body {
        Expr::Pow(base, exponent)
            if matches!(exponent.as_ref(), Expr::Symbol(name) if name == var)
                && !base.free_symbols().contains(var) =>
        {
            Some((Expr::int(1), power_center(base, center_var)?))
        }
        Expr::Mul(items) => {
            let mut coeff = Expr::int(1);
            let mut center = None;
            for item in items {
                if !item.free_symbols().contains(center_var) {
                    coeff = Expr::mul(vec![coeff, item.clone()]);
                    continue;
                }
                let Expr::Pow(base, exponent) = item else {
                    return None;
                };
                if !matches!(exponent.as_ref(), Expr::Symbol(name) if name == var)
                    || base.free_symbols().contains(var)
                    || center.is_some()
                {
                    return None;
                }
                center = Some(power_center(base, center_var)?);
            }
            Some((canon(&coeff).ok()?, center?))
        }
        _ => None,
    }
}
fn power_center(base: &Expr, center_var: &SymbolId) -> Option<Expr> {
    let poly = UniPoly::from_expr(base, center_var).ok()??;
    if poly.degree() != Some(1) {
        return None;
    }
    if poly.coeff(1).is_one() {
        Some(rat_expr(&poly.coeff(0).neg_val()))
    } else if poly.coeff(1).neg_val().is_one() {
        Some(rat_expr(&poly.coeff(0)))
    } else {
        None
    }
}
fn radius_of(coeff: &Expr, var: &SymbolId) -> Option<Expr> {
    if canon(coeff).ok()? == Expr::int(0) {
        return None;
    }
    if !coeff.free_symbols().contains(var) {
        return Some(Expr::int(1));
    }
    let shifted = Expr::add(vec![Expr::Symbol(var.clone()), Expr::int(1)]);
    let quotient = canon(&Expr::mul(vec![
        substitute(coeff, var, &shifted),
        Expr::pow(coeff.clone(), Expr::int(-1)),
    ]))
    .ok()?;
    let InfLimit::Finite(limit) = limit_at_inf(&quotient, var)? else {
        return None;
    };
    if limit.is_zero() {
        return None;
    }
    Some(rat_expr(&limit.abs().checked_recip().ok()?))
}
fn interval_of(
    center: &Expr,
    radius: &Expr,
    body: &Expr,
    var: &SymbolId,
    center_var: &SymbolId,
    lower: i64,
) -> Option<Interval> {
    let low = canon(&Expr::add(vec![
        center.clone(),
        Expr::mul(vec![Expr::int(-1), radius.clone()]),
    ]))
    .ok()?;
    let high = canon(&Expr::add(vec![center.clone(), radius.clone()])).ok()?;
    let left = endpoint_converges(&substitute(body, center_var, &low), var, lower)?;
    let right = endpoint_converges(&substitute(body, center_var, &high), var, lower)?;
    let lo = if left {
        Bound::closed(low)
    } else {
        Bound::open(low)
    };
    let hi = if right {
        Bound::closed(high)
    } else {
        Bound::open(high)
    };
    Interval::new(lo, hi).ok()
}
