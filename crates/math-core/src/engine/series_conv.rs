//! M4-08 infinite-series convergence battery and shared sum detectors.
//!
//! Exact structural tests (geometric, nth-term, p-series, telescoping,
//! comparison, Leibniz, ratio, root). Every verdict mirrors an independent
//! certificate, so only provable claims are emitted.

#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{
    Answer, ConvergenceVerdict, Expr, Obligation, SeriesCheckKind, SeriesConvergence,
    SeriesTestKind, SymbolId, Unsupported,
};
use crate::canon::canon;
use crate::num::Rat;
use crate::poly::rational::extract_rational;

use super::kernels::{KernelOutcome, outcome};
use super::limits_helpers::{rat_expr, substitute};
use super::series_power::{alternating_base, comparison_term, decreasing};

/// Exact integer literal.
pub(crate) fn int_value(expr: &Expr) -> Option<i64> {
    let value = rat_value(expr)?;
    if !value.is_integer() {
        return None;
    }
    value.numer().to_i64()
}

/// Exact rational literal.
pub(crate) fn rat_value(expr: &Expr) -> Option<Rat> {
    match expr {
        Expr::Int(value) => Some(Rat::from_int(value.clone())),
        Expr::Rat(value) => Some(value.clone()),
        _ => None,
    }
}
fn neg(expr: Expr) -> Expr {
    Expr::mul(vec![Expr::int(-1), expr])
}
fn inv(expr: Expr) -> Expr {
    Expr::pow(expr, Expr::int(-1))
}

pub(crate) fn npow(var: &SymbolId, k: i64) -> Expr {
    Expr::pow(Expr::Symbol(var.clone()), Expr::int(k))
}

/// Infinite telescoping series with its exact sum, via limit comparison.
pub(crate) fn telescoping_term(body: &Expr, var: &SymbolId, lower: i64) -> Option<ConvResult> {
    let parts = super::series_power::telescope_parts(body, var)?;
    if !parts.coeff.is_positive() {
        return None;
    }
    let scaled = canon(&Expr::mul(vec![body.clone(), npow(var, 2)])).ok()?;
    let limit = match limit_at_inf(&scaled, var)? {
        InfLimit::Finite(value) => value,
        _ => return None,
    };
    if !limit.is_positive() {
        return None;
    }
    let (scale, head) = super::series::telescope_head(&parts, lower)?;
    let sum = rat_expr(&scale.checked_mul(&head).ok()?);
    Some(ConvResult {
        verdict: ConvergenceVerdict::ConvergesAbsolutely,
        test: SeriesTestKind::LimitComparison,
        sum: Some(sum),
        comparison: Some(npow(var, -2)),
    })
}

/// Slope of an expression linear in `var`.
pub(crate) fn linear_slope(expr: &Expr, var: &SymbolId) -> Option<Rat> {
    match expr {
        Expr::Symbol(name) if name == var => Some(Rat::one()),
        Expr::Int(_) | Expr::Rat(_) => Some(Rat::zero()),
        Expr::Add(items) => {
            let mut total = Rat::zero();
            for item in items {
                let slope = linear_slope(item, var)?;
                total = total.checked_add(&slope).ok()?;
            }
            Some(total)
        }
        Expr::Mul(items) => {
            let mut slope = Rat::one();
            let mut seen = false;
            for item in items {
                if item.free_symbols().contains(var) {
                    if seen {
                        return None;
                    }
                    seen = true;
                    let child = linear_slope(item, var)?;
                    slope = slope.checked_mul(&child).ok()?;
                } else {
                    slope = slope.checked_mul(&rat_value(item)?).ok()?;
                }
            }
            Some(slope)
        }
        _ => None,
    }
}

/// Constant ratio of `c * r^n` with an exact `r`.
pub(crate) struct GeoParts {
    pub(crate) ratio: Expr,
}

/// Detects `c * r^n` with a variable-free base and integer slope/shift.
pub(crate) fn geometric_parts(body: &Expr, var: &SymbolId) -> Option<GeoParts> {
    let mut ratio = Expr::int(1);
    if body.free_symbols().contains(var) {
        let factors: Vec<&Expr> = match body {
            Expr::Mul(items) => items.iter().collect(),
            _ => vec![body],
        };
        for factor in factors {
            if !factor.free_symbols().contains(var) {
                continue;
            }
            let Expr::Pow(base, exponent) = factor else {
                return None;
            };
            if base.free_symbols().contains(var) {
                return None;
            }
            let slope = linear_slope(exponent, var)?;
            let shift = rat_value(&canon(&substitute(exponent, var, &Expr::int(0))).ok()?)?;
            if slope.is_zero() || !slope.is_integer() || !shift.is_integer() {
                return None;
            }
            let base = base.as_ref().clone();
            ratio = Expr::mul(vec![ratio, Expr::pow(base, rat_expr(&slope))]);
        }
    }
    Some(GeoParts {
        ratio: canon(&ratio).ok()?,
    })
}

/// Sign of `1 - r^2`: `Greater` means `|r| < 1`.
pub(crate) fn abs_compare_one(ratio: &Expr) -> Option<Ordering> {
    let value = rat_value(ratio)?;
    let gap = Rat::one()
        .checked_sub(&value.checked_mul(&value).ok()?)
        .ok()?;
    Some(if gap.is_zero() {
        Ordering::Equal
    } else if gap.is_positive() {
        Ordering::Greater
    } else {
        Ordering::Less
    })
}

/// Limit of a rational body at `+infinity`.
pub(crate) enum InfLimit {
    Zero,
    Finite(Rat),
    Infinite,
}

/// Exact limit at `+infinity` for rational bodies.
pub(crate) fn limit_at_inf(body: &Expr, var: &SymbolId) -> Option<InfLimit> {
    let form = extract_rational(body, var).ok()??;
    if form.numer.is_zero() {
        return Some(InfLimit::Zero);
    }
    match form.numer.degree()?.cmp(&form.denom.degree()?) {
        Ordering::Less => Some(InfLimit::Zero),
        Ordering::Greater => Some(InfLimit::Infinite),
        Ordering::Equal => Some(InfLimit::Finite(
            form.numer
                .leading_coeff()?
                .checked_div(form.denom.leading_coeff()?)
                .ok()?,
        )),
    }
}

/// Infinite-series verdict with its certificate data.
pub(crate) struct ConvResult {
    pub(crate) verdict: ConvergenceVerdict,
    pub(crate) test: SeriesTestKind,
    pub(crate) sum: Option<Expr>,
    pub(crate) comparison: Option<Expr>,
}

pub(crate) fn absolute(test: SeriesTestKind, sum: Option<Expr>) -> ConvResult {
    ConvResult {
        verdict: ConvergenceVerdict::ConvergesAbsolutely,
        test,
        sum,
        comparison: None,
    }
}

pub(crate) fn diverges(test: SeriesTestKind) -> ConvResult {
    ConvResult {
        verdict: ConvergenceVerdict::Diverges,
        test,
        sum: None,
        comparison: None,
    }
}

/// Runs the exact convergence battery on an infinite series body.
pub(crate) fn solve_term(body: &Expr, var: &SymbolId, lower: i64) -> Option<ConvResult> {
    geometric_term(body, var, lower)
        .or_else(|| nth_term(body, var))
        .or_else(|| telescoping_term(body, var, lower))
        .or_else(|| pseries_term(body, var))
        .or_else(|| comparison_term(body, var))
        .or_else(|| alternating_term(body, var, lower))
        .or_else(|| super::series::ratio_term(body, var))
}
fn geometric_term(body: &Expr, var: &SymbolId, lower: i64) -> Option<ConvResult> {
    let parts = geometric_parts(body, var)?;
    let test = match body {
        Expr::Pow(_, exponent) if matches!(exponent.as_ref(), Expr::Symbol(name) if name == var) => {
            SeriesTestKind::RootTest
        }
        _ => SeriesTestKind::Geometric,
    };
    match abs_compare_one(&parts.ratio)? {
        Ordering::Greater => {
            let first = canon(&substitute(body, var, &Expr::int(lower))).ok()?;
            let decay = inv(Expr::add(vec![Expr::int(1), neg(parts.ratio)]));
            Some(absolute(
                test,
                Some(canon(&Expr::mul(vec![first, decay])).ok()?),
            ))
        }
        _ => Some(diverges(test)),
    }
}
fn nth_term(body: &Expr, var: &SymbolId) -> Option<ConvResult> {
    match limit_at_inf(body, var)? {
        InfLimit::Zero => None,
        _ => Some(diverges(SeriesTestKind::NthTermDivergence)),
    }
}

fn is_one_power(item: &Expr) -> bool {
    matches!(item, Expr::Pow(base, _) if matches!(base.as_ref(), Expr::Int(value) if value.is_one()))
}

pub(crate) fn pseries_power(body: &Expr, var: &SymbolId) -> Option<Rat> {
    match body {
        Expr::Pow(base, exponent) if matches!(base.as_ref(), Expr::Symbol(name) if name == var) => {
            let power = rat_value(exponent)?;
            power.is_negative().then(|| power.neg_val())
        }
        Expr::Mul(items) => {
            let mut found = None;
            for item in items {
                if !item.free_symbols().contains(var) || is_one_power(item) {
                    continue;
                }
                if found.is_some() {
                    return None;
                }
                found = Some(pseries_power(item, var)?);
            }
            found
        }
        _ => None,
    }
}
fn pseries_term(body: &Expr, var: &SymbolId) -> Option<ConvResult> {
    let power = pseries_power(body, var)?;
    if power.checked_sub(&Rat::one()).ok()?.is_positive() {
        Some(absolute(SeriesTestKind::PSeries, None))
    } else {
        Some(diverges(SeriesTestKind::PSeries))
    }
}
fn alternating_term(body: &Expr, var: &SymbolId, lower: i64) -> Option<ConvResult> {
    let base = alternating_base(body, var)?;
    if !matches!(limit_at_inf(&base, var)?, InfLimit::Zero)
        || canon(&base).ok()? == Expr::int(0)
        || !decreasing(&base, var, lower)
    {
        return None;
    }
    Some(ConvResult {
        verdict: ConvergenceVerdict::ConvergesConditionally,
        test: SeriesTestKind::AlternatingLeibniz,
        sum: None,
        comparison: None,
    })
}

/// Solves an infinite series via the convergence battery.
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
    let mut extra = body.free_symbols();
    extra.remove(var);
    if !extra.is_empty() {
        return Ok(None);
    }
    let Some(lower) = int_value(lower) else {
        return Ok(None);
    };
    let Some(found) = solve_term(body, var, lower) else {
        return Ok(None);
    };
    let mut args = Vec::new();
    if let Some(reference) = &found.comparison {
        args.push(reference.clone());
    }
    let answer = SeriesConvergence {
        verdict: found.verdict,
        test: found.test,
        radius: None,
        interval: None,
        sum: found.sum,
    };
    Ok(Some(outcome(
        node.clone(),
        Obligation::SeriesCheck {
            kind: SeriesCheckKind::ConvergenceTest,
        },
        Some(Answer::Series(answer)),
        args,
    )))
}
