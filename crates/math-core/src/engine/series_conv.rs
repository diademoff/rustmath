//! M4-08 infinite-series convergence battery and shared sum detectors.
//!
//! Exact structural tests (geometric, nth-term, p-series, telescoping,
//! comparison, Leibniz, ratio, root). Every verdict mirrors an independent
//! certificate, so only provable claims are emitted.

#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{
    ConvergenceVerdict, Expr, SeriesCheckKind, SeriesConvergence, SeriesTestKind, SymbolId,
    Unsupported,
};
use crate::canon::canon;
use crate::num::Rat;
use crate::poly::rational::extract_rational;

use super::kernels::KernelOutcome;
use super::limits_helpers::{rat_expr, substitute};
use super::m4_complex_steps::calculations;
use super::m4_series_conic_steps::{
    alternating_base, limit_proof, shifted_ratio, test_quotient, two_step_series,
};
use super::series_power::{comparison_term, decreasing};

pub(crate) use super::series_geo::{GeoParts, geometric_parts};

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
    if is_zero_series(body) {
        return Some(ConvResult {
            verdict: ConvergenceVerdict::ConvergesAbsolutely,
            test: SeriesTestKind::Geometric,
            sum: Some(Expr::int(0)),
            comparison: None,
        });
    }
    geometric_term(body, var, lower)
        .or_else(|| nth_term(body, var))
        .or_else(|| telescoping_term(body, var, lower))
        .or_else(|| pseries_term(body, var))
        .or_else(|| comparison_term(body, var))
        .or_else(|| alternating_term(body, var, lower))
        .or_else(|| root_term(body, var))
        .or_else(|| super::series::ratio_term(body, var))
}

fn is_zero_series(body: &Expr) -> bool {
    canon(body).is_ok_and(|value| value == Expr::int(0))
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
        Ordering::Equal => Some(diverges(SeriesTestKind::NthTermDivergence)),
        Ordering::Less => Some(diverges(test)),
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
        Expr::Pow(base, exponent) => {
            let outer = rat_value(exponent)?;
            if matches!(base.as_ref(), Expr::Symbol(name) if name == var) {
                return outer.is_negative().then(|| outer.neg_val());
            }
            if let Expr::Pow(inner_base, inner_exp) = base.as_ref()
                && matches!(inner_base.as_ref(), Expr::Symbol(name) if name == var)
                && let Some(inner) = rat_value(inner_exp)
                && let Ok(prod) = inner.checked_mul(&outer)
            {
                return prod.is_negative().then(|| prod.neg_val());
            }
            None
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
    let verdict = if base_converges_absolutely(&base, var, lower) {
        ConvergenceVerdict::ConvergesAbsolutely
    } else {
        ConvergenceVerdict::ConvergesConditionally
    };
    Some(ConvResult {
        verdict,
        test: SeriesTestKind::AlternatingLeibniz,
        sum: None,
        comparison: None,
    })
}

/// True when the absolute body `base` is provably convergent.
fn base_converges_absolutely(base: &Expr, var: &SymbolId, lower: i64) -> bool {
    if let Some(parts) = geometric_parts(base, var) {
        return abs_compare_one(&parts.ratio) == Some(Ordering::Greater);
    }
    if let Some(power) = pseries_power(base, var) {
        return power
            .checked_sub(&Rat::one())
            .is_ok_and(|gap| gap.is_positive());
    }
    super::series_power::telescope_parts(base, var).is_some() && lower >= 1
}

/// Extracts `f(k)` from `f(k)^k` or split products `∏ g_i(k)^(m_i * k)`.
pub(crate) fn root_base(body: &Expr, var: &SymbolId) -> Option<Expr> {
    if let Expr::Pow(base, exponent) = body
        && let Some(mult) = pure_var_multiple(exponent, var)
    {
        return Some(if mult == 1 {
            base.as_ref().clone()
        } else {
            Expr::pow(base.as_ref().clone(), Expr::int(mult))
        });
    }
    let Expr::Mul(items) = body else {
        return None;
    };
    let mut factors = Vec::new();
    let mut saw_var_power = false;
    for item in items {
        if !item.free_symbols().contains(var) {
            if canon(item).ok().is_some_and(|v| v == Expr::int(0)) {
                return None;
            }
            continue;
        }
        let Expr::Pow(base, exponent) = item else {
            return None;
        };
        let mult = pure_var_multiple(exponent, var)?;
        saw_var_power = true;
        factors.push(if mult == 1 {
            base.as_ref().clone()
        } else {
            Expr::pow(base.as_ref().clone(), Expr::int(mult))
        });
    }
    if !saw_var_power || factors.is_empty() {
        return None;
    }
    Some(if factors.len() == 1 {
        factors.remove(0)
    } else {
        Expr::mul(factors)
    })
}

fn pure_var_multiple(exponent: &Expr, var: &SymbolId) -> Option<i64> {
    let poly = crate::poly::UniPoly::from_expr(exponent, var).ok()??;
    if poly.degree() != Some(1) || !poly.coeff(0).is_zero() || !poly.coeff(1).is_integer() {
        return None;
    }
    let mult = poly.coeff(1).numer().to_i64()?;
    (1..=4).contains(&mult.unsigned_abs()).then_some(mult)
}

fn root_term(body: &Expr, var: &SymbolId) -> Option<ConvResult> {
    let base = root_base(body, var)?;
    if !base.free_symbols().contains(var) {
        return None;
    }
    match limit_at_inf(&base, var)? {
        InfLimit::Zero => Some(absolute(SeriesTestKind::RootTest, None)),
        InfLimit::Infinite => Some(diverges(SeriesTestKind::RootTest)),
        InfLimit::Finite(value) => match abs_compare_one(&rat_expr(&value))? {
            Ordering::Greater => Some(absolute(SeriesTestKind::RootTest, None)),
            Ordering::Less => Some(diverges(SeriesTestKind::RootTest)),
            Ordering::Equal => None,
        },
    }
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
    for shape in super::steps_m4_series::series_shapes(body, var, found.comparison.as_ref()) {
        super::steps_m4::push_unique(&mut args, shape, node);
    }
    let answer = SeriesConvergence {
        verdict: found.verdict,
        test: found.test,
        radius: None,
        interval: None,
        sum: found.sum,
    };
    let quotient = test_quotient(body, var, &answer, found.comparison.as_ref())
        .unwrap_or_else(|| shifted_ratio(body, var));
    let detail = limit_proof(quotient.clone(), var).or_else(|| Some(calculations(vec![quotient])));
    Ok(two_step_series(
        node,
        SeriesCheckKind::ConvergenceTest,
        detail,
        args,
        "series_convergence_test",
        answer,
    ))
}
