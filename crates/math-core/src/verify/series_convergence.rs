//! Independent M4 convergence-test and power-radius certificates.

use core::cmp::Ordering;
use std::collections::BTreeMap;

type Check = Result<Confidence, VerifyFailure>;

use crate::ast::{
    Confidence, Endpoint, Expr, SeriesConvergence, SeriesTestKind, Step, SymbolId, VerifyFailure,
};
use crate::canon::surd::QuadSurd;

use super::diff;
use super::domain_check::substitute_expr;
use super::m4_support::{self, int_value, is_zero, rational_limit, same, sign_of};
use super::numeric_eval;
use super::rational_eval;
use super::series_verify::{SumParts, constant_ratio, one_minus_square, ratio, sum_parts};

fn verdict_for(converges: bool, absolute: bool) -> crate::ast::ConvergenceVerdict {
    use crate::ast::ConvergenceVerdict as V;
    if converges && absolute {
        V::ConvergesAbsolutely
    } else if converges {
        V::ConvergesConditionally
    } else {
        V::Diverges
    }
}

pub(super) fn convergence_test(
    ctx: &super::obligations::VerificationContext<'_>,
    step: &Step,
    series: Option<&SeriesConvergence>,
) -> Check {
    let parts = sum_parts(ctx, step).ok_or(VerifyFailure::SeriesMismatch)?;
    let Some(series) = series else {
        return Err(VerifyFailure::SeriesMismatch);
    };
    let (converges, absolute, confidence) = match series.test {
        SeriesTestKind::Geometric => geometric_verdict(&parts)?,
        SeriesTestKind::PSeries => pseries_verdict(&parts)?,
        SeriesTestKind::NthTermDivergence => nth_term_verdict(&parts)?,
        SeriesTestKind::RatioTest => ratio_verdict(&parts)?,
        SeriesTestKind::RootTest => root_verdict(&parts)?,
        SeriesTestKind::AlternatingLeibniz => leibniz_verdict(ctx, &parts)?,
        SeriesTestKind::LimitComparison => comparison_verdict(&parts, step)?,
        SeriesTestKind::DirectFinite | SeriesTestKind::Telescoping => {
            return Err(VerifyFailure::SeriesMismatch);
        }
    };
    if verdict_for(converges, absolute) == series.verdict {
        Ok(confidence)
    } else {
        Err(VerifyFailure::SeriesMismatch)
    }
}

type VerdictResult = Result<(bool, bool, Confidence), VerifyFailure>;

fn geometric_verdict(parts: &SumParts) -> VerdictResult {
    let r = constant_ratio(&parts.body, &parts.var, &Expr::int(0))
        .ok_or(VerifyFailure::SeriesMismatch)?;
    match sign_of(&one_minus_square(&r)) {
        Some(Ordering::Greater) => Ok((true, true, Confidence::Proved)),
        Some(_) => Ok((false, true, Confidence::Proved)),
        None => Err(VerifyFailure::SeriesMismatch),
    }
}

fn pseries_verdict(parts: &SumParts) -> VerdictResult {
    let p = pseries_power(&parts.body, &parts.var).ok_or(VerifyFailure::SeriesMismatch)?;
    let threshold = Expr::add(vec![p, Expr::mul(vec![Expr::int(-1), Expr::int(1)])]);
    match sign_of(&threshold) {
        Some(Ordering::Greater) => Ok((true, true, Confidence::Proved)),
        Some(_) => Ok((false, true, Confidence::Proved)),
        None => Err(VerifyFailure::SeriesMismatch),
    }
}

fn pseries_power(body: &Expr, var: &SymbolId) -> Option<Expr> {
    if let Expr::Pow(base, exponent) = body
        && matches!(base.as_ref(), Expr::Symbol(name) if name == var)
        && let Some(power) = m4_support::rat_value(exponent)
        && power.is_negative()
    {
        return Some(numeric_eval::rat_expr(&power.abs()));
    }
    if let Expr::Mul(items) = body {
        let mut power = None;
        for item in items {
            if !item.free_symbols().contains(var) || is_one_power(item) {
                continue;
            }
            let candidate = pseries_power(item, var)?;
            if power.is_some() {
                return None;
            }
            power = Some(candidate);
        }
        if power.is_some() {
            return power;
        }
        if !body.free_symbols().contains(var) {
            return Some(Expr::int(0));
        }
    }
    None
}

fn is_one_power(item: &Expr) -> bool {
    matches!(item, Expr::Pow(base, _) if matches!(base.as_ref(), Expr::Int(value) if value.is_one()))
}

fn nth_term_verdict(parts: &SumParts) -> VerdictResult {
    match rational_limit(&parts.body, &parts.var) {
        Some(value) if !is_zero(&value) => Ok((false, true, Confidence::Proved)),
        Some(_) => Err(VerifyFailure::SeriesMismatch),
        None => match degree_class(&parts.body, &parts.var) {
            Some(Ordering::Greater) => Ok((false, true, Confidence::Proved)),
            _ => Err(VerifyFailure::SeriesMismatch),
        },
    }
}

fn ratio_verdict(parts: &SumParts) -> VerdictResult {
    if let Some(r) = constant_ratio(&parts.body, &parts.var, &Expr::int(0)) {
        return compare_to_one(&r);
    }
    let quotient = ratio(&parts.body, &parts.var);
    let limit = rational_limit(&quotient, &parts.var).ok_or(VerifyFailure::SeriesMismatch)?;
    compare_to_one(&limit)
}

fn root_verdict(parts: &SumParts) -> VerdictResult {
    let Expr::Pow(base, exponent) = &parts.body else {
        return Err(VerifyFailure::SeriesMismatch);
    };
    if !matches!(exponent.as_ref(), Expr::Symbol(name) if *name == parts.var)
        || base.free_symbols().contains(&parts.var)
    {
        return Err(VerifyFailure::SeriesMismatch);
    }
    compare_to_one(base)
}

fn compare_to_one(value: &Expr) -> VerdictResult {
    match sign_of(&one_minus_square(value)) {
        Some(Ordering::Greater) => Ok((true, true, Confidence::Proved)),
        Some(Ordering::Less) => Ok((false, true, Confidence::Proved)),
        _ => Err(VerifyFailure::SeriesMismatch),
    }
}

fn leibniz_verdict(
    ctx: &super::obligations::VerificationContext<'_>,
    parts: &SumParts,
) -> VerdictResult {
    let base = alternating_base(&parts.body, &parts.var).ok_or(VerifyFailure::SeriesMismatch)?;
    let confidence = match rational_limit(&base, &parts.var) {
        Some(value) if is_zero(&value) => Confidence::Proved,
        _ => match m4_support::limit_confidence(
            ctx.original_problem,
            base.clone(),
            &parts.var,
            Expr::infinity(),
            crate::ast::LimitDir::Both,
            &Expr::int(0),
        ) {
            Some(value) => value,
            None => return Err(VerifyFailure::SeriesMismatch),
        },
    };
    if confidence == Confidence::Numeric {
        return Ok((true, false, Confidence::Numeric));
    }
    let start = int_value(&parts.lower).unwrap_or(1);
    if !leibniz_monotone(&base, &parts.var, start) {
        return Err(VerifyFailure::SeriesMismatch);
    }
    Ok((true, false, confidence))
}

fn leibniz_monotone(base: &Expr, var: &SymbolId, start: i64) -> bool {
    monotone_difference(base, var, start) || monotone_derivative(base, var, start)
}

fn monotone_difference(base: &Expr, var: &SymbolId, start: i64) -> bool {
    let next = substitute_expr(
        base,
        var,
        &Expr::add(vec![Expr::Symbol(var.clone()), Expr::int(1)]),
    );
    let change = Expr::add(vec![next, Expr::mul(vec![Expr::int(-1), base.clone()])]);
    nonpositive_tail(&change, var, start)
}

fn monotone_derivative(base: &Expr, var: &SymbolId, start: i64) -> bool {
    let Ok(slope) = diff::differentiate(base, var) else {
        return false;
    };
    nonpositive_tail(&slope, var, start)
}

fn nonpositive_tail(expr: &Expr, var: &SymbolId, start: i64) -> bool {
    let tail = SymbolId::new("leibniz_tail");
    if expr.free_symbols().contains(&tail) {
        return false;
    }
    let shifted = substitute_expr(
        expr,
        var,
        &Expr::add(vec![Expr::Symbol(tail.clone()), Expr::int(start)]),
    );
    let Some((numer, denom)) = rational_eval::fraction(&shifted) else {
        return false;
    };
    let (Some(top), Some(bottom)) = (
        rational_eval::univariate(&numer, &tail),
        rational_eval::univariate(&denom, &tail),
    ) else {
        return false;
    };
    if !denominator_nonzero(&bottom) {
        return false;
    }
    matches!(
        (tail_sign(&top), tail_sign(&bottom)),
        (Some(Ordering::Less), Some(Ordering::Greater))
            | (Some(Ordering::Greater), Some(Ordering::Less))
            | (Some(Ordering::Equal), _)
    )
}

fn denominator_nonzero(denom: &BTreeMap<u32, QuadSurd>) -> bool {
    matches!(denom.get(&0), Some(constant) if !constant.is_zero())
        && tail_sign(denom).is_some_and(|sign| sign != Ordering::Equal)
}

fn tail_sign(poly: &BTreeMap<u32, QuadSurd>) -> Option<Ordering> {
    let mut positive = false;
    let mut negative = false;
    for coeff in poly.values() {
        match coeff.sign_real().ok()? {
            Ordering::Greater => positive = true,
            Ordering::Less => negative = true,
            Ordering::Equal => {}
        }
    }
    match (positive, negative) {
        (true, true) => None,
        (true, false) => Some(Ordering::Greater),
        (false, true) => Some(Ordering::Less),
        (false, false) => Some(Ordering::Equal),
    }
}

fn alternating_base(body: &Expr, var: &SymbolId) -> Option<Expr> {
    let Expr::Mul(items) = body else {
        return None;
    };
    let mut kept = Vec::new();
    let mut alternating = false;
    for item in items {
        if is_alternating(item, var) {
            alternating = true;
        } else {
            kept.push(item.clone());
        }
    }
    if !alternating {
        return None;
    }
    Some(match kept.len() {
        0 => Expr::int(1),
        1 => kept.remove(0),
        _ => Expr::mul(kept),
    })
}

fn is_alternating(item: &Expr, var: &SymbolId) -> bool {
    match item {
        Expr::Pow(base, exponent) => {
            matches!(base.as_ref(), Expr::Int(value) if *value == crate::num::Int::from_i64(-1))
                && matches!(
                    exponent.as_ref(),
                    Expr::Symbol(name) if name == var
                )
        }
        _ => false,
    }
}

fn comparison_verdict(parts: &SumParts, step: &Step) -> VerdictResult {
    let comparison = step.args.first().ok_or(VerifyFailure::SeriesMismatch)?;
    let quotient = Expr::mul(vec![
        parts.body.clone(),
        Expr::pow(comparison.clone(), Expr::int(-1)),
    ]);
    let limit = rational_limit(&quotient, &parts.var).ok_or(VerifyFailure::SeriesMismatch)?;
    if !matches!(sign_of(&limit), Some(Ordering::Greater)) {
        return Err(VerifyFailure::SeriesMismatch);
    }
    let p = pseries_power(comparison, &parts.var).ok_or(VerifyFailure::SeriesMismatch)?;
    let threshold = Expr::add(vec![p, Expr::mul(vec![Expr::int(-1), Expr::int(1)])]);
    match sign_of(&threshold) {
        Some(Ordering::Greater) => Ok((true, true, Confidence::Proved)),
        Some(_) => Ok((false, true, Confidence::Proved)),
        None => Err(VerifyFailure::SeriesMismatch),
    }
}

pub(super) fn radius_and_interval(
    ctx: &super::obligations::VerificationContext<'_>,
    step: &Step,
    series: Option<&SeriesConvergence>,
) -> Check {
    let parts = sum_parts(ctx, step).ok_or(VerifyFailure::SeriesMismatch)?;
    let series = series.ok_or(VerifyFailure::SeriesMismatch)?;
    let radius = series.radius.clone().ok_or(VerifyFailure::SeriesMismatch)?;
    let coefficient = coefficient_of(&parts.body, &parts.var);
    let quotient = ratio(&coefficient, &parts.var);
    let expected = match rational_limit(&quotient, &parts.var) {
        Some(limit) if is_zero(&limit) => Expr::infinity(),
        Some(limit) => Expr::pow(limit, Expr::int(-1)),
        None => match degree_class(&quotient, &parts.var) {
            Some(Ordering::Greater) => Expr::int(0),
            Some(Ordering::Less) => Expr::infinity(),
            _ => return Err(VerifyFailure::SeriesMismatch),
        },
    };
    if !same(&expected, &radius) {
        return Err(VerifyFailure::SeriesMismatch);
    }
    let Some(interval) = series.interval.as_ref() else {
        return Ok(Confidence::Proved);
    };
    let Some(x_var) = series_variable(&parts.body, &parts.var) else {
        return Err(VerifyFailure::SeriesMismatch);
    };
    for bound in [interval.lower(), interval.upper()] {
        let Endpoint::Finite(point) = bound.endpoint() else {
            continue;
        };
        let term = substitute_expr(&parts.body, &x_var, point);
        let converges = endpoint_convergence(&term, &parts).ok_or(VerifyFailure::SeriesMismatch)?;
        if converges != bound.is_inclusive() {
            return Err(VerifyFailure::SeriesMismatch);
        }
    }
    Ok(Confidence::Proved)
}

fn degree_class(expr: &Expr, var: &SymbolId) -> Option<Ordering> {
    let (num, den) = rational_eval::fraction(expr)?;
    let top = rational_eval::univariate(&num, var)?;
    let bottom = rational_eval::univariate(&den, var)?;
    Some(top.keys().next_back()?.cmp(bottom.keys().next_back()?))
}

fn coefficient_of(body: &Expr, var: &SymbolId) -> Expr {
    let series_var = series_variable(body, var);
    let Some(series_var) = series_var else {
        return body.clone();
    };
    if let Expr::Pow(base, _) = body
        && base.free_symbols().contains(&series_var)
    {
        return Expr::int(1);
    }
    let Expr::Mul(items) = body else {
        return body.clone();
    };
    let kept: Vec<Expr> = items
        .iter()
        .filter(|item| !item.free_symbols().contains(&series_var))
        .cloned()
        .collect();
    match kept.len() {
        0 => Expr::int(1),
        1 => kept.into_iter().next().unwrap_or_else(|| Expr::int(1)),
        _ => Expr::mul(kept),
    }
}

fn series_variable(body: &Expr, index: &SymbolId) -> Option<SymbolId> {
    let symbols = body.free_symbols();
    let mut candidates = symbols.into_iter().filter(|name| name != index);
    let first = candidates.next()?;
    if candidates.next().is_some() {
        None
    } else {
        Some(first)
    }
}

fn endpoint_convergence(term: &Expr, parts: &SumParts) -> Option<bool> {
    if let Some(r) = constant_ratio(term, &parts.var, &Expr::int(0)) {
        return sign_of(&one_minus_square(&r)).map(|sign| sign == Ordering::Greater);
    }
    if let Some(p) = pseries_power(term, &parts.var) {
        return sign_of(&Expr::add(vec![
            p,
            Expr::mul(vec![Expr::int(-1), Expr::int(1)]),
        ]))
        .map(|sign| sign == Ordering::Greater);
    }
    if let Some(base) = alternating_base(term, &parts.var) {
        let limit = rational_limit(&base, &parts.var)?;
        if !is_zero(&limit) {
            return Some(false);
        }
        let start = int_value(&parts.lower).unwrap_or(1);
        return Some(leibniz_monotone(&base, &parts.var, start));
    }
    None
}
