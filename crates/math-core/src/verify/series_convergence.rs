//! Independent M4 convergence-test and power-radius certificates.

use core::cmp::Ordering;

use crate::ast::{
    Confidence, ConvergenceVerdict, Expr, SeriesConvergence, SeriesTestKind, Step, VerifyFailure,
};

use super::m4_support::{is_zero, rational_limit, sign_of};
use super::series_conv_tests::{
    VerdictResult, comparison_verdict, degree_class, leibniz_verdict, pseries_power,
};
use super::series_sums::verify_sum;
use super::series_verify::{SumParts, constant_ratio, one_minus_square, ratio, sum_parts};

pub(super) use super::series_conv_tests::radius_and_interval;

pub(super) type Check = Result<Confidence, VerifyFailure>;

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
    if is_zero(&parts.body) {
        if series.verdict != ConvergenceVerdict::ConvergesAbsolutely {
            return Err(VerifyFailure::SeriesMismatch);
        }
        verify_sum(&parts, series.sum.as_ref())?;
        return Ok(Confidence::Proved);
    }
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
    if verdict_for(converges, absolute) != series.verdict {
        return Err(VerifyFailure::SeriesMismatch);
    }
    verify_sum(&parts, series.sum.as_ref())?;
    Ok(confidence)
}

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

fn nth_term_verdict(parts: &SumParts) -> VerdictResult {
    if let Some(ratio) = constant_ratio(&parts.body, &parts.var, &Expr::int(0)) {
        match sign_of(&one_minus_square(&ratio)) {
            Some(Ordering::Greater) => return Err(VerifyFailure::SeriesMismatch),
            Some(_) => return Ok((false, true, Confidence::Proved)),
            None => {}
        }
    }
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
    let quotient =
        simplified_ratio(&parts.body, &parts.var).unwrap_or_else(|| ratio(&parts.body, &parts.var));
    if let Some(limit) = rational_limit(&quotient, &parts.var) {
        return compare_to_one(&limit);
    }
    match degree_class(&quotient, &parts.var) {
        Some(Ordering::Greater) => Ok((false, true, Confidence::Proved)),
        Some(Ordering::Less) => Ok((true, true, Confidence::Proved)),
        _ => Err(VerifyFailure::SeriesMismatch),
    }
}

fn simplified_ratio(body: &Expr, var: &crate::ast::SymbolId) -> Option<Expr> {
    let mut factors = Vec::new();
    flatten_mul(body, &mut factors);
    let mut parts = Vec::new();
    let mut saw_special = false;
    for factor in factors {
        if !factor.free_symbols().contains(var) {
            continue;
        }
        if let Some(piece) = special_factor_ratio(factor, var) {
            saw_special = true;
            parts.push(piece);
            continue;
        }
        let shifted = super::domain_check::substitute_expr(
            factor,
            var,
            &Expr::add(vec![Expr::Symbol(var.clone()), Expr::int(1)]),
        );
        parts.push(shifted);
        parts.push(Expr::pow(factor.clone(), Expr::int(-1)));
    }
    (saw_special && !parts.is_empty()).then(|| Expr::mul(parts))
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

fn special_factor_ratio(factor: &Expr, var: &crate::ast::SymbolId) -> Option<Expr> {
    match factor {
        Expr::Func(crate::ast::FuncKind::Factorial, args) if args.len() == 1 => {
            let shift = unit_linear_shift(&args[0], var)?;
            Some(Expr::add(vec![
                Expr::Symbol(var.clone()),
                Expr::int(shift.checked_add(1)?),
            ]))
        }
        Expr::Pow(base, exponent) => {
            if let Some(power) = super::m4_support::int_value(exponent) {
                if let Expr::Func(crate::ast::FuncKind::Factorial, args) = base.as_ref()
                    && args.len() == 1
                    && power.abs() <= 4
                {
                    let shift = unit_linear_shift(&args[0], var)?;
                    let step = Expr::add(vec![
                        Expr::Symbol(var.clone()),
                        Expr::int(shift.checked_add(1)?),
                    ]);
                    return Some(Expr::pow(step, Expr::int(power)));
                }
                if let Expr::Pow(inner_base, inner_exp) = base.as_ref()
                    && !inner_base.free_symbols().contains(var)
                    && let Some(slope) = linear_int_slope(inner_exp, var)
                {
                    return Some(Expr::pow(
                        inner_base.as_ref().clone(),
                        Expr::int(slope.checked_mul(power)?),
                    ));
                }
                return None;
            }
            if !base.free_symbols().contains(var)
                && let Some(slope) = linear_int_slope(exponent, var)
            {
                return Some(Expr::pow(base.as_ref().clone(), Expr::int(slope)));
            }
            None
        }
        _ => None,
    }
}

fn unit_linear_shift(expr: &Expr, var: &crate::ast::SymbolId) -> Option<i64> {
    let poly = crate::poly::unipoly::UniPoly::from_expr(expr, var).ok()??;
    if poly.degree() != Some(1) || !poly.coeff(1).is_one() || !poly.coeff(0).is_integer() {
        return None;
    }
    poly.coeff(0).numer().to_i64()
}

fn linear_int_slope(expr: &Expr, var: &crate::ast::SymbolId) -> Option<i64> {
    let poly = crate::poly::unipoly::UniPoly::from_expr(expr, var).ok()??;
    if poly.degree() != Some(1) || !poly.coeff(1).is_integer() {
        return None;
    }
    poly.coeff(1).numer().to_i64()
}

fn root_verdict(parts: &SumParts) -> VerdictResult {
    let base = root_base(&parts.body, &parts.var).ok_or(VerifyFailure::SeriesMismatch)?;
    if !base.free_symbols().contains(&parts.var) {
        return compare_to_one(&base);
    }
    if let Some(limit) = rational_limit(&base, &parts.var) {
        return compare_to_one(&limit);
    }
    match degree_class(&base, &parts.var) {
        Some(Ordering::Less) => Ok((true, true, Confidence::Proved)),
        Some(Ordering::Greater) => Ok((false, true, Confidence::Proved)),
        _ => Err(VerifyFailure::SeriesMismatch),
    }
}

fn root_base(body: &Expr, var: &crate::ast::SymbolId) -> Option<Expr> {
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
            if is_zero(item) {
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

fn pure_var_multiple(exponent: &Expr, var: &crate::ast::SymbolId) -> Option<i64> {
    let poly = crate::poly::unipoly::UniPoly::from_expr(exponent, var).ok()??;
    if poly.degree() != Some(1) || !poly.coeff(0).is_zero() || !poly.coeff(1).is_integer() {
        return None;
    }
    let mult = poly.coeff(1).numer().to_i64()?;
    (1..=4).contains(&mult.unsigned_abs()).then_some(mult)
}

fn compare_to_one(value: &Expr) -> VerdictResult {
    match sign_of(&one_minus_square(value)) {
        Some(Ordering::Greater) => Ok((true, true, Confidence::Proved)),
        Some(Ordering::Less) => Ok((false, true, Confidence::Proved)),
        _ => Err(VerifyFailure::SeriesMismatch),
    }
}
