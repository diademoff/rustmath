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
