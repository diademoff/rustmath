//! Polar and exponential complex certificates.

#![forbid(unsafe_code)]

use crate::ast::{Answer, Confidence, Expr, FuncKind, MathConst, Step, VerifyFailure};
use crate::num::Rat;

use super::complex_verify_core::{equivalent, real_value, split, trig_value};
use super::obligations::VerificationContext;

fn flatten_factors<'a>(expr: &'a Expr, out: &mut Vec<&'a Expr>) {
    match expr {
        Expr::Mul(items) => {
            for item in items {
                flatten_factors(item, out);
            }
        }
        _ => out.push(expr),
    }
}

fn rational_value(expr: &Expr) -> Option<Rat> {
    let value = real_value(expr)?;
    value.b().is_zero().then(|| value.a().clone())
}

fn argument_coefficient(argument: &Expr) -> Option<Rat> {
    let mut factors = Vec::new();
    flatten_factors(argument, &mut factors);
    let mut coefficient = Rat::one();
    let mut seen = false;
    for factor in factors {
        if matches!(factor, Expr::Const(MathConst::Pi)) {
            if seen {
                return None;
            }
            seen = true;
        } else {
            coefficient = coefficient.checked_mul(&rational_value(factor)?).ok()?;
        }
    }
    Some(coefficient)
}

fn argument_in_range(argument: &Expr) -> bool {
    let Some(coefficient) = argument_coefficient(argument) else {
        return false;
    };
    coefficient > Rat::from_i64(-1) && coefficient <= Rat::one()
}

fn verify_polar(form: &crate::ast::ComplexForm, before: &Expr) -> Result<(), VerifyFailure> {
    let rect = split(&form.rectangular).ok_or(VerifyFailure::ComplexMismatch)?;
    if !equivalent(&form.rectangular, before) {
        return Err(VerifyFailure::ComplexMismatch);
    }
    let modulus = real_value(&form.modulus).ok_or(VerifyFailure::ComplexMismatch)?;
    match modulus.sign_real() {
        Ok(core::cmp::Ordering::Less) | Err(_) => return Err(VerifyFailure::ComplexMismatch),
        Ok(_) => {}
    }
    let re_square = rect.re.checked_mul(&rect.re).ok();
    let im_square = rect.im.checked_mul(&rect.im).ok();
    let expected = re_square
        .and_then(|value| value.checked_add(&im_square?).ok())
        .ok_or(VerifyFailure::ComplexMismatch)?;
    let modulus_square = modulus
        .checked_mul(&modulus)
        .map_err(|_| VerifyFailure::ComplexMismatch)?;
    if modulus_square != expected {
        return Err(VerifyFailure::ComplexMismatch);
    }
    if !argument_in_range(&form.argument) {
        return Err(VerifyFailure::ComplexMismatch);
    }
    let cos = trig_value(FuncKind::Cos, &form.argument).ok_or(VerifyFailure::ComplexMismatch)?;
    let sin = trig_value(FuncKind::Sin, &form.argument).ok_or(VerifyFailure::ComplexMismatch)?;
    let re = modulus
        .checked_mul(&cos)
        .map_err(|_| VerifyFailure::ComplexMismatch)?;
    let im = modulus
        .checked_mul(&sin)
        .map_err(|_| VerifyFailure::ComplexMismatch)?;
    if re != rect.re || im != rect.im {
        return Err(VerifyFailure::ComplexMismatch);
    }
    if !equivalent(&form.polar, &form.rectangular)
        || !equivalent(&form.exponential, &form.rectangular)
    {
        return Err(VerifyFailure::ComplexMismatch);
    }
    Ok(())
}

/// Verifies one complex obligation.
pub(super) fn check_complex(
    ctx: &VerificationContext<'_>,
    step: &Step,
    check_polar: bool,
) -> Result<Confidence, VerifyFailure> {
    if check_polar && let Some(Answer::Complex(form)) = ctx.answer {
        if !equivalent(&step.before, &step.after) {
            return Err(VerifyFailure::ComplexMismatch);
        }
        verify_polar(form, &step.before)?;
        return Ok(Confidence::Proved);
    }
    if equivalent(&step.before, &step.after) {
        Ok(Confidence::Proved)
    } else {
        Err(VerifyFailure::ComplexMismatch)
    }
}
