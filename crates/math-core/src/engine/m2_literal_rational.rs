//! Multivariate rational extraction for literal formulas.

use crate::ast::{Constraint, Expr, Unsupported};
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;

type RationalParts = (MultiPoly, MultiPoly, Vec<Constraint>);

/// Splits an expression into numerator, denominator and non-vanishing guards.
pub(super) fn rational_parts(expr: &Expr) -> Result<Option<RationalParts>, Unsupported> {
    match expr {
        Expr::Int(value) => Ok(Some((
            MultiPoly::constant(Rat::from_int(value.clone())),
            MultiPoly::one(),
            Vec::new(),
        ))),
        Expr::Rat(value) => Ok(Some((
            MultiPoly::constant(value.clone()),
            MultiPoly::one(),
            Vec::new(),
        ))),
        Expr::Symbol(name) => Ok(Some((
            MultiPoly::var(name.clone()),
            MultiPoly::one(),
            Vec::new(),
        ))),
        Expr::Add(items) => add_parts(items),
        Expr::Mul(items) => mul_parts(items),
        Expr::Pow(base, exponent) => power_parts(base, exponent),
        _ => Ok(None),
    }
}

fn add_parts(items: &[Expr]) -> Result<Option<RationalParts>, Unsupported> {
    let mut total = (
        MultiPoly::zero(),
        MultiPoly::one(),
        Vec::<Constraint>::new(),
    );
    for item in items {
        let Some((numer, denom, guards)) = rational_parts(item)? else {
            return Ok(None);
        };
        let left = total.0.checked_mul(&denom)?;
        let right = numer.checked_mul(&total.1)?;
        total.0 = left.checked_add(&right)?;
        total.1 = total.1.checked_mul(&denom)?;
        total.2.extend(guards);
    }
    Ok(Some(total))
}

fn mul_parts(items: &[Expr]) -> Result<Option<RationalParts>, Unsupported> {
    let mut total = (MultiPoly::one(), MultiPoly::one(), Vec::<Constraint>::new());
    for item in items {
        let Some((numer, denom, guards)) = rational_parts(item)? else {
            return Ok(None);
        };
        total.0 = total.0.checked_mul(&numer)?;
        total.1 = total.1.checked_mul(&denom)?;
        total.2.extend(guards);
    }
    Ok(Some(total))
}

fn power_parts(base: &Expr, exponent: &Expr) -> Result<Option<RationalParts>, Unsupported> {
    let Expr::Int(value) = exponent else {
        return Ok(None);
    };
    let Some(power) = value
        .to_i64()
        .and_then(|n| u32::try_from(n.unsigned_abs()).ok())
    else {
        return Ok(None);
    };
    let Some((numer, denom, guards)) = rational_parts(base)? else {
        return Ok(None);
    };
    if value.is_negative() {
        if numer.is_zero() {
            return Err(Unsupported::OutOfScope("division_by_zero"));
        }
        let guard = Constraint::non_zero(numer.to_expr());
        Ok(Some((
            denom.checked_pow(power)?,
            numer.checked_pow(power)?,
            guards.into_iter().chain([guard]).collect(),
        )))
    } else {
        Ok(Some((
            numer.checked_pow(power)?,
            denom.checked_pow(power)?,
            guards,
        )))
    }
}
