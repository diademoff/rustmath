//! Exact candidate filtering for radical equations.

use core::cmp::Ordering;

use crate::ast::{Expr, SymbolId, Unsupported};
use crate::canon::surd::QuadSurd;

use super::alg_eq;
use super::radical_eq::Form;

/// True when the candidate satisfies the original radical equation.
pub(super) fn satisfies_form(
    form: &Form,
    problem: &Expr,
    var: &SymbolId,
    root: &Expr,
) -> Result<bool, Unsupported> {
    if let Some(point) = QuadSurd::try_from_expr(root)? {
        return satisfies_surd(form, var, &point);
    }
    let Some((left, right)) = alg_eq::equation_parts(problem) else {
        return Err(Unsupported::OutOfScope("nested_radicals"));
    };
    let Some(val) = alg_eq::value_at(&alg_eq::difference(left, right), var, root)? else {
        return Err(Unsupported::OutOfScope("nested_radicals"));
    };
    if alg_eq::is_zero_value(&val) {
        return Ok(true);
    }
    if matches!(val, Expr::Int(_) | Expr::Rat(_)) {
        return Ok(false);
    }
    Err(Unsupported::OutOfScope("nested_radicals"))
}

fn eval_poly_surd(expr: &Expr, var: &SymbolId, point: &QuadSurd) -> Result<QuadSurd, Unsupported> {
    let Some(poly) = alg_eq::expression_unipoly(expr, var)? else {
        return Err(Unsupported::OutOfScope("nested_radicals"));
    };
    poly.eval_surd(point)
}

fn is_non_negative(value: &QuadSurd) -> Result<bool, Unsupported> {
    Ok(value.sign_real()? != Ordering::Less)
}

fn satisfies_single_sqrt(
    radicand: &Expr,
    other: &Expr,
    var: &SymbolId,
    point: &QuadSurd,
) -> Result<bool, Unsupported> {
    let rad = eval_poly_surd(radicand, var, point)?;
    if let Some((coeff, rhs_rad)) = super::radical_eq::scaled_sqrt(other) {
        let rhs = eval_poly_surd(&rhs_rad, var, point)?;
        if !is_non_negative(&rad)? || !is_non_negative(&rhs)? {
            return Ok(false);
        }
        if coeff.is_negative() {
            return Ok(rad.is_zero() && rhs.is_zero());
        }
        let sq = QuadSurd::from_rat(
            &coeff
                .checked_mul(&coeff)
                .map_err(super::poly_extract::num_error)?,
        );
        return Ok(rad == sq.checked_mul(&rhs)?);
    }
    let rhs = eval_poly_surd(other, var, point)?;
    if !is_non_negative(&rad)? || !is_non_negative(&rhs)? {
        return Ok(false);
    }
    Ok(rad == rhs.checked_pow(2)?)
}

fn satisfies_surd(form: &Form, var: &SymbolId, point: &QuadSurd) -> Result<bool, Unsupported> {
    match form {
        Form::SingleSqrt { radicand, other } => satisfies_single_sqrt(radicand, other, var, point),
        Form::TwoSqrt {
            first,
            second,
            other,
            minus,
        } => {
            let a = eval_poly_surd(first, var, point)?;
            let b = eval_poly_surd(second, var, point)?;
            let c = eval_poly_surd(other, var, point)?;
            if !is_non_negative(&a)? || !is_non_negative(&b)? {
                return Ok(false);
            }
            let c2 = c.checked_pow(2)?;
            let four = QuadSurd::from_rat(&crate::num::Rat::from_i64(4));
            if !*minus {
                if !is_non_negative(&c)? {
                    return Ok(false);
                }
                let sum = c2.checked_sub(&a)?.checked_sub(&b)?;
                return Ok(is_non_negative(&sum)?
                    && sum.checked_pow(2)? == four.checked_mul(&a)?.checked_mul(&b)?);
            }
            let (lhs, rhs) = if is_non_negative(&c)? { (a, b) } else { (b, a) };
            let diff = lhs.checked_sub(&rhs)?.checked_sub(&c2)?;
            Ok(is_non_negative(&diff)?
                && diff.checked_pow(2)? == four.checked_mul(&rhs)?.checked_mul(&c2)?)
        }
        Form::Root {
            degree,
            radicand,
            other,
        } => {
            let deg =
                u32::try_from(*degree).map_err(|_| Unsupported::OutOfScope("nested_radicals"))?;
            let rad = eval_poly_surd(radicand, var, point)?;
            let rhs = eval_poly_surd(other, var, point)?;
            if deg.is_multiple_of(2) && (!is_non_negative(&rad)? || !is_non_negative(&rhs)?) {
                return Ok(false);
            }
            Ok(rad == rhs.checked_pow(deg)?)
        }
    }
}
