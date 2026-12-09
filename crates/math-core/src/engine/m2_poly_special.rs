//! Special quartic root forms: biquadratic and reciprocal/palindromic.
//!
//! Only exact `Q(sqrt(d))` roots are produced. A form that would need a nested
//! radical reports `None`, so the caller keeps its usual unsupported verdict.

use core::cmp::Ordering;

use crate::ast::{Expr, FuncKind, Unsupported};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use super::plan;
use super::poly_extract::num_error;

/// Extracts real roots of a quartic via a quadratic substitution.
///
/// Returns `None` when the shape is unrelated or a required root is not in a
/// single quadratic field.
pub(crate) fn quartic_roots(poly: &UniPoly) -> Result<Option<Vec<(Expr, u8)>>, Unsupported> {
    if poly.degree() != Some(4) {
        return Ok(None);
    }
    let a = poly.coeff(4);
    if a.is_zero() {
        return Ok(None);
    }
    let b = poly.coeff(3);
    let c = poly.coeff(2);
    let d = poly.coeff(1);
    let e = poly.coeff(0);
    if b.is_zero() && d.is_zero() {
        return biquadratic(&a, &c, &e);
    }
    if e == a && d == b {
        return reciprocal(&a, &b, &c, false);
    }
    if e == a && d.neg_val() == b {
        return reciprocal(&a, &b, &c, true);
    }
    Ok(None)
}

/// `a*x^4 + c*x^2 + e = 0` through `t = x^2`.
fn biquadratic(a: &Rat, c: &Rat, e: &Rat) -> Result<Option<Vec<(Expr, u8)>>, Unsupported> {
    let mut roots = Vec::new();
    for (t, inner) in quadratic_roots(a, c, e)? {
        match t.sign_real()? {
            Ordering::Less => {}
            Ordering::Equal => roots.push((Expr::int(0), inner.saturating_mul(2))),
            Ordering::Greater => {
                if let Some(value) = rational_sqrt(&t) {
                    roots.push((negated(&value), inner));
                    roots.push((value.to_expr(), inner));
                } else {
                    let pos = Expr::func(FuncKind::Sqrt, vec![t.to_expr()]);
                    let neg = Expr::mul(vec![Expr::int(-1), pos.clone()]);
                    roots.push((neg, inner));
                    roots.push((pos, inner));
                }
            }
        }
    }
    Ok(Some(roots))
}

/// Reciprocal quartic through `t = x + 1/x` (or `x - 1/x` when skew).
fn reciprocal(
    a: &Rat,
    b: &Rat,
    c: &Rat,
    skew: bool,
) -> Result<Option<Vec<(Expr, u8)>>, Unsupported> {
    let two_a = a.checked_mul(&Rat::from_i64(2)).map_err(num_error)?;
    let offset = if skew {
        c.checked_add(&two_a).map_err(num_error)?
    } else {
        c.checked_sub(&two_a).map_err(num_error)?
    };
    let mut roots = Vec::new();
    for (t, inner) in quadratic_roots(a, b, &offset)? {
        if !skew && !reaches_two(&t)? {
            continue;
        }
        let Some(rational_t) = rational_of(&t) else {
            return Ok(None);
        };
        let squared = rational_t.checked_mul(&rational_t).map_err(num_error)?;
        let discriminant = if skew {
            squared.checked_add(&Rat::from_i64(4)).map_err(num_error)?
        } else {
            squared.checked_sub(&Rat::from_i64(4)).map_err(num_error)?
        };
        let Some(sqrt) = rational_sqrt(&QuadSurd::from_rat(&discriminant)) else {
            return Ok(None);
        };
        let half = QuadSurd::from_rat(
            &Rat::one()
                .checked_div(&Rat::from_i64(2))
                .map_err(num_error)?,
        );
        let value = QuadSurd::from_rat(&rational_t);
        if discriminant.is_zero() {
            let root = value.checked_mul(&half)?;
            roots.push((root.to_expr(), inner.saturating_mul(2)));
        } else {
            let first = value.checked_add(&sqrt)?.checked_mul(&half)?;
            let second = value.checked_sub(&sqrt)?.checked_mul(&half)?;
            roots.push((first.to_expr(), inner));
            roots.push((second.to_expr(), inner));
        }
    }
    Ok(Some(roots))
}

fn quadratic_roots(a: &Rat, b: &Rat, c: &Rat) -> Result<Vec<(QuadSurd, u8)>, Unsupported> {
    let discriminant = plan::discriminant(a, b, c)?;
    if discriminant.is_negative() {
        return Ok(Vec::new());
    }
    plan::quadratic_roots(a, b, &discriminant)
}

fn reaches_two(value: &QuadSurd) -> Result<bool, Unsupported> {
    let upper = QuadSurd::from_rat(&Rat::from_i64(2));
    let lower = QuadSurd::from_rat(&Rat::from_i64(-2));
    Ok(!matches!(value.cmp_real(&upper)?, Ordering::Less)
        || !matches!(value.cmp_real(&lower)?, Ordering::Greater))
}

fn rational_of(value: &QuadSurd) -> Option<Rat> {
    value.b().is_zero().then(|| value.a().clone())
}

fn rational_sqrt(value: &QuadSurd) -> Option<QuadSurd> {
    let rational = rational_of(value)?;
    if rational.is_negative() {
        return None;
    }
    QuadSurd::from_sqrt_rat(&rational).ok()
}

fn negated(value: &QuadSurd) -> Expr {
    QuadSurd::from_rat(&Rat::from_i64(-1))
        .checked_mul(value)
        .map_or_else(|_| value.to_expr(), |item| item.to_expr())
}
