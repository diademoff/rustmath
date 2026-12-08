//! Exact rational, root and fraction helpers for `verify`.

use std::collections::BTreeMap;

use crate::ast::{Expr, FuncKind, SymbolId};
use crate::canon::surd::QuadSurd;
use crate::num::{Int, Rat};
use crate::poly::unipoly::UniPoly;

use super::eval::{self, Polynomial};
use super::exact_eval::as_int;

pub(crate) fn sqrt_value(value: &QuadSurd) -> Option<QuadSurd> {
    if value.b().is_zero() {
        if value.a().is_negative() {
            return None;
        }
        return QuadSurd::from_sqrt_rat(value.a()).ok();
    }
    let a = value.a();
    let b = value.b();
    let radicand = Rat::from_int(value.d().clone());
    let norm = a
        .checked_mul(a)
        .ok()?
        .checked_sub(&b.checked_mul(b).ok()?.checked_mul(&radicand).ok()?)
        .ok()?;
    let norm_root = rat_sqrt(&norm)?;
    let two = Rat::from_i64(2);
    for first in [
        a.checked_add(&norm_root).ok()?.checked_div(&two).ok()?,
        a.checked_sub(&norm_root).ok()?.checked_div(&two).ok()?,
    ] {
        let Some(first_root) = rat_sqrt(&first) else {
            continue;
        };
        if first_root.is_zero() {
            continue;
        }
        let Some(second) = b.checked_div(&two.checked_mul(&first_root).ok()?).ok() else {
            continue;
        };
        let Ok(candidate) = QuadSurd::new(first_root, second, value.d().clone()) else {
            continue;
        };
        let candidate = match candidate.sign_real().ok()? {
            core::cmp::Ordering::Less => candidate
                .checked_mul(&QuadSurd::from_rat(&Rat::from_i64(-1)))
                .ok()?,
            _ => candidate,
        };
        if candidate.checked_pow(2).ok().as_ref() == Some(value) {
            return Some(candidate);
        }
    }
    None
}

fn rat_sqrt(value: &Rat) -> Option<Rat> {
    if value.is_negative() {
        return None;
    }
    let numer = value.numer().checked_exact_sqrt().ok()??;
    let denom = value.denom().checked_exact_sqrt().ok()??;
    Rat::new(numer, denom).ok()
}

pub(crate) fn nth_root_value(value: &QuadSurd, degree: u32) -> Option<QuadSurd> {
    if degree < 2 || !value.b().is_zero() {
        return None;
    }
    let rational = value.a();
    let negative = rational.is_negative();
    if negative && degree.is_multiple_of(2) {
        return None;
    }
    let numer = exact_root_int(&rational.numer().abs(), degree)?;
    let denom = exact_root_int(&rational.denom(), degree)?;
    let root = Rat::new(numer, denom).ok()?;
    let signed = if negative { root.neg_val() } else { root };
    Some(QuadSurd::from_rat(&signed))
}

fn exact_root_int(value: &Int, degree: u32) -> Option<Int> {
    if value.is_zero() || value.is_one() {
        return Some(value.clone());
    }
    let bits = value.bit_len() / u64::from(degree) + 1;
    let mut high = Int::one();
    for _ in 0..bits {
        high = high.checked_mul(&Int::from_i64(2)).ok()?;
    }
    let mut low = Int::zero();
    let one = Int::one();
    let two = Int::from_i64(2);
    while low.checked_add(&one).ok()? < high {
        let mid = low.checked_add(&high).ok()?.checked_div_euclid(&two).ok()?;
        if mid.checked_pow(degree).ok()? <= *value {
            low = mid;
        } else {
            high = mid;
        }
    }
    (low.checked_pow(degree).ok()? == *value).then_some(low)
}

/// Splits an expression into `(numerator, denominator)` polynomials.
pub(crate) fn fraction(expr: &Expr) -> Option<(Polynomial, Polynomial)> {
    if let Some(simplified) = super::exact_eval::reduction(expr)
        && &simplified != expr
    {
        return fraction(&simplified);
    }
    match expr {
        Expr::Add(items) => fraction_sum(items),
        Expr::Mul(items) => fraction_product(items),
        Expr::Pow(base, exponent) => fraction_power(base, exponent),
        Expr::Func(FuncKind::PolyDiv, args) if args.len() == 2 => {
            let (numer, denom) = fraction(&args[0])?;
            let (divisor, divisor_denom) = fraction(&args[1])?;
            Some((
                eval::mul_poly(&numer, &divisor_denom).ok()?,
                eval::mul_poly(&denom, &divisor).ok()?,
            ))
        }
        _ => {
            let poly = eval::polynomial(expr).ok().flatten()?;
            Some((poly, one_poly()))
        }
    }
}

fn one_poly() -> Polynomial {
    let mut poly = Polynomial::new();
    poly.insert(BTreeMap::new(), QuadSurd::from_rat(&Rat::one()));
    poly
}

fn fraction_sum(items: &[Expr]) -> Option<(Polynomial, Polynomial)> {
    let mut total = (Polynomial::new(), one_poly());
    for item in items {
        let (numer, denom) = fraction(item)?;
        let left = eval::mul_poly(&total.0, &denom).ok()?;
        let right = eval::mul_poly(&numer, &total.1).ok()?;
        total.0 = eval::add_poly(&left, &right).ok()?;
        total.1 = eval::mul_poly(&total.1, &denom).ok()?;
    }
    Some(total)
}

fn fraction_product(items: &[Expr]) -> Option<(Polynomial, Polynomial)> {
    let mut numer = one_poly();
    let mut denom = one_poly();
    for item in items {
        let (item_numer, item_denom) = fraction(item)?;
        numer = eval::mul_poly(&numer, &item_numer).ok()?;
        denom = eval::mul_poly(&denom, &item_denom).ok()?;
    }
    Some((numer, denom))
}

fn fraction_power(base: &Expr, exponent: &Expr) -> Option<(Polynomial, Polynomial)> {
    let power = as_int(exponent).and_then(Int::to_i64)?;
    let power = i32::try_from(power).ok()?;
    let (numer, denom) = fraction(base)?;
    let magnitude = power.unsigned_abs();
    if power >= 0 {
        Some((
            eval::pow_poly(&numer, magnitude).ok()?,
            eval::pow_poly(&denom, magnitude).ok()?,
        ))
    } else {
        Some((
            eval::pow_poly(&denom, magnitude).ok()?,
            eval::pow_poly(&numer, magnitude).ok()?,
        ))
    }
}

/// Returns the numerator of `left - right` after clearing denominators.
pub(crate) fn residual_numerator(left: &Expr, right: &Expr) -> Option<Polynomial> {
    let (left_numer, left_denom) = fraction(left)?;
    let (right_numer, right_denom) = fraction(right)?;
    let first = eval::mul_poly(&left_numer, &right_denom).ok()?;
    let second = eval::mul_poly(&right_numer, &left_denom).ok()?;
    eval::sub_poly(&first, &second).ok()
}

pub(crate) fn rational_diff_is_zero(left: &Expr, right: &Expr) -> bool {
    residual_numerator(left, right).is_some_and(|poly| poly.is_empty())
}

/// True when two equations have the same numerator after clearing denominators.
pub(crate) fn numerators_equal(left: (&Expr, &Expr), right: (&Expr, &Expr)) -> bool {
    let (Some(first), Some(second)) = (
        residual_numerator(left.0, left.1),
        residual_numerator(right.0, right.1),
    ) else {
        return false;
    };
    eval::sub_poly(&first, &second).is_ok_and(|poly| poly.is_empty())
}

/// Splits `left - right` into univariate `(numerator, denominator)`.
pub(crate) fn univariate_fraction(
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Option<(UniPoly, UniPoly)> {
    let (left_numer, left_denom) = fraction(left)?;
    let (right_numer, right_denom) = fraction(right)?;
    let first = eval::mul_poly(&left_numer, &right_denom).ok()?;
    let second = eval::mul_poly(&right_numer, &left_denom).ok()?;
    let numer = eval::sub_poly(&first, &second).ok()?;
    let denom = eval::mul_poly(&left_denom, &right_denom).ok()?;
    Some((to_unipoly(&numer, var)?, to_unipoly(&denom, var)?))
}

fn to_unipoly(poly: &Polynomial, var: &SymbolId) -> Option<UniPoly> {
    let mut coefficients: BTreeMap<usize, Rat> = BTreeMap::new();
    for (monomial, coefficient) in poly {
        let mut degree = 0usize;
        for (symbol, exponent) in monomial {
            if symbol != var {
                return None;
            }
            degree = degree.checked_add(usize::try_from(*exponent).ok()?)?;
        }
        if !coefficient.b().is_zero() {
            return None;
        }
        let existing = coefficients.entry(degree).or_insert_with(Rat::zero);
        *existing = existing.checked_add(coefficient.a()).ok()?;
    }
    let length = coefficients
        .keys()
        .next_back()
        .map_or(0, |degree| degree + 1);
    let mut values = vec![Rat::zero(); length];
    for (degree, coefficient) in coefficients {
        values[degree] = coefficient;
    }
    UniPoly::from_coeffs(values).ok()
}

/// Reinterprets an algebraic polynomial as univariate coefficients in `var`.
pub(crate) fn univariate(
    poly: &eval::Polynomial,
    var: &SymbolId,
) -> Option<BTreeMap<u32, QuadSurd>> {
    let mut out = BTreeMap::new();
    for (monomial, coefficient) in poly {
        let mut power = 0u32;
        for (symbol, exponent) in monomial {
            if symbol != var {
                return None;
            }
            let exponent = u32::try_from(*exponent).ok()?;
            power = power.checked_add(exponent)?;
        }
        out.insert(power, coefficient.clone());
    }
    Some(out)
}
