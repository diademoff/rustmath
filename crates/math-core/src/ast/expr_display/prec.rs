//! Operator-precedence rendering for sums, products and powers.

use core::fmt;

use super::super::Expr;
use super::factors::{
    can_juxtapose, coefficient_juxtaposes, drop_identity_factors, flatten_mul, is_one,
    needs_denominator_parens, needs_factor_parens, needs_pow_base_parens, needs_pow_exp_parens,
    negative_exponent, resolve_sign, split_denominators, split_leading_sign,
};
use crate::num::Int;

pub(super) fn write_add(f: &mut fmt::Formatter<'_>, items: &[Expr]) -> fmt::Result {
    for (index, item) in super::ordered_terms(items).iter().enumerate() {
        let (negative, magnitude) = resolve_sign(item, false);
        if negative {
            f.write_str(if index == 0 { "-" } else { " - " })?;
            write_unary(f, &magnitude)?;
        } else {
            if index > 0 {
                f.write_str(" + ")?;
            }
            write!(f, "{magnitude}")?;
        }
    }
    Ok(())
}

pub(super) fn write_mul(f: &mut fmt::Formatter<'_>, items: &[Expr]) -> fmt::Result {
    let mut flattened = Vec::with_capacity(items.len());
    flatten_mul(items, &mut flattened);
    let (negative, coefficient, factors) = split_leading_sign(&flattened);
    if negative {
        f.write_str("-")?;
    }
    let factors = drop_identity_factors(factors);
    let coefficient_written = write_coefficient(f, coefficient.as_ref())?;
    let coefficient_is_integer = coefficient
        .as_ref()
        .is_none_or(|value| matches!(value, Expr::Int(_)));
    let (numerators, denominators) = split_denominators(&factors);
    if denominators.is_empty() {
        return write_product(f, &numerators, coefficient_written, coefficient_is_integer);
    }
    if numerators.is_empty() {
        if !coefficient_written {
            f.write_str("1")?;
        }
    } else {
        write_product(f, &numerators, coefficient_written, coefficient_is_integer)?;
    }
    write_denominators(f, &denominators)
}

pub(super) fn write_pow(f: &mut fmt::Formatter<'_>, base: &Expr, exponent: &Expr) -> fmt::Result {
    if let Some(value) = negative_exponent(exponent) {
        f.write_str("1/")?;
        return write_denominator_factor(f, base, &value.abs());
    }
    write_power_base(f, base)?;
    f.write_str("^")?;
    write_power_exponent(f, exponent)
}

pub(super) fn write_sequence(
    f: &mut fmt::Formatter<'_>,
    items: &[Expr],
    separator: &str,
) -> fmt::Result {
    for (index, item) in items.iter().enumerate() {
        if index > 0 {
            f.write_str(separator)?;
        }
        write!(f, "{item}")?;
    }
    Ok(())
}

fn write_product(
    f: &mut fmt::Formatter<'_>,
    factors: &[&Expr],
    coefficient_written: bool,
    coefficient_is_integer: bool,
) -> fmt::Result {
    if factors.is_empty() {
        return Ok(());
    }
    if coefficient_written && !(coefficient_is_integer && coefficient_juxtaposes(factors[0])) {
        f.write_str("*")?;
    }
    write_factor(f, factors[0])?;
    for pair in factors.windows(2) {
        if !can_juxtapose(pair[0], pair[1]) {
            f.write_str("*")?;
        }
        write_factor(f, pair[1])?;
    }
    Ok(())
}

fn write_factor(f: &mut fmt::Formatter<'_>, expr: &Expr) -> fmt::Result {
    if needs_factor_parens(expr) {
        write!(f, "({expr})")
    } else {
        write!(f, "{expr}")
    }
}

fn write_unary(f: &mut fmt::Formatter<'_>, expr: &Expr) -> fmt::Result {
    if matches!(expr, Expr::Add(_) | Expr::Rel(..)) {
        write!(f, "({expr})")
    } else {
        write!(f, "{expr}")
    }
}

fn write_coefficient(
    f: &mut fmt::Formatter<'_>,
    coefficient: Option<&Expr>,
) -> Result<bool, fmt::Error> {
    let Some(coefficient) = coefficient else {
        return Ok(false);
    };
    if is_one(coefficient) {
        return Ok(false);
    }
    write!(f, "{coefficient}")?;
    Ok(true)
}

fn write_denominators(f: &mut fmt::Formatter<'_>, denominators: &[(&Expr, &Expr)]) -> fmt::Result {
    if let [(base, exponent)] = denominators {
        f.write_str("/")?;
        return write_denominator_pair(f, base, exponent);
    }
    f.write_str("/(")?;
    for (index, (base, exponent)) in denominators.iter().enumerate() {
        if index > 0 {
            f.write_str("*")?;
        }
        write_denominator_pair(f, base, exponent)?;
    }
    f.write_str(")")
}

fn write_denominator_pair(f: &mut fmt::Formatter<'_>, base: &Expr, exponent: &Expr) -> fmt::Result {
    match exponent {
        Expr::Int(value) => write_denominator_factor(f, base, &value.abs()),
        _ => write_pow(f, base, exponent),
    }
}

fn write_denominator_factor(
    f: &mut fmt::Formatter<'_>,
    base: &Expr,
    magnitude: &Int,
) -> fmt::Result {
    if magnitude.is_one() {
        if needs_denominator_parens(base) {
            return write!(f, "({base})");
        }
        return write!(f, "{base}");
    }
    write_pow(f, base, &Expr::Int(magnitude.clone()))
}

fn write_power_base(f: &mut fmt::Formatter<'_>, base: &Expr) -> fmt::Result {
    if needs_pow_base_parens(base) {
        write!(f, "({base})")
    } else {
        write!(f, "{base}")
    }
}

fn write_power_exponent(f: &mut fmt::Formatter<'_>, exponent: &Expr) -> fmt::Result {
    if needs_pow_exp_parens(exponent) {
        write!(f, "({exponent})")
    } else {
        write!(f, "{exponent}")
    }
}
