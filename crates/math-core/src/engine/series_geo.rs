//! Geometric-ratio detection shared by the series batteries.

use crate::ast::{Expr, SymbolId};
use crate::canon::canon;
use crate::num::Rat;

use super::limits_helpers::{rat_expr, substitute};
use super::series_conv::rat_value;
use super::series_power::TeleParts;

fn linear_slope(expr: &Expr, var: &SymbolId) -> Option<Rat> {
    match expr {
        Expr::Symbol(name) if name == var => Some(Rat::one()),
        Expr::Int(_) | Expr::Rat(_) => Some(Rat::zero()),
        Expr::Add(items) => {
            let mut total = Rat::zero();
            for item in items {
                let slope = linear_slope(item, var)?;
                total = total.checked_add(&slope).ok()?;
            }
            Some(total)
        }
        Expr::Mul(items) => {
            let mut slope = Rat::one();
            let mut seen = false;
            for item in items {
                if item.free_symbols().contains(var) {
                    if seen {
                        return None;
                    }
                    seen = true;
                    let child = linear_slope(item, var)?;
                    slope = slope.checked_mul(&child).ok()?;
                } else {
                    slope = slope.checked_mul(&rat_value(item)?).ok()?;
                }
            }
            Some(slope)
        }
        _ => None,
    }
}

/// Constant ratio of `c * r^n` with an exact `r`.
pub(crate) struct GeoParts {
    pub(crate) ratio: Expr,
}

/// Detects `c * r^n` with a variable-free base and integer slope/shift.
pub(crate) fn geometric_parts(body: &Expr, var: &SymbolId) -> Option<GeoParts> {
    let mut ratio = Expr::int(1);
    if body.free_symbols().contains(var) {
        let factors: Vec<&Expr> = match body {
            Expr::Mul(items) => items.iter().collect(),
            _ => vec![body],
        };
        for factor in factors {
            if !factor.free_symbols().contains(var) {
                continue;
            }
            let Expr::Pow(base, exponent) = factor else {
                return None;
            };
            let (base, exponent) = match base.as_ref() {
                Expr::Pow(inner_base, inner_exp) if !exponent.free_symbols().contains(var) => {
                    let outer = rat_value(exponent)?;
                    if !outer.is_integer() {
                        return None;
                    }
                    (
                        inner_base.as_ref(),
                        Expr::mul(vec![inner_exp.as_ref().clone(), exponent.as_ref().clone()]),
                    )
                }
                _ => (base.as_ref(), exponent.as_ref().clone()),
            };
            if base.free_symbols().contains(var) {
                return None;
            }
            let slope = linear_slope(&exponent, var)?;
            let shift = rat_value(&canon(&substitute(&exponent, var, &Expr::int(0))).ok()?)?;
            if slope.is_zero() || !slope.is_integer() || !shift.is_integer() {
                return None;
            }
            let base = base.clone();
            ratio = Expr::mul(vec![ratio, Expr::pow(base, rat_expr(&slope))]);
        }
    }
    Some(GeoParts {
        ratio: canon(&ratio).ok()?,
    })
}

/// Exact `(scale, head)` with the infinite sum `scale * head`.
pub(crate) fn telescope_head(parts: &TeleParts, lower: i64) -> Option<(Rat, Rat)> {
    let gap = parts.shift_b.checked_sub(parts.shift_a)?;
    if gap <= 0 {
        return None;
    }
    let base = lower.checked_add(parts.shift_a)?;
    if base < 1 {
        return None;
    }
    let mut head = Rat::zero();
    for offset in 0..gap {
        let denom = Rat::from_i64(base.checked_add(offset)?);
        head = head
            .checked_add(&Rat::one().checked_div(&denom).ok()?)
            .ok()?;
    }
    Some((parts.coeff.checked_div(&Rat::from_i64(gap)).ok()?, head))
}
