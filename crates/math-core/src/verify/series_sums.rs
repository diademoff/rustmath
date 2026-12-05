//! Independent exact sums for convergent infinite series.
//!
//! Only geometric, telescoping and identically-zero bodies are recomputed here.
//! Any claimed sum that cannot be reproduced fails closed.

use core::cmp::Ordering;

use crate::ast::{Expr, SymbolId, VerifyFailure};
use crate::num::Rat;
use crate::poly::rational::extract_rational;

use super::domain_check::substitute_expr;
use super::m4_support::{int_value, is_zero, same, sign_of};
use super::numeric_eval::rat_expr;
use super::series_conv_tests::pseries_power;
use super::series_verify::{SumParts, constant_ratio, one_minus_square};

/// Shifts of `c / ((k + a)(k + b))` with an exact factor.
pub(super) struct TeleParts {
    coeff: Rat,
    shift_a: i64,
    shift_b: i64,
}

/// Detects a telescoping fraction with integer shifts.
pub(super) fn telescope_parts(body: &Expr, var: &SymbolId) -> Option<TeleParts> {
    let form = extract_rational(body, var).ok()??;
    if form.numer.degree().is_some_and(|degree| degree > 0) || form.denom.degree() != Some(2) {
        return None;
    }
    let coeff = form.numer.leading_coeff()?.clone();
    let (linear, constant) = (form.denom.coeff(1), form.denom.coeff(0));
    let disc = linear
        .checked_mul(&linear)
        .ok()?
        .checked_sub(&constant.checked_mul(&Rat::from_i64(4)).ok()?)
        .ok()?;
    let root = disc.checked_exact_sqrt().ok()??;
    let two = Rat::from_i64(2);
    let neg_b = form.denom.coeff(1).neg_val();
    let first = neg_b.checked_add(&root).ok()?.checked_div(&two).ok()?;
    let second = neg_b.checked_sub(&root).ok()?.checked_div(&two).ok()?;
    if !first.is_integer() || !second.is_integer() {
        return None;
    }
    let (mut low, mut high) = (
        first.numer().to_i64()?.checked_neg()?,
        second.numer().to_i64()?.checked_neg()?,
    );
    if low == high {
        return None;
    }
    if low > high {
        core::mem::swap(&mut low, &mut high);
    }
    Some(TeleParts {
        coeff,
        shift_a: low,
        shift_b: high,
    })
}

/// True when the absolute body `base` is provably convergent.
pub(super) fn absolute_base_converges(base: &Expr, var: &SymbolId, lower: i64) -> bool {
    if let Some(ratio) = constant_ratio(base, var, &Expr::int(0)) {
        return sign_of(&one_minus_square(&ratio)) == Some(Ordering::Greater);
    }
    if let Some(power) = pseries_power(base, var) {
        return sign_of(&Expr::add(vec![
            power,
            Expr::mul(vec![Expr::int(-1), Expr::int(1)]),
        ])) == Some(Ordering::Greater);
    }
    telescope_parts(base, var).is_some() && lower >= 1
}

/// Recomputes the exact infinite sum and rejects any mismatch.
pub(super) fn verify_sum(parts: &SumParts, sum: Option<&Expr>) -> Result<(), VerifyFailure> {
    let Some(claimed) = sum else {
        return Ok(());
    };
    let expected = expected_sum(parts).ok_or(VerifyFailure::SeriesMismatch)?;
    if same(&expected, claimed) {
        Ok(())
    } else {
        Err(VerifyFailure::SeriesMismatch)
    }
}

fn expected_sum(parts: &SumParts) -> Option<Expr> {
    if is_zero(&parts.body) {
        return Some(Expr::int(0));
    }
    if let Some(ratio) = constant_ratio(&parts.body, &parts.var, &Expr::int(0)) {
        if sign_of(&one_minus_square(&ratio)) != Some(Ordering::Greater) {
            return None;
        }
        let first = substitute_expr(&parts.body, &parts.var, &parts.lower);
        let decay = Expr::pow(
            Expr::add(vec![Expr::int(1), Expr::mul(vec![Expr::int(-1), ratio])]),
            Expr::int(-1),
        );
        return Some(Expr::mul(vec![first, decay]));
    }
    telescope_sum(parts)
}

fn telescope_sum(parts: &SumParts) -> Option<Expr> {
    let tel = telescope_parts(&parts.body, &parts.var)?;
    let lower = int_value(&parts.lower)?;
    let gap = tel.shift_b.checked_sub(tel.shift_a)?;
    if gap <= 0 {
        return None;
    }
    let base = lower.checked_add(tel.shift_a)?;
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
    let scale = tel.coeff.checked_div(&Rat::from_i64(gap)).ok()?;
    Some(rat_expr(&scale.checked_mul(&head).ok()?))
}
