//! Independent integer number-theory verifier for `Obligation::NumberTheoryCheck`.
//!
//! Every value is recomputed from exact `Int` arithmetic here; no engine code is
//! called, so a printing bug in the solver cannot certify itself.

use super::exact_eval_int::closed_int;
use crate::ast::{Confidence, Expr, FuncKind, Step, VerifyFailure};
use crate::num::Int;

const MAX_PRIME_FACTOR_VALUE: i128 = 1_000_000_000_000;

/// Verifies a GCD, LCM, mod, prime-factorization, or polynomial-operator step.
pub(super) fn check(step: &Step) -> Result<Confidence, VerifyFailure> {
    if matches!(
        &step.before,
        Expr::FuncCall { name, order: 0, .. }
            if matches!(name.as_str(), "poly_deg" | "poly_rem" | "set_eq")
    ) {
        return super::poly_ops_verify::check(step);
    }
    if let Expr::Func(FuncKind::PrimeFactor, args) = &step.before {
        return prime_factor_result(args, &step.after);
    }
    if !matches!(
        &step.before,
        Expr::Func(FuncKind::Gcd | FuncKind::Lcm | FuncKind::Mod, _)
    ) {
        return Err(VerifyFailure::NumberTheoryMismatch);
    }
    if matches!(&step.before, Expr::Func(FuncKind::Gcd | FuncKind::Lcm, _))
        && !step.before.free_symbols().is_empty()
    {
        return super::poly_gcd_verify::check_poly_gcd_lcm(step);
    }
    let Some(expected) = closed_int(&step.before, 0) else {
        return Err(VerifyFailure::NumberTheoryMismatch);
    };
    let actual = closed_int(&step.after, 0);
    if actual.as_ref() == Some(&expected) {
        Ok(Confidence::Proved)
    } else {
        Err(VerifyFailure::NumberTheoryMismatch)
    }
}

fn prime_factor_result(args: &[Expr], after: &Expr) -> Result<Confidence, VerifyFailure> {
    let [arg] = args else {
        return Err(VerifyFailure::NumberTheoryMismatch);
    };
    let value = closed_int(arg, 0)
        .filter(|number| !number.is_zero())
        .and_then(|number| number.to_i64())
        .filter(|number| i128::from(number.unsigned_abs()) <= MAX_PRIME_FACTOR_VALUE)
        .ok_or(VerifyFailure::NumberTheoryMismatch)?;
    let total = Int::from_i64(value);
    let expected_neg = usize::from(value < 0);
    match decomposition(after, 0) {
        Some((product, all_prime, neg_ones))
            if all_prime && neg_ones == expected_neg && product == total =>
        {
            Ok(Confidence::Proved)
        }
        _ => Err(VerifyFailure::NumberTheoryMismatch),
    }
}

/// Returns `(product, all_prime, neg_one_count)` for a prime-power expression.
fn decomposition(expr: &Expr, depth: usize) -> Option<(Int, bool, usize)> {
    if depth > 64 {
        return None;
    }
    match expr {
        Expr::Int(value) => {
            if value == &Int::from_i64(-1) {
                Some((value.clone(), true, 1))
            } else {
                Some((value.clone(), is_prime(value), 0))
            }
        }
        Expr::Mul(items) => {
            if items.is_empty() {
                return None;
            }
            let mut product = Int::one();
            let mut all_prime = true;
            let mut neg_ones = 0usize;
            for item in items {
                let (value, prime, neg) = decomposition(item, depth + 1)?;
                product = product.checked_mul(&value).ok()?;
                all_prime &= prime;
                neg_ones = neg_ones.saturating_add(neg);
            }
            Some((product, all_prime, neg_ones))
        }
        Expr::Pow(base, exponent) => {
            let base = integer_ref(base)?;
            let power = exp_u32(exponent)?;
            Some((base.checked_pow(power).ok()?, is_prime(base), 0))
        }
        _ => None,
    }
}

fn exp_u32(expr: &Expr) -> Option<u32> {
    let value = integer_ref(expr)?.to_i64()?;
    u32::try_from(value).ok().filter(|power| *power > 0)
}

fn integer_ref(expr: &Expr) -> Option<&Int> {
    match expr {
        Expr::Int(value) => Some(value),
        _ => None,
    }
}

/// Deterministic trial-division primality test for bounded integers.
fn is_prime(value: &Int) -> bool {
    let Some(number) = value.to_i64() else {
        return false;
    };
    if number < 2 || i128::from(number) > MAX_PRIME_FACTOR_VALUE {
        return false;
    }
    let mut divisor = 2i64;
    while divisor.saturating_mul(divisor) <= number {
        if number % divisor == 0 {
            return false;
        }
        divisor = if divisor == 2 { 3 } else { divisor + 2 };
    }
    true
}
