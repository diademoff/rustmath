//! Independent integer number-theory verifier for `Obligation::NumberTheoryCheck`.
//!
//! Every value is recomputed from exact `Int` arithmetic here; no engine code is
//! called, so a printing bug in the solver cannot certify itself.

use crate::ast::{Confidence, Expr, FuncKind, Step, VerifyFailure};
use crate::num::Int;

const MAX_PRIME_FACTOR_VALUE: i128 = 1_000_000_000_000;

/// Verifies a GCD, LCM, mod or prime-factorization step.
pub(super) fn check(step: &Step) -> Result<Confidence, VerifyFailure> {
    let value = match &step.before {
        Expr::Func(FuncKind::Gcd, args) => gcd_value(args),
        Expr::Func(FuncKind::Lcm, args) => lcm_value(args),
        Expr::Func(FuncKind::Mod, args) => mod_value(args),
        Expr::Func(FuncKind::PrimeFactor, args) => {
            return prime_factor_result(args, &step.after);
        }
        _ => None,
    };
    match value {
        Some(expected) => {
            if integer_of(&step.after).as_ref() == Some(&expected) {
                Ok(Confidence::Proved)
            } else {
                Err(VerifyFailure::NumberTheoryMismatch)
            }
        }
        None => Err(VerifyFailure::NumberTheoryMismatch),
    }
}

fn args_pair(args: &[Expr]) -> Option<(Int, Int)> {
    let [left, right] = args else {
        return None;
    };
    Some((signed_int(left)?, signed_int(right)?))
}

fn gcd_value(args: &[Expr]) -> Option<Int> {
    let (left, right) = args_pair(args)?;
    (!left.is_zero() || !right.is_zero()).then(|| left.gcd(&right))
}

fn lcm_value(args: &[Expr]) -> Option<Int> {
    let (left, right) = args_pair(args)?;
    if left.is_zero() || right.is_zero() {
        return None;
    }
    let divisor = left.gcd(&right);
    let product = left.abs().checked_mul(&right.abs()).ok()?;
    product.checked_div_exact(&divisor).ok().flatten()
}

fn mod_value(args: &[Expr]) -> Option<Int> {
    let (dividend, divisor) = args_pair(args)?;
    divisor
        .is_positive()
        .then(|| dividend.checked_rem_euclid(&divisor).ok())
        .flatten()
}

fn prime_factor_result(args: &[Expr], after: &Expr) -> Result<Confidence, VerifyFailure> {
    let value = args
        .first()
        .and_then(signed_int)
        .filter(|number| number.is_positive())
        .and_then(|number| number.to_i64())
        .filter(|number| i128::from(*number) <= MAX_PRIME_FACTOR_VALUE)
        .ok_or(VerifyFailure::NumberTheoryMismatch)?;
    let total = Int::from_i64(value);
    match decomposition(after) {
        Some((product, all_prime)) if all_prime && product == total => Ok(Confidence::Proved),
        _ => Err(VerifyFailure::NumberTheoryMismatch),
    }
}

/// Returns the product of a prime-power expression and whether every base is prime.
fn decomposition(expr: &Expr) -> Option<(Int, bool)> {
    match expr {
        Expr::Int(value) => Some((value.clone(), is_prime(value))),
        Expr::Mul(items) => {
            let mut product = Int::one();
            let mut all_prime = true;
            for item in items {
                let (value, prime) = decomposition(item)?;
                product = product.checked_mul(&value).ok()?;
                all_prime &= prime;
            }
            Some((product, all_prime))
        }
        Expr::Pow(base, exponent) => {
            let base = integer_ref(base)?;
            let power = exp_u32(exponent)?;
            Some((base.checked_pow(power).ok()?, is_prime(base)))
        }
        _ => None,
    }
}

fn exp_u32(expr: &Expr) -> Option<u32> {
    let value = integer_ref(expr)?.to_i64()?;
    u32::try_from(value).ok().filter(|power| *power > 0)
}

fn integer_of(expr: &Expr) -> Option<Int> {
    signed_int(expr)
}

/// Evaluates a small signed integer literal or product of literals.
fn signed_int(expr: &Expr) -> Option<Int> {
    match expr {
        Expr::Int(value) => Some(value.clone()),
        Expr::Rat(value) if value.is_integer() => Some(value.numer()),
        Expr::Mul(items) => items.iter().try_fold(Int::one(), |total, item| {
            total.checked_mul(&signed_int(item)?).ok()
        }),
        _ => None,
    }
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
    if number < 2 {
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
