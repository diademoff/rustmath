//! Independent combinatorics verifier using exact `Int` helpers only.

#![forbid(unsafe_code)]

use crate::ast::{
    Confidence, Expr, FuncKind, MAX_BINOMIAL_EXP, MAX_FACTORIAL_N, Step, VerifyFailure,
};
use crate::num::{Int, Rat};

use super::eval;
use super::obligations::VerificationContext;

const BUDGET_REASON: &str = "combinatorics_budget";

/// Verifies a factorial/binomial/permutation or binomial-expansion step.
pub(super) fn check_combinatorics(
    _ctx: &VerificationContext<'_>,
    step: &Step,
) -> Result<Confidence, VerifyFailure> {
    if binomial_shape(&step.before).is_some() {
        if let Some(failure) = check_power_expansion(&step.before, &step.after)? {
            return Err(failure);
        }
        return Ok(Confidence::Proved);
    }
    if binomial_shape(&step.after).is_some() {
        if let Some(failure) = check_power_expansion(&step.after, &step.before)? {
            return Err(failure);
        }
        return Ok(Confidence::Proved);
    }
    let before = exact_value(&step.before)?;
    let after = exact_value(&step.after)?;
    match (before, after) {
        (Some(left), Some(right)) if left == right => Ok(Confidence::Proved),
        (Some(_), Some(_)) => Err(VerifyFailure::CombinatoricsMismatch),
        _ => Err(VerifyFailure::CombinatoricsMismatch),
    }
}

fn check_power_expansion(
    before: &Expr,
    after: &Expr,
) -> Result<Option<VerifyFailure>, VerifyFailure> {
    let Some((base, exponent)) = binomial_shape(before) else {
        return Ok(None);
    };
    if exponent > MAX_BINOMIAL_EXP {
        return Err(VerifyFailure::BudgetExceeded(BUDGET_REASON));
    }
    let expansion = expand(base, exponent)?;
    if eval::eval_diff_is_zero(&expansion, after) {
        Ok(None)
    } else {
        Err(VerifyFailure::CombinatoricsMismatch)
    }
}

fn binomial_shape(expr: &Expr) -> Option<(&[Expr], u32)> {
    let Expr::Pow(base, exponent) = expr else {
        return None;
    };
    let Expr::Add(terms) = base.as_ref() else {
        return None;
    };
    if terms.len() != 2 {
        return None;
    }
    let power = int_u32(exponent)?;
    Some((terms.as_slice(), power))
}

fn expand(base: &[Expr], exponent: u32) -> Result<Expr, VerifyFailure> {
    let mut result = Vec::new();
    for k in 0..=exponent {
        let coefficient =
            Int::choose(exponent, k).map_err(|_| VerifyFailure::BudgetExceeded(BUDGET_REASON))?;
        let left = power(&base[0], exponent - k);
        let right = power(&base[1], k);
        let mut factors = vec![Expr::Int(coefficient)];
        if let Some(left) = left {
            factors.push(left);
        }
        if let Some(right) = right {
            factors.push(right);
        }
        result.push(Expr::mul(factors));
    }
    Ok(Expr::add(result))
}

fn power(base: &Expr, exponent: u32) -> Option<Expr> {
    match exponent {
        0 => None,
        1 => Some(base.clone()),
        _ => Some(Expr::pow(
            base.clone(),
            Expr::Int(Int::from_u64(u64::from(exponent))),
        )),
    }
}

fn exact_value(expr: &Expr) -> Result<Option<Rat>, VerifyFailure> {
    let mut depth = 0usize;
    exact_value_depth(expr, &mut depth)
}

fn exact_value_depth(expr: &Expr, depth: &mut usize) -> Result<Option<Rat>, VerifyFailure> {
    if *depth > 64 {
        return Ok(None);
    }
    *depth += 1;
    let value = match expr {
        Expr::Int(value) => Ok(Some(Rat::from_int(value.clone()))),
        Expr::Rat(value) => Ok(Some(value.clone())),
        Expr::Add(items) => fold_sum(items, depth),
        Expr::Mul(items) => fold_product(items, depth),
        Expr::Pow(base, exponent) => fold_power(base, exponent, depth),
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => {
            match exact_value_depth(&args[0], depth)? {
                Some(v) => v
                    .checked_exact_sqrt()
                    .map_err(|_| VerifyFailure::BudgetExceeded(BUDGET_REASON)),
                None => Ok(None),
            }
        }
        Expr::Func(kind, args) => Ok(fold_func(*kind, args)?.map(|v| Rat::from_int(v))),
        _ => Ok(None),
    };
    *depth -= 1;
    value
}

fn fold_sum(items: &[Expr], depth: &mut usize) -> Result<Option<Rat>, VerifyFailure> {
    let mut total = Rat::zero();
    for item in items {
        let Some(value) = exact_value_depth(item, depth)? else {
            return Ok(None);
        };
        total = total
            .checked_add(&value)
            .map_err(|_| VerifyFailure::BudgetExceeded(BUDGET_REASON))?;
    }
    Ok(Some(total))
}

fn fold_product(items: &[Expr], depth: &mut usize) -> Result<Option<Rat>, VerifyFailure> {
    let mut total = Rat::one();
    for item in items {
        let Some(value) = exact_value_depth(item, depth)? else {
            return Ok(None);
        };
        total = total
            .checked_mul(&value)
            .map_err(|_| VerifyFailure::BudgetExceeded(BUDGET_REASON))?;
    }
    Ok(Some(total))
}

fn fold_power(
    base: &Expr,
    exponent: &Expr,
    depth: &mut usize,
) -> Result<Option<Rat>, VerifyFailure> {
    let Some(power) = int_i32(exponent) else {
        return Ok(None);
    };
    let Some(value) = exact_value_depth(base, depth)? else {
        return Ok(None);
    };
    if value.is_zero() && power <= 0 {
        return Ok(None);
    }
    value
        .checked_pow(power)
        .map(Some)
        .map_err(|_| VerifyFailure::BudgetExceeded(BUDGET_REASON))
}

fn int_i32(expr: &Expr) -> Option<i32> {
    match expr {
        Expr::Int(value) => i32::try_from(value.to_i64()?).ok(),
        Expr::Rat(value) if value.is_integer() => i32::try_from(value.numer().to_i64()?).ok(),
        _ => None,
    }
}

fn fold_func(kind: FuncKind, args: &[Expr]) -> Result<Option<Int>, VerifyFailure> {
    match kind {
        FuncKind::Factorial if args.len() == 1 => {
            let Some(n) = int_u32(&args[0]) else {
                return Ok(None);
            };
            if u64::from(n) > MAX_FACTORIAL_N {
                return Err(VerifyFailure::BudgetExceeded(BUDGET_REASON));
            }
            Int::factorial(n)
                .map(Some)
                .map_err(|_| VerifyFailure::BudgetExceeded(BUDGET_REASON))
        }
        FuncKind::Choose | FuncKind::Perm if args.len() == 2 => {
            let (Some(n), Some(k)) = (int_u32(&args[0]), int_u32(&args[1])) else {
                return Ok(None);
            };
            if u64::from(n) > MAX_FACTORIAL_N {
                return Err(VerifyFailure::BudgetExceeded(BUDGET_REASON));
            }
            let value = if kind == FuncKind::Choose {
                Int::choose(n, k)
            } else {
                Int::perm(n, k)
            };
            value
                .map(Some)
                .map_err(|_| VerifyFailure::BudgetExceeded(BUDGET_REASON))
        }
        _ => Ok(None),
    }
}

fn int_u32(expr: &Expr) -> Option<u32> {
    match expr {
        Expr::Int(value) => u32::try_from(value.to_i64()?).ok(),
        Expr::Rat(value) if value.is_integer() => u32::try_from(value.numer().to_i64()?).ok(),
        _ => None,
    }
}
