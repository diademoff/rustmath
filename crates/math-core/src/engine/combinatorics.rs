//! Exact combinatorics evaluation and binomial expansion.

#![forbid(unsafe_code)]

use crate::ast::{
    Answer, Expr, FuncKind, MAX_BINOMIAL_EXP, MAX_FACTORIAL_N, Obligation, Unsupported,
};
use crate::canon::canon;
use crate::num::Int;

use super::kernels::{KernelOutcome, outcome};

const BUDGET: &str = "combinatorics_budget";
const MAX_DEPTH: usize = 64;

fn budget() -> Unsupported {
    Unsupported::OutOfScope(BUDGET)
}

/// Returns true when any subterm is a factorial, choose or perm call.
pub(crate) fn contains_comb(expr: &Expr) -> bool {
    matches!(
        expr,
        Expr::Func(FuncKind::Factorial | FuncKind::Choose | FuncKind::Perm, _)
    ) || expr.any_child(contains_comb)
}

fn as_u32(expr: &Expr) -> Result<u32, Unsupported> {
    let value = match expr {
        Expr::Int(number) => number.to_i64().ok_or_else(budget)?,
        Expr::Rat(number) if number.is_integer() => number.numer().to_i64().ok_or_else(budget)?,
        _ => return Err(budget()),
    };
    u32::try_from(value).map_err(|_| budget())
}

fn check_bound(number: u32) -> Result<(), Unsupported> {
    if u64::from(number) > MAX_FACTORIAL_N {
        return Err(budget());
    }
    Ok(())
}

fn func_int(kind: FuncKind, args: &[Expr]) -> Result<Int, Unsupported> {
    match (kind, args) {
        (FuncKind::Factorial, [input]) => {
            let number = as_u32(input)?;
            check_bound(number)?;
            Int::factorial(number).map_err(|_| budget())
        }
        (FuncKind::Choose, [first, second]) => {
            let (n, k) = (as_u32(first)?, as_u32(second)?);
            check_bound(n)?;
            Int::choose(n, k).map_err(|_| budget())
        }
        (FuncKind::Perm, [first, second]) => {
            let (n, k) = (as_u32(first)?, as_u32(second)?);
            check_bound(n)?;
            Int::perm(n, k).map_err(|_| budget())
        }
        _ => Err(budget()),
    }
}

/// Evaluates a closed combinatorial expression to an exact integer.
fn eval_int(expr: &Expr, depth: usize) -> Result<Int, Unsupported> {
    if depth > MAX_DEPTH {
        return Err(Unsupported::OutOfScope("expr_depth_exceeded"));
    }
    let next = depth + 1;
    match expr {
        Expr::Int(value) => Ok(value.clone()),
        Expr::Rat(value) if value.is_integer() => Ok(value.numer()),
        Expr::Add(items) => {
            let mut total = Int::zero();
            for item in items {
                total = total
                    .checked_add(&eval_int(item, next)?)
                    .map_err(|_| budget())?;
            }
            Ok(total)
        }
        Expr::Mul(items) => {
            let mut total = Int::one();
            for item in items {
                total = total
                    .checked_mul(&eval_int(item, next)?)
                    .map_err(|_| budget())?;
            }
            Ok(total)
        }
        Expr::Pow(base, exponent) => {
            let power = as_u32(exponent)?;
            eval_int(base, next)?
                .checked_pow(power)
                .map_err(|_| budget())
        }
        Expr::Func(kind, args) => func_int(*kind, args),
        _ => Err(budget()),
    }
}

/// Evaluates a closed factorial, choose or perm expression.
pub(crate) fn eval_kernel(
    problem: &Expr,
    current: &Expr,
) -> Result<Option<KernelOutcome>, Unsupported> {
    if !contains_comb(problem) {
        return Ok(None);
    }
    let after = Expr::Int(eval_int(current, 0)?);
    Ok(Some(outcome(
        after.clone(),
        Obligation::CombinatoricsCheck,
        Some(Answer::Expr(after)),
        Vec::new(),
    )))
}

/// Returns the exponent when `expr` is an exact non-negative integer.
fn binomial_exponent(expr: &Expr) -> Option<u32> {
    match expr {
        Expr::Int(value) => value.to_i64().and_then(|n| u32::try_from(n).ok()),
        Expr::Rat(value) if value.is_integer() => {
            value.numer().to_i64().and_then(|n| u32::try_from(n).ok())
        }
        _ => None,
    }
}

fn power_factor(base: &Expr, exponent: u32) -> Option<Expr> {
    match exponent {
        0 => None,
        1 => Some(base.clone()),
        _ => Some(Expr::pow(
            base.clone(),
            Expr::Int(Int::from_u64(u64::from(exponent))),
        )),
    }
}

/// Expands `(a + b)^n` with exact binomial coefficients.
pub(crate) fn expand_kernel(
    problem: &Expr,
    current: &Expr,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Expr::Pow(base, exponent) = problem else {
        return Ok(None);
    };
    let Expr::Add(terms) = base.as_ref() else {
        return Ok(None);
    };
    let [first, second] = terms.as_slice() else {
        return Ok(None);
    };
    let Some(number) = binomial_exponent(exponent) else {
        return Ok(None);
    };
    if number > MAX_BINOMIAL_EXP {
        return Err(budget());
    }
    let mut parts = Vec::new();
    for k in 0..=number {
        let coefficient = Int::choose(number, k).map_err(|_| budget())?;
        let mut factors = vec![Expr::Int(coefficient)];
        if let Some(left) = power_factor(first, number - k) {
            factors.push(left);
        }
        if let Some(right) = power_factor(second, k) {
            factors.push(right);
        }
        parts.push(Expr::mul(factors));
    }
    let after = canon(&Expr::add(parts))?;
    if after == *current && eval_int(current, 0).is_err() {
        return Ok(None);
    }
    Ok(Some(outcome(
        after.clone(),
        Obligation::CombinatoricsCheck,
        Some(Answer::Expr(after)),
        Vec::new(),
    )))
}
