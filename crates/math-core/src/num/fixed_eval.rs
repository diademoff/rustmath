//! Deterministic fixed-point evaluator used for cross-platform graph sampling.
//!
//! All values are scaled by [`SCALE`] and computed with checked integer
//! arithmetic only. No floating-point or platform math library is consulted.

use crate::ast::{Expr, FuncKind, MathConst, SymbolId};

/// Fixed-point scale for every sampled value.
pub const SCALE: i64 = 1_000_000;
/// Samples are clamped to `[-LIMIT, LIMIT]`.
pub const LIMIT: i64 = 1_000_000_000_000;

const PI: i64 = 3_141_593;
const TWO_PI: i64 = 6_283_185;
const E: i64 = 2_718_282;
const LN2: i64 = 693_147;
const LN10: i64 = 2_302_585;

/// Why a fixed-point evaluation could not produce a value.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum EvalError {
    /// The expression shape is outside the sampling evaluator.
    UnsupportedForm,
    /// The expression is undefined at this sample.
    Undefined,
}

/// Evaluates `expr` at the fixed-point sample `x`.
pub fn eval(expr: &Expr, var: &SymbolId, x: i64) -> Result<i64, EvalError> {
    match expr {
        Expr::Int(value) => value
            .to_i64()
            .map(|n| clamp(i128::from(n) * i128::from(SCALE)))
            .ok_or(EvalError::UnsupportedForm),
        Expr::Rat(value) => {
            let numer = value.numer().to_i64().ok_or(EvalError::UnsupportedForm)?;
            let denom = value.denom().to_i64().ok_or(EvalError::UnsupportedForm)?;
            if denom == 0 {
                return Err(EvalError::Undefined);
            }
            Ok(clamp(
                i128::from(numer) * i128::from(SCALE) / i128::from(denom),
            ))
        }
        Expr::Const(MathConst::Pi) => Ok(PI),
        Expr::Const(MathConst::E) => Ok(E),
        Expr::Const(MathConst::Infinity) => Ok(LIMIT),
        Expr::Const(MathConst::I) => Err(EvalError::UnsupportedForm),
        Expr::Symbol(name) if name == var => Ok(x.clamp(-LIMIT, LIMIT)),
        Expr::Symbol(_) => Err(EvalError::UnsupportedForm),
        Expr::Add(items) => {
            let mut total = 0i128;
            for item in items {
                total = total.saturating_add(i128::from(eval(item, var, x)?));
            }
            Ok(clamp(total))
        }
        Expr::Mul(items) => {
            let mut product = i128::from(SCALE);
            for item in items {
                product =
                    product.saturating_mul(i128::from(eval(item, var, x)?)) / i128::from(SCALE);
                product = i128::from(clamp(product));
            }
            Ok(clamp(product))
        }
        Expr::Pow(base, exponent) => pow_fixed(eval(base, var, x)?, eval(exponent, var, x)?),
        Expr::Func(kind, args) => func_fixed(*kind, args, var, x),
        Expr::System(_)
        | Expr::Rel(..)
        | Expr::Deriv { .. }
        | Expr::Limit { .. }
        | Expr::Integral { .. }
        | Expr::EvalBar { .. }
        | Expr::Sum { .. }
        | Expr::Matrix(_)
        | Expr::Det(_)
        | Expr::FuncCall { .. }
        | Expr::Opaque(_) => Err(EvalError::UnsupportedForm),
    }
}

fn func_fixed(kind: FuncKind, args: &[Expr], var: &SymbolId, x: i64) -> Result<i64, EvalError> {
    let value = |index: usize| -> Result<i64, EvalError> {
        args.get(index)
            .ok_or(EvalError::UnsupportedForm)
            .and_then(|arg| eval(arg, var, x))
    };
    match kind {
        FuncKind::Abs => Ok(value(0)?.abs().min(LIMIT)),
        FuncKind::Sqrt => sqrt_fixed(value(0)?),
        FuncKind::Ln => ln_fixed(value(0)?),
        FuncKind::Log10 => div_fixed(ln_fixed(value(0)?)?, LN10),
        FuncKind::Log => div_fixed(ln_fixed(value(0)?)?, ln_fixed(value(1)?)?),
        FuncKind::Sin => sin_fixed(value(0)?),
        FuncKind::Cos => cos_fixed(value(0)?),
        FuncKind::Tan => {
            let cosine = cos_fixed(value(0)?)?;
            if cosine == 0 {
                return Err(EvalError::Undefined);
            }
            div_fixed(sin_fixed(value(0)?)?, cosine)
        }
        FuncKind::Sign => Ok(value(0)?.signum() * SCALE),
        _ => Err(EvalError::UnsupportedForm),
    }
}

fn pow_fixed(base: i64, exponent: i64) -> Result<i64, EvalError> {
    if exponent % SCALE == 0 {
        let power = exponent / SCALE;
        return integer_pow(base, power);
    }
    if base <= 0 {
        return Err(EvalError::Undefined);
    }
    exp_fixed(clamp(
        i128::from(ln_fixed(base)?) * i128::from(exponent) / i128::from(SCALE),
    ))
}

fn integer_pow(base: i64, power: i64) -> Result<i64, EvalError> {
    let mut result = SCALE;
    let mut factor = base;
    let mut remaining = power.unsigned_abs();
    while remaining > 0 {
        if remaining & 1 == 1 {
            result = clamp(i128::from(result) * i128::from(factor) / i128::from(SCALE));
        }
        remaining >>= 1;
        if remaining > 0 {
            factor = clamp(i128::from(factor) * i128::from(factor) / i128::from(SCALE));
        }
    }
    if power < 0 {
        if result == 0 {
            return Err(EvalError::Undefined);
        }
        div_fixed(SCALE, result)
    } else {
        Ok(result)
    }
}

fn exp_fixed(x: i64) -> Result<i64, EvalError> {
    let mut scaled = x;
    let mut doublings = 0i64;
    while scaled > 693_147 {
        scaled -= LN2;
        doublings += 1;
    }
    while scaled < -693_147 {
        scaled += LN2;
        doublings -= 1;
    }
    let mut term = SCALE;
    let mut total = SCALE;
    for n in 1..=20i64 {
        term = clamp(i128::from(term) * i128::from(scaled) / i128::from(SCALE) / i128::from(n));
        total = clamp(i128::from(total) + i128::from(term));
        if term == 0 {
            break;
        }
    }
    scale_by_power_of_two(total, doublings)
}

fn ln_fixed(x: i64) -> Result<i64, EvalError> {
    if x <= 0 {
        return Err(EvalError::Undefined);
    }
    let mut value = x;
    let mut exponent = 0i64;
    while value >= 2 * SCALE {
        value /= 2;
        exponent += 1;
    }
    while value < SCALE {
        value *= 2;
        exponent -= 1;
    }
    let z = div_fixed(value - SCALE, value + SCALE)?;
    let mut term = z;
    let mut total = z;
    for n in 1..=30i64 {
        term = clamp(i128::from(term) * i128::from(z) / i128::from(SCALE) * i128::from(z));
        let add = term / (2 * n + 1);
        total = clamp(i128::from(total) + i128::from(add));
        if add == 0 {
            break;
        }
    }
    Ok(clamp(
        i128::from(2) * i128::from(total) + i128::from(exponent) * i128::from(LN2),
    ))
}

fn sin_fixed(x: i64) -> Result<i64, EvalError> {
    let reduced = x % TWO_PI;
    let mut term = reduced;
    let mut total = reduced;
    for n in 1..=12i64 {
        term = clamp(
            -i128::from(term) * i128::from(reduced) / i128::from(SCALE) * i128::from(reduced)
                / i128::from(SCALE)
                / i128::from((2 * n) * (2 * n + 1)),
        );
        total = clamp(i128::from(total) + i128::from(term));
        if term == 0 {
            break;
        }
    }
    Ok(total)
}

fn cos_fixed(x: i64) -> Result<i64, EvalError> {
    let reduced = x % TWO_PI;
    let mut term = SCALE;
    let mut total = SCALE;
    for n in 1..=12i64 {
        term = clamp(
            -i128::from(term) * i128::from(reduced) / i128::from(SCALE) * i128::from(reduced)
                / i128::from(SCALE)
                / i128::from((2 * n - 1) * (2 * n)),
        );
        total = clamp(i128::from(total) + i128::from(term));
        if term == 0 {
            break;
        }
    }
    Ok(total)
}

fn sqrt_fixed(x: i64) -> Result<i64, EvalError> {
    if x < 0 {
        return Err(EvalError::Undefined);
    }
    let scaled = u128::try_from(x).map_err(|_| EvalError::UnsupportedForm)?
        * u128::try_from(SCALE).map_err(|_| EvalError::UnsupportedForm)?;
    let root = integer_sqrt(scaled);
    i64::try_from(root)
        .map(|value| value.clamp(-LIMIT, LIMIT))
        .map_err(|_| EvalError::UnsupportedForm)
}

fn integer_sqrt(value: u128) -> u128 {
    if value < 2 {
        return value;
    }
    let mut guess = value / 2 + 1;
    let mut next = (guess + value / guess) / 2;
    while next < guess {
        guess = next;
        next = (guess + value / guess) / 2;
    }
    guess
}

fn scale_by_power_of_two(value: i64, doublings: i64) -> Result<i64, EvalError> {
    let mut result = i128::from(value);
    if doublings >= 0 {
        for _ in 0..doublings {
            result = result.saturating_mul(2);
            if result > i128::from(LIMIT) {
                return Ok(LIMIT);
            }
        }
    } else {
        for _ in 0..doublings.unsigned_abs() {
            result /= 2;
        }
    }
    Ok(clamp(result))
}

fn div_fixed(numerator: i64, denominator: i64) -> Result<i64, EvalError> {
    if denominator == 0 {
        return Err(EvalError::Undefined);
    }
    Ok(clamp(
        i128::from(numerator) * i128::from(SCALE) / i128::from(denominator),
    ))
}

fn clamp(value: i128) -> i64 {
    let limit = i128::from(LIMIT);
    i64::try_from(value.clamp(-limit, limit)).unwrap_or(if value < 0 { -LIMIT } else { LIMIT })
}
