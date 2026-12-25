//! Exact constant evaluation shared by canonicalization and surd arithmetic.

use crate::ast::{Expr, FuncKind, MathConst, Unsupported};
use crate::num::{Int, NumError, Rat};

use super::surd::QuadSurd;

/// Converts an exact number into its canonical expression form.
pub(crate) fn rat_to_expr(value: &Rat) -> Expr {
    if value.is_integer() {
        Expr::Int(value.numer())
    } else {
        Expr::Rat(value.clone())
    }
}

/// Maps numeric budget and domain failures onto the public error type.
pub(crate) fn to_unsupported(error: NumError) -> Unsupported {
    match error {
        NumError::BitBudgetExceeded { .. } => {
            Unsupported::OutOfScope("integer_bit_budget_exceeded")
        }
        NumError::DivisionByZero | NumError::NegativeExponent => {
            Unsupported::OutOfScope("division_by_zero")
        }
        NumError::NegativeRadicand => Unsupported::OutOfScope("non_real_power"),
        NumError::InvalidLiteral(_) => Unsupported::OutOfScope("invalid_number"),
    }
}

/// Returns the integer literal held by `expr`, if any.
pub(crate) fn as_int(expr: &Expr) -> Option<&Int> {
    match expr {
        Expr::Int(value) => Some(value),
        _ => None,
    }
}

/// Returns the rational value held by `expr`, promoting integers.
pub(crate) fn as_rat(expr: &Expr) -> Option<Rat> {
    match expr {
        Expr::Int(value) => Some(Rat::from_int(value.clone())),
        Expr::Rat(value) => Some(value.clone()),
        _ => None,
    }
}

/// True when `expr` is an exact positive real constant.
///
/// `e` and `pi` are positive; `i` and symbolic expressions are not.
pub(crate) fn is_positive_const(expr: &Expr) -> bool {
    match expr {
        Expr::Int(value) => value.is_positive(),
        Expr::Rat(value) => value.is_positive(),
        Expr::Const(MathConst::E | MathConst::Pi) => true,
        _ => false,
    }
}

/// True when `expr` is defined for every real value of its symbols.
///
/// Guards `0 * x -> 0`: the product may only collapse when no factor can be
/// undefined (negative powers, roots of symbols, logarithms of symbols,
/// relations, opaque nodes).
pub(crate) fn is_total(expr: &Expr) -> bool {
    match expr {
        Expr::Int(_)
        | Expr::Rat(_)
        | Expr::Const(MathConst::Pi | MathConst::E | MathConst::I)
        | Expr::Symbol(_) => true,
        Expr::Const(MathConst::Infinity) => false,
        Expr::Add(items) | Expr::Mul(items) => items.iter().all(is_total),
        Expr::Pow(base, exponent) => {
            if matches!(base.as_ref(), Expr::Const(MathConst::E)) {
                is_total(exponent)
            } else {
                as_int(exponent).is_some_and(|value| value.is_positive() && is_total(base))
            }
        }
        Expr::Func(FuncKind::Sqrt, args) => {
            args.len() == 1 && as_rat(&args[0]).is_some_and(|value| !value.is_negative())
        }
        Expr::Func(FuncKind::Abs, args) => args.len() == 1 && is_total(&args[0]),
        Expr::Func(FuncKind::Root, args) => root_is_total(args),
        Expr::Func(FuncKind::Ln | FuncKind::Log10, args) => {
            args.len() == 1 && is_positive_const(&args[0])
        }
        Expr::Func(FuncKind::Log, args) => log_is_total(args),
        Expr::Func(_, _) => false,
        Expr::Rel(_, _, _) | Expr::System(_) | Expr::Opaque(_) => false,
        Expr::Deriv { .. } | Expr::Limit { .. } | Expr::Integral { .. } | Expr::EvalBar { .. } => {
            false
        }
        Expr::Sum { .. } | Expr::Matrix(_) | Expr::Det(_) | Expr::FuncCall { .. } => false,
    }
}

fn root_is_total(args: &[Expr]) -> bool {
    let [degree, radicand] = args else {
        return false;
    };
    let Some(value) = as_int(degree).and_then(Int::to_i64) else {
        return false;
    };
    if value.unsigned_abs().is_multiple_of(2) {
        value >= 2 && as_rat(radicand).is_some_and(|radicand| !radicand.is_negative())
    } else {
        value >= 3 && is_total(radicand)
    }
}

fn log_is_total(args: &[Expr]) -> bool {
    let [arg, base] = args else {
        return false;
    };
    is_positive_const(arg)
        && is_positive_const(base)
        && !as_rat(base).is_some_and(|value| value.is_one())
}

/// Largest exponent searched when matching `arg == base^k` for logarithms.
const MAX_LOG_EXPONENT: u32 = 64;

/// Largest degree tried when matching `base == p^m` for rational logarithms.
const MAX_LOG_ROOT_DEGREE: u32 = 16;

/// Exact non-negative integer `degree`-th root, or `None` when it is irrational.
pub(crate) fn exact_nth_root(value: &Int, degree: u32) -> Result<Option<Int>, Unsupported> {
    if degree < 2 || value.is_negative() {
        return Ok(None);
    }
    if value.is_zero() || value.is_one() {
        return Ok(Some(value.clone()));
    }
    let steps = value.bit_len() / u64::from(degree) + 1;
    let mut high = Int::one();
    for _ in 0..steps {
        high = high
            .checked_mul(&Int::from_u64(2))
            .map_err(to_unsupported)?;
    }
    let mut low = Int::zero();
    let one = Int::one();
    let two = Int::from_i64(2);
    while low.checked_add(&one).map_err(to_unsupported)? < high {
        let mid = low
            .checked_add(&high)
            .map_err(to_unsupported)?
            .checked_div_euclid(&two)
            .map_err(to_unsupported)?;
        if mid.checked_pow(degree).map_err(to_unsupported)? <= *value {
            low = mid;
        } else {
            high = mid;
        }
    }
    if low.checked_pow(degree).map_err(to_unsupported)? == *value {
        Ok(Some(low))
    } else {
        Ok(None)
    }
}

/// Exact rational `degree`-th root, preserving the sign for odd degrees.
pub(crate) fn exact_nth_root_rat(value: &Rat, degree: u32) -> Result<Option<Rat>, Unsupported> {
    let numer = value.numer();
    let negative = numer.is_negative();
    if negative && degree.is_multiple_of(2) {
        return Ok(None);
    }
    let Some(root_numer) = exact_nth_root(&numer.abs(), degree)? else {
        return Ok(None);
    };
    let Some(root_denom) = exact_nth_root(&value.denom(), degree)? else {
        return Ok(None);
    };
    let root = Rat::new(root_numer, root_denom).map_err(to_unsupported)?;
    Ok(Some(if negative { root.neg_val() } else { root }))
}

/// Exact integer exponent `k` with `base^k == value`, searched in `[-64, 64]`.
pub(crate) fn exact_power(base: &Rat, value: &Rat) -> Result<Option<i32>, Unsupported> {
    if !base.is_positive() || base.is_one() || !value.is_positive() {
        return Ok(None);
    }
    let mut power = Rat::one();
    for exponent in 0..=MAX_LOG_EXPONENT {
        if &power == value {
            let exponent =
                i32::try_from(exponent).map_err(|_| Unsupported::OutOfScope("log_exponent"))?;
            return Ok(Some(exponent));
        }
        power = power.checked_mul(base).map_err(to_unsupported)?;
    }
    let mut power = Rat::one();
    for exponent in 1..=MAX_LOG_EXPONENT {
        power = power.checked_div(base).map_err(to_unsupported)?;
        if &power == value {
            let exponent =
                i32::try_from(exponent).map_err(|_| Unsupported::OutOfScope("log_exponent"))?;
            return Ok(Some(-exponent));
        }
    }
    Ok(None)
}

/// Exact `log_base(arg)` as a rational, including fractional exponents.
pub(crate) fn exact_log(base: &Rat, arg: &Rat) -> Result<Option<Rat>, Unsupported> {
    if let Some(power) = exact_power(base, arg)? {
        return Ok(Some(Rat::from_i64(i64::from(power))));
    }
    for degree in 2..=MAX_LOG_ROOT_DEGREE {
        let Some(root) = exact_nth_root_rat(base, degree)? else {
            continue;
        };
        if root.is_one() || !root.is_positive() {
            continue;
        }
        if let Some(power) = exact_power(&root, arg)? {
            let ratio = Rat::new(
                Int::from_i64(i64::from(power)),
                Int::from_u64(u64::from(degree)),
            )
            .map_err(to_unsupported)?;
            return Ok(Some(ratio));
        }
    }
    Ok(None)
}

/// Folds `base ^ exponent` for constant operands, leaving symbolic powers alone.
pub(crate) fn fold_pow(base: &Expr, exponent: &Expr) -> Result<Option<Expr>, Unsupported> {
    if let Some(value) = as_int(exponent) {
        return fold_pow_int(base, value);
    }
    if let Some(value) = as_rat(exponent) {
        return fold_pow_rat(base, &value);
    }
    Ok(None)
}

/// Folds an exact square root of a non-negative constant.
pub(crate) fn try_sqrt(argument: &Expr) -> Result<Option<Expr>, Unsupported> {
    match argument {
        Expr::Int(value) if !value.is_negative() => {
            Ok(Some(QuadSurd::from_sqrt_int(value)?.to_expr()))
        }
        Expr::Rat(value) if !value.is_negative() => {
            Ok(Some(QuadSurd::from_sqrt_rat(value)?.to_expr()))
        }
        _ => Ok(None),
    }
}

fn fold_pow_int(base: &Expr, exponent: &Int) -> Result<Option<Expr>, Unsupported> {
    if matches!(base, Expr::Int(value) if value.is_zero()) {
        return match exponent.signum() {
            0 => Err(Unsupported::OutOfScope("indeterminate_zero_pow_zero")),
            sign if sign < 0 => Err(Unsupported::OutOfScope("division_by_zero")),
            _ => Ok(Some(Expr::int(0))),
        };
    }
    let Some(surd) = QuadSurd::try_from_expr(base)? else {
        return Ok(None);
    };
    if exponent.is_negative() {
        let Some(magnitude) = bounded_u32(exponent.abs()) else {
            return Ok(None);
        };
        let powered = surd.checked_pow(magnitude)?;
        return Ok(Some(
            QuadSurd::from_rat(&Rat::one())
                .checked_div(&powered)?
                .to_expr(),
        ));
    }
    let Some(power) = bounded_u32(exponent.clone()) else {
        return Ok(None);
    };
    Ok(Some(surd.checked_pow(power)?.to_expr()))
}

fn fold_pow_rat(base: &Expr, exponent: &Rat) -> Result<Option<Expr>, Unsupported> {
    if exponent.is_integer() {
        return fold_pow_int(base, &exponent.numer());
    }
    let Some(value) = as_rat(base) else {
        return Ok(None);
    };
    if value.is_negative() {
        // Real-valued canonicalization leaves `(-a)^(p/q)` unsimplified.
        return Ok(None);
    }
    if value.is_zero() {
        return if exponent.is_positive() {
            Ok(Some(Expr::int(0)))
        } else {
            Err(Unsupported::OutOfScope("division_by_zero"))
        };
    }
    let Some(power) = exponent
        .numer()
        .to_i64()
        .and_then(|n| i32::try_from(n).ok())
    else {
        return Ok(None);
    };
    if exponent.denom() == Int::from_i64(2) {
        let root = QuadSurd::from_sqrt_rat(&value)?;
        let result = if power >= 0 {
            root.checked_pow(power.unsigned_abs())?
        } else {
            QuadSurd::from_rat(&Rat::one()).checked_div(&root.checked_pow(power.unsigned_abs())?)?
        };
        return Ok(Some(result.to_expr()));
    }
    let Some(degree) = exponent
        .denom()
        .to_i64()
        .and_then(|d| u32::try_from(d).ok())
        .filter(|&d| (3..=16).contains(&d))
    else {
        return Ok(None);
    };
    let Some(root) = exact_nth_root_rat(&value, degree)? else {
        return Ok(None);
    };
    let mag = power.unsigned_abs();
    if mag > 32 {
        return Ok(None);
    }
    let mut acc = Rat::one();
    for _ in 0..mag {
        acc = acc.checked_mul(&root).map_err(to_unsupported)?;
    }
    let final_rat = if power >= 0 {
        acc
    } else {
        acc.checked_recip().map_err(to_unsupported)?
    };
    Ok(Some(rat_to_expr(&final_rat)))
}

fn bounded_u32(value: Int) -> Option<u32> {
    value.to_i64().and_then(|n| u32::try_from(n).ok())
}
