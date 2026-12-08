//! Truncated formal Taylor series around a finite point.

use crate::ast::{Expr, FuncKind, MathConst, SymbolId};
use crate::canon::canon;
use crate::canon::eval::as_rat;
use crate::num::Rat;

use super::taylor_series::Series;

/// Largest order retained by the formal series engine.
pub(crate) const MAX_TAYLOR_ORDER: usize = 8;

fn exp_series(count: usize) -> Option<Series> {
    let mut series = Series::zero(count);
    let mut factorial = Rat::one();
    for (index, slot) in series.coeffs.iter_mut().enumerate() {
        if index > 0 {
            factorial = factorial.checked_mul(&Rat::from_i64(index as i64)).ok()?;
        }
        *slot = factorial.checked_recip().ok()?;
    }
    Some(series)
}

fn sin_series(count: usize) -> Option<Series> {
    let mut series = Series::zero(count);
    let mut factorial = Rat::one();
    for (index, slot) in series.coeffs.iter_mut().enumerate() {
        if index > 0 {
            factorial = factorial.checked_mul(&Rat::from_i64(index as i64)).ok()?;
        }
        if index % 2 == 1 {
            let mut value = factorial.checked_recip().ok()?;
            if index % 4 == 3 {
                value = value.neg_val();
            }
            *slot = value;
        }
    }
    Some(series)
}

fn cos_series(count: usize) -> Option<Series> {
    let mut series = Series::zero(count);
    let mut factorial = Rat::one();
    for (index, slot) in series.coeffs.iter_mut().enumerate() {
        if index > 0 {
            factorial = factorial.checked_mul(&Rat::from_i64(index as i64)).ok()?;
        }
        if index % 2 == 0 {
            let mut value = factorial.checked_recip().ok()?;
            if index % 4 == 2 {
                value = value.neg_val();
            }
            *slot = value;
        }
    }
    Some(series)
}

fn sinh_series(count: usize) -> Option<Series> {
    let mut series = Series::zero(count);
    let mut factorial = Rat::one();
    for (index, slot) in series.coeffs.iter_mut().enumerate() {
        if index > 0 {
            factorial = factorial.checked_mul(&Rat::from_i64(index as i64)).ok()?;
        }
        if index % 2 == 1 {
            *slot = factorial.checked_recip().ok()?;
        }
    }
    Some(series)
}

fn cosh_series(count: usize) -> Option<Series> {
    let mut series = Series::zero(count);
    let mut factorial = Rat::one();
    for (index, slot) in series.coeffs.iter_mut().enumerate() {
        if index > 0 {
            factorial = factorial.checked_mul(&Rat::from_i64(index as i64)).ok()?;
        }
        if index % 2 == 0 {
            *slot = factorial.checked_recip().ok()?;
        }
    }
    Some(series)
}

fn ln_series(count: usize) -> Option<Series> {
    let mut series = Series::zero(count);
    for (index, slot) in series.coeffs.iter_mut().enumerate().skip(1) {
        let mut value = Rat::from_i64(index as i64).checked_recip().ok()?;
        if index % 2 == 0 {
            value = value.neg_val();
        }
        *slot = value;
    }
    Some(series)
}

fn atan_series(count: usize) -> Option<Series> {
    let mut series = Series::zero(count);
    for (index, slot) in series.coeffs.iter_mut().enumerate().skip(1) {
        if index % 2 == 1 {
            let mut value = Rat::from_i64(index as i64).checked_recip().ok()?;
            if index % 4 == 3 {
                value = value.neg_val();
            }
            *slot = value;
        }
    }
    Some(series)
}

fn sqrt_one_series(count: usize) -> Option<Series> {
    let mut series = Series::zero(count);
    series.coeffs[0] = Rat::one();
    for index in 1..count {
        let previous = series.coeffs[index - 1].clone();
        let factor = Rat::from_i64(3 - 2 * index as i64)
            .checked_div(&Rat::from_i64(2))
            .ok()?;
        series.coeffs[index] = previous
            .checked_mul(&factor)
            .and_then(|value| value.checked_div(&Rat::from_i64(index as i64)))
            .ok()?;
    }
    Some(series)
}

fn sqrt_series(inner: &Series, count: usize) -> Option<Series> {
    let constant = inner.coeff(0);
    if constant.is_negative() || constant.is_zero() {
        return None;
    }
    let root = constant.checked_exact_sqrt().ok()??;
    let inverse = constant.checked_recip().ok()?;
    let rest = inner
        .sub(&Series::constant(constant, count))?
        .scale(&inverse)?;
    let series = sqrt_one_series(count)?.compose(&rest)?.scale(&root)?;
    Some(series)
}

fn rat_expr(value: &Rat) -> Expr {
    if value.is_integer() {
        Expr::Int(value.numer())
    } else {
        Expr::Rat(value.clone())
    }
}

pub(crate) fn series_of(expr: &Expr, var: &SymbolId, x0: &Rat, order: usize) -> Option<Series> {
    let count = order + 1;
    match expr {
        Expr::Int(value) => Some(Series::constant(Rat::from_int(value.clone()), count)),
        Expr::Rat(value) => Some(Series::constant(value.clone(), count)),
        Expr::Symbol(name) if name == var => {
            let mut series = Series::zero(count);
            series.coeffs[0] = x0.clone();
            if count > 1 {
                series.coeffs[1] = Rat::one();
            }
            Some(series)
        }
        Expr::Add(items) => items.iter().try_fold(Series::zero(count), |total, item| {
            total.add(&series_of(item, var, x0, order)?)
        }),
        Expr::Mul(items) => items
            .iter()
            .try_fold(Series::constant(Rat::one(), count), |total, item| {
                total.mul(&series_of(item, var, x0, order)?)
            }),
        Expr::Pow(base, exponent) => power_series(base, exponent, var, x0, order),
        Expr::Func(kind, args) => func_series(*kind, args, var, x0, order),
        _ => None,
    }
}

fn power_series(
    base: &Expr,
    exponent: &Expr,
    var: &SymbolId,
    x0: &Rat,
    order: usize,
) -> Option<Series> {
    let count = order + 1;
    if let Expr::Pow(inner, inner_power) = base
        && let (Some(outer), Some(inner_power)) = (as_rat(exponent), as_rat(inner_power))
        && outer.is_integer()
        && inner_power.is_integer()
    {
        let combined = outer.checked_mul(&inner_power).ok()?;
        return power_series(inner, &rat_expr(&combined), var, x0, order);
    }
    if matches!(base, Expr::Const(MathConst::E)) {
        let inner = series_of(exponent, var, x0, order)?;
        if !inner.coeff(0).is_zero() {
            return None;
        }
        return exp_series(count)?.compose(&inner);
    }
    let power = as_rat(exponent)?;
    if !power.is_integer() {
        if power == Rat::new(crate::num::Int::one(), crate::num::Int::from_i64(2)).ok()? {
            return sqrt_series(&series_of(base, var, x0, order)?, count);
        }
        return None;
    }
    let value = power.numer().to_i64()?;
    let expanded = series_of(base, var, x0, order)?;
    if value >= 0 {
        expanded.pow_int(u32::try_from(value).ok()?)
    } else {
        expanded
            .pow_int(u32::try_from(value.unsigned_abs()).ok()?)?
            .recip()
    }
}

fn func_series(
    kind: FuncKind,
    args: &[Expr],
    var: &SymbolId,
    x0: &Rat,
    order: usize,
) -> Option<Series> {
    let argument = args.first()?;
    let inner = series_of(argument, var, x0, order)?;
    let count = order + 1;
    match kind {
        FuncKind::Sin => sin_series(count)?.compose(&zero_constant(&inner)?),
        FuncKind::Cos => cos_series(count)?.compose(&zero_constant(&inner)?),
        FuncKind::Sinh => sinh_series(count)?.compose(&zero_constant(&inner)?),
        FuncKind::Cosh => cosh_series(count)?.compose(&zero_constant(&inner)?),
        FuncKind::Tan => {
            let zero = zero_constant(&inner)?;
            sin_series(count)?
                .compose(&zero)?
                .div(&cos_series(count)?.compose(&zero)?)
        }
        FuncKind::Ln => {
            if !inner.coeff(0).is_one() {
                return None;
            }
            ln_series(count)?.compose(&inner.sub(&Series::constant(Rat::one(), count))?)
        }
        FuncKind::Sqrt => sqrt_series(&inner, count),
        FuncKind::Atan => atan_series(count)?.compose(&zero_constant(&inner)?),
        _ => None,
    }
}

fn zero_constant(inner: &Series) -> Option<Series> {
    if !inner.coeff(0).is_zero() {
        return None;
    }
    Some(inner.clone())
}

/// Returns the symbolic Taylor coefficients `c_k = f^(k)(x0) / k!` for `k <= order`.
pub(crate) fn series_at(expr: &Expr, var: &SymbolId, x0: &Rat, order: usize) -> Option<Vec<Expr>> {
    let x0_expr = rat_expr(x0);
    let mut current = expr.clone();
    let mut factorial = Rat::one();
    let mut coefficients = Vec::with_capacity(order + 1);
    for k in 0..=order {
        let value = canon(&super::limits_helpers::substitute(&current, var, &x0_expr)).ok()?;
        let reciprocal = factorial.checked_recip().ok()?;
        let coefficient = if reciprocal.is_one() {
            value
        } else {
            canon(&Expr::mul(vec![value, rat_expr(&reciprocal)])).ok()?
        };
        coefficients.push(coefficient);
        if k == order {
            break;
        }
        current = canon(&super::deriv_rules::differentiate(&current, var).ok()?.0).ok()?;
        factorial = factorial
            .checked_mul(&Rat::from_i64(i64::try_from(k + 1).ok()?))
            .ok()?;
    }
    Some(coefficients)
}

/// Returns the exact constant value of a variable-free expression.
pub(crate) fn constant_value(expr: &Expr) -> Option<Rat> {
    if !expr.free_symbols().is_empty() {
        return None;
    }
    let series = series_of(expr, &SymbolId::new("__const_x"), &Rat::zero(), 0)?;
    Some(series.coeff(0))
}
