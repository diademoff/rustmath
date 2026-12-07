//! Exact integer roots of constant radicands.

use crate::ast::Expr;
use crate::canon::surd::QuadSurd;

/// Reduces `root(degree, radicand)` when the radicand has an exact integer root.
pub(crate) fn root_reduction(args: &[Expr]) -> Option<Expr> {
    let [degree, radicand] = args else {
        return None;
    };
    let degree = u32::try_from(as_i64(degree)?).ok()?;
    if let Expr::Pow(base, exponent) = radicand
        && degree > 1
        && !degree.is_multiple_of(2)
        && as_i64(exponent) == Some(i64::from(degree))
        && !contains_imaginary(base)
    {
        return Some(base.as_ref().clone());
    }
    let value = radicand_value(radicand)?;
    exact_i64_root(value, degree).map(Expr::int)
}

fn contains_imaginary(expr: &Expr) -> bool {
    matches!(expr, Expr::Const(crate::ast::MathConst::I)) || expr.any_child(contains_imaginary)
}

fn as_i64(expr: &Expr) -> Option<i64> {
    match expr {
        Expr::Int(value) => value.to_i64(),
        _ => None,
    }
}

fn radicand_value(expr: &Expr) -> Option<i64> {
    if let Some(value) = as_i64(expr) {
        return Some(value);
    }
    let value = QuadSurd::try_from_expr(expr).ok().flatten()?;
    if !value.b().is_zero() || !value.a().is_integer() {
        return None;
    }
    value.a().numer().to_i64()
}

fn exact_i64_root(value: i64, degree: u32) -> Option<i64> {
    if degree == 0 || (value < 0 && degree.is_multiple_of(2)) {
        return None;
    }
    let magnitude = integer_nth_root(value.unsigned_abs(), degree)?;
    let root = i64::try_from(magnitude).ok()?;
    Some(if value < 0 { -root } else { root })
}

fn integer_nth_root(value: u64, degree: u32) -> Option<u64> {
    if degree == 0 {
        return None;
    }
    if degree == 1 || value <= 1 {
        return Some(value);
    }
    let (mut low, mut high) = (1u64, value);
    while low <= high {
        let mid = low + (high - low) / 2;
        match mid.checked_pow(degree) {
            Some(power) if power == value => return Some(mid),
            Some(power) if power < value => low = mid + 1,
            _ => high = mid.checked_sub(1)?,
        }
    }
    None
}
