//! Exact integer roots of constant radicands.

use crate::ast::{Expr, FuncKind};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;

/// Simplifies constant non-negative `sqrt(q)` subexpressions into canonical
/// `a * sqrt(d)` surds while leaving symbolic and negative radicands untouched.
pub(crate) fn normalize_const_sqrts(expr: &Expr) -> Expr {
    match expr {
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => {
            if let Some(value) = const_nonneg_rat(&args[0])
                && let Ok(surd) = QuadSurd::from_sqrt_rat(&value)
            {
                return surd.to_expr();
            }
            Expr::func(FuncKind::Sqrt, vec![normalize_const_sqrts(&args[0])])
        }
        Expr::Add(items) => Expr::add(items.iter().map(normalize_const_sqrts).collect()),
        Expr::Mul(items) => Expr::mul(items.iter().map(normalize_const_sqrts).collect()),
        Expr::Pow(base, exp) => Expr::pow(normalize_const_sqrts(base), normalize_const_sqrts(exp)),
        Expr::Func(kind, args) => {
            Expr::func(*kind, args.iter().map(normalize_const_sqrts).collect())
        }
        other => other.clone(),
    }
}

fn const_nonneg_rat(expr: &Expr) -> Option<Rat> {
    let val = match expr {
        Expr::Int(v) => Rat::from_int(v.clone()),
        Expr::Rat(v) => v.clone(),
        _ => {
            let surd = QuadSurd::try_from_expr(expr).ok().flatten()?;
            if !surd.b().is_zero() {
                return None;
            }
            surd.a().clone()
        }
    };
    (!val.is_negative()).then_some(val)
}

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

/// Reduces `(u^n)^(1/n)` to `u` (odd `n`) or `|u|` (even `n`), and `u^0 -> 1`
/// when `u` is a provably nonzero real constant.
pub(crate) fn power_root_or_zero_reduction(base: &Expr, exponent: &Expr) -> Option<Expr> {
    if let Some(exp_rat) = literal_rat(exponent) {
        if exp_rat.is_zero() && super::domain_filter_log_ext::is_interval_nonzero(base) {
            return Some(Expr::int(1));
        }
        if exp_rat.numer().is_one()
            && let Some(deg) = exp_rat.denom().to_i64().filter(|&d| d >= 2)
            && let Expr::Pow(inner, inner_exp) = base
            && as_i64(inner_exp) == Some(deg)
            && !contains_imaginary(inner)
        {
            return Some(if deg % 2 == 0 {
                Expr::func(FuncKind::Abs, vec![inner.as_ref().clone()])
            } else {
                inner.as_ref().clone()
            });
        }
    }
    None
}

fn literal_rat(expr: &Expr) -> Option<crate::num::Rat> {
    match expr {
        Expr::Int(v) => Some(crate::num::Rat::from_int(v.clone())),
        Expr::Rat(r) => Some(r.clone()),
        Expr::Pow(base, exp) if as_i64(exp) == Some(-1) => match base.as_ref() {
            Expr::Int(d) if !d.is_zero() => {
                crate::num::Rat::new(crate::num::Int::one(), d.clone()).ok()
            }
            _ => None,
        },
        Expr::Mul(items) if items.len() == 2 => {
            let a = literal_rat(&items[0])?;
            let b = literal_rat(&items[1])?;
            a.checked_mul(&b).ok()
        }
        _ => None,
    }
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
