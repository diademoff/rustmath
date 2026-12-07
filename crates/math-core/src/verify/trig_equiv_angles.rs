//! Independent special-angle table for `verify::trig_equiv` and `domain_check_m3`.
//!
//! Strictly separates circular angles (`sin`, `cos` on rational multiples of
//! `pi`) from hyperbolic functions (`sinh(0) = 0`, `cosh(0) = 1` ONLY). Never
//! calls the canonicalizer.

use crate::ast::{Expr, FuncKind, MathConst, SymbolId};
use crate::num::{Int, Rat};

use super::eval;

/// Evaluates exact `sin`/`cos` on the `pi/12` grid (mod `2*pi`) and `sinh(0)`/`cosh(0)`.
pub(super) fn special_value(kind: FuncKind, argument: &Expr) -> Option<Expr> {
    if is_zero(argument) {
        return match kind {
            FuncKind::Sin | FuncKind::Sinh => Some(Expr::int(0)),
            FuncKind::Cos | FuncKind::Cosh => Some(Expr::int(1)),
            _ => None,
        };
    }
    if !matches!(kind, FuncKind::Sin | FuncKind::Cos) {
        return None;
    }
    let multiple = pi_multiple(argument)?;
    let reduced = reduce_mod_two(&multiple)?;
    let (quad_angle, sign) = fold_to_first_quadrant(kind, &reduced)?;
    let value = first_quadrant_value(kind, &quad_angle)?;
    Some(if sign < 0 { negate(value) } else { value })
}

/// Returns true when a closed trig/hyperbolic call hits an exact pole.
pub(crate) fn is_closed_pole(kind: FuncKind, argument: &Expr) -> bool {
    match kind {
        FuncKind::Tan | FuncKind::Sec => {
            special_value(FuncKind::Cos, argument).is_some_and(|v| is_zero(&v))
        }
        FuncKind::Cot | FuncKind::Csc => {
            special_value(FuncKind::Sin, argument).is_some_and(|v| is_zero(&v))
        }
        FuncKind::Coth | FuncKind::Csch => is_zero(argument),
        _ => false,
    }
}

fn reduce_mod_two(value: &Rat) -> Option<Rat> {
    let period = value.denom().checked_mul(&Int::from_u64(2)).ok()?;
    let remainder = value.numer().checked_rem_euclid(&period).ok()?;
    Rat::new(remainder, value.denom()).ok()
}

fn fold_to_first_quadrant(kind: FuncKind, r: &Rat) -> Option<(Rat, i8)> {
    let one = Rat::one();
    let half = ratio(1, 2)?;
    let (in_pi, sign_half) = if *r >= one {
        (r.checked_sub(&one).ok()?, -1i8)
    } else {
        (r.clone(), 1i8)
    };
    if in_pi <= half {
        return Some((in_pi, sign_half));
    }
    let reflected = one.checked_sub(&in_pi).ok()?;
    let sign_quad = if kind == FuncKind::Cos { -1 } else { 1 };
    Some((reflected, sign_half * sign_quad))
}

fn first_quadrant_value(kind: FuncKind, angle: &Rat) -> Option<Expr> {
    let eq = |num, den| ratio(num, den).is_some_and(|v| v == *angle);
    let sine = kind == FuncKind::Sin;
    if angle.is_zero() {
        return Some(Expr::int(if sine { 0 } else { 1 }));
    }
    if eq(1, 6) {
        return Some(if sine { Expr::rat(1, 2) } else { sqrt_over(3) });
    }
    if eq(1, 4) {
        return Some(sqrt_over(2));
    }
    if eq(1, 3) {
        return Some(if sine { sqrt_over(3) } else { Expr::rat(1, 2) });
    }
    eq(1, 2).then(|| Expr::int(if sine { 1 } else { 0 }))
}

fn pi_multiple(expr: &Expr) -> Option<Rat> {
    if matches!(expr, Expr::Const(MathConst::Pi)) {
        return Some(Rat::one());
    }
    let Expr::Mul(items) = expr else {
        return None;
    };
    let mut coefficient = Rat::one();
    let mut seen = false;
    for item in items {
        if matches!(item, Expr::Const(MathConst::Pi)) {
            if seen {
                return None;
            }
            seen = true;
            continue;
        }
        let value = eval::constant_value(item)?;
        if !value.b().is_zero() {
            return None;
        }
        coefficient = coefficient.checked_mul(value.a()).ok()?;
    }
    seen.then_some(coefficient)
}

fn ratio(num: i64, den: i64) -> Option<Rat> {
    Rat::new(Int::from_i64(num), Int::from_i64(den)).ok()
}

fn is_zero(expr: &Expr) -> bool {
    eval::constant_value(expr).is_some_and(|value| value.is_zero())
}

fn sqrt_over(radicand: i64) -> Expr {
    Expr::mul(vec![
        Expr::rat(1, 2),
        Expr::func(FuncKind::Sqrt, vec![Expr::int(radicand)]),
    ])
}

fn negate(expr: Expr) -> Expr {
    if is_zero(&expr) {
        return Expr::int(0);
    }
    Expr::mul(vec![Expr::int(-1), expr])
}

pub(super) fn atom(tag: &str, argument: &Expr) -> SymbolId {
    let key = normalize_key(argument, 0);
    SymbolId::new(format!("{tag}\u{1}{key:?}"))
}

/// Pure local AST key normalizer inside `verify` (folds exact constants and
/// sorts commutative `Add`/`Mul` arguments so structurally equivalent atoms align).
fn normalize_key(expr: &Expr, depth: usize) -> Expr {
    if depth > 32 {
        return expr.clone();
    }
    if expr.free_symbols().is_empty()
        && let Some(val) = eval::constant_value(expr)
    {
        return val.to_expr();
    }
    let next = depth + 1;
    match expr {
        Expr::Add(items) => {
            let mut flat = Vec::with_capacity(items.len());
            for item in items {
                match normalize_key(item, next) {
                    Expr::Add(inner) => flat.extend(inner),
                    other => flat.push(other),
                }
            }
            add_expr(flat)
        }
        Expr::Mul(items) => {
            let mut flat = Vec::with_capacity(items.len());
            for item in items {
                match normalize_key(item, next) {
                    Expr::Mul(inner) => flat.extend(inner),
                    other => flat.push(other),
                }
            }
            mul_expr(flat)
        }
        Expr::Pow(base, exp) => Expr::pow(normalize_key(base, next), normalize_key(exp, next)),
        Expr::Func(kind, args) => {
            Expr::func(*kind, args.iter().map(|a| normalize_key(a, next)).collect())
        }
        other => other.clone(),
    }
}

pub(super) fn integer(expr: &Expr) -> Option<i64> {
    let value = eval::constant_value(expr)?;
    let rational = value.b().is_zero().then(|| value.a().clone())?;
    rational
        .is_integer()
        .then(|| rational.numer().to_i64())
        .flatten()
}

pub(super) fn is_zero_const(expr: &Expr) -> bool {
    is_zero(expr)
}

pub(super) fn e_argument(expr: &Expr) -> Option<Expr> {
    match expr {
        Expr::Const(MathConst::E) => Some(Expr::int(1)),
        Expr::Pow(base, exponent) if matches!(**base, Expr::Const(MathConst::E)) => {
            Some((**exponent).clone())
        }
        _ => None,
    }
}

pub(super) fn negated(expr: &Expr) -> Option<Expr> {
    let Expr::Mul(items) = expr else {
        return None;
    };
    let (first, rest) = items.split_first()?;
    let positive = match first {
        Expr::Int(value) if value.is_negative() => Expr::Int(value.neg_val()),
        Expr::Rat(value) if value.is_negative() => Expr::Rat(value.neg_val()),
        _ => return None,
    };
    Some(mul_expr(
        std::iter::once(positive)
            .chain(rest.iter().cloned())
            .collect(),
    ))
}

pub(super) fn add_expr(items: Vec<Expr>) -> Expr {
    let mut kept: Vec<Expr> = items.into_iter().filter(|item| !is_zero(item)).collect();
    match kept.len() {
        0 => Expr::int(0),
        1 => kept.remove(0),
        _ => {
            kept.sort();
            Expr::add(kept)
        }
    }
}

pub(super) fn mul_expr(items: Vec<Expr>) -> Expr {
    if items.iter().any(is_zero) {
        return Expr::int(0);
    }
    let mut kept: Vec<Expr> = items.into_iter().filter(|item| !is_one(item)).collect();
    match kept.len() {
        0 => Expr::int(1),
        1 => kept.remove(0),
        _ => {
            kept.sort();
            Expr::mul(kept)
        }
    }
}

fn is_one(expr: &Expr) -> bool {
    super::exact_eval::as_rat(expr).is_some_and(|value| value.is_one())
}

/// Extracts `u` from a doubled argument `2*u` (or `u*2`).
pub(super) fn doubled(argument: &Expr) -> Option<Expr> {
    let Expr::Mul(items) = argument else {
        return None;
    };
    let mut rest: Vec<Expr> = items
        .iter()
        .filter(|item| !matches!(integer(item), Some(2)))
        .cloned()
        .collect();
    (rest.len() + 1 == items.len() && rest.len() == 1).then(|| rest.remove(0))
}
