//! Symbolic infinity classes that are independent of the numerical sampler.

use crate::ast::{DivergenceKind, Expr, MathConst, SymbolId};
use crate::num::Rat;

use super::calc_support::LimitParts;
use super::limit_infinity_class::InfinityClass;
use super::{diff, eval};

pub(crate) use super::limit_infinity_class::{
    classify_at_infinity, finite_rational_at_infinity, grows_at_infinity,
};
pub(crate) use super::limit_infinity_radical::{
    radical_conjugate_divergence, radical_conjugate_matches,
};

/// Maximum L'Hôpital depth at infinity.
const MAX_INF_DEPTH: usize = 4;

/// Certifies a divergence class for `body` at the limit point.
pub(crate) fn divergence_matches(
    body: &Expr,
    var: &SymbolId,
    point: &Expr,
    kind: DivergenceKind,
) -> bool {
    match classify_at_infinity(body, var, point) {
        Some(InfinityClass::Positive) => kind == DivergenceKind::PosInfinity,
        Some(InfinityClass::Negative) => kind == DivergenceKind::NegInfinity,
        Some(InfinityClass::Zero) | None => false,
    }
}

/// Evaluates `body` at a signed infinity as `0`, `+inf` or `-inf` when classifiable.
pub(crate) fn eval_at_infinity(body: &Expr, var: &SymbolId, point: &Expr) -> Option<Expr> {
    match classify_at_infinity(body, var, point)? {
        InfinityClass::Zero => Some(Expr::int(0)),
        InfinityClass::Positive => Some(Expr::infinity()),
        InfinityClass::Negative => Some(Expr::neg_infinity()),
    }
}

/// Certifies `body -> claimed` at a signed infinity.
pub(crate) fn value_matches(body: &Expr, var: &SymbolId, point: &Expr, claimed: &Expr) -> bool {
    if let Some(value) = finite_rational_at_infinity(body, var, point) {
        return eval::eval_diff_is_zero(claimed, &super::limit_infinity_radical::rat_expr(&value));
    }
    let Some(value) = eval_at_infinity(body, var, point) else {
        return false;
    };
    if value.is_pos_infinity() {
        claimed.is_pos_infinity()
    } else if value.is_neg_infinity() {
        claimed.is_neg_infinity()
    } else {
        eval::eval_diff_is_zero(claimed, &value)
    }
}

/// Certifies `exp(a*x + b) -> +inf` (or `-inf` for `a < 0`).
pub(crate) fn exponential_divergence(parts: &LimitParts, kind: DivergenceKind) -> bool {
    if divergence_matches(&parts.body, &parts.var, &parts.point, kind) {
        return true;
    }
    if kind != DivergenceKind::PosInfinity {
        return false;
    }
    let Expr::Pow(base, exponent) = &parts.body else {
        return false;
    };
    if !matches!(base.as_ref(), Expr::Const(MathConst::E)) {
        return false;
    }
    let Some(slope) = linear_slope(exponent, &parts.var) else {
        return false;
    };
    (parts.point.is_pos_infinity() && slope.is_positive())
        || (parts.point.is_neg_infinity() && slope.is_negative())
}

/// Retries L'Hôpital on an `inf/inf` quotient at infinity.
pub(crate) fn lhopital_at_infinity(
    body: &Expr,
    var: &SymbolId,
    point: &Expr,
    claimed: &Expr,
) -> bool {
    lhopital_inf(body, var, point, claimed, 0)
}

fn lhopital_inf(body: &Expr, var: &SymbolId, point: &Expr, claimed: &Expr, depth: usize) -> bool {
    if depth >= MAX_INF_DEPTH {
        return false;
    }
    if value_matches(body, var, point, claimed) {
        return true;
    }
    let Some((num, den)) = split_quotient(body) else {
        return false;
    };
    if !grows_at_infinity(&num, var, point) || !grows_at_infinity(&den, var, point) {
        return false;
    }
    let (Ok(top), Ok(bottom)) = (
        diff::differentiate(&num, var),
        diff::differentiate(&den, var),
    ) else {
        return false;
    };
    let quotient = Expr::mul(vec![top, Expr::pow(bottom, Expr::int(-1))]);
    lhopital_inf(&quotient, var, point, claimed, depth + 1)
}

/// Splits a multiplicative expression into `(numerator, denominator)` with positive powers.
pub(crate) fn split_quotient(expr: &Expr) -> Option<(Expr, Expr)> {
    let Expr::Mul(items) = expr else {
        if let Some(positive) = positive_power_of(expr) {
            return Some((Expr::int(1), positive));
        }
        return Some((expr.clone(), Expr::int(1)));
    };
    let (mut top, mut bottom) = (Vec::new(), Vec::new());
    for item in items {
        if let Some(positive) = positive_power_of(item) {
            bottom.push(positive);
        } else {
            top.push(item.clone());
        }
    }
    let top = if top.is_empty() {
        Expr::int(1)
    } else {
        Expr::mul(top)
    };
    let bottom = if bottom.is_empty() {
        Expr::int(1)
    } else {
        Expr::mul(bottom)
    };
    Some((top, bottom))
}

fn positive_power_of(expr: &Expr) -> Option<Expr> {
    let Expr::Pow(base, exponent) = expr else {
        return None;
    };
    let positive = negative_power(exponent)?;
    Some(Expr::pow(base.as_ref().clone(), positive))
}

fn negative_power(exponent: &Expr) -> Option<Expr> {
    match exponent {
        Expr::Int(value) => value.to_i64().filter(|n| *n < 0).map(|n| Expr::int(-n)),
        Expr::Rat(value) if value.is_negative() => Some(Expr::Rat(value.neg_val())),
        Expr::Mul(items) => {
            let mut items = items.clone();
            let position = items.iter().position(is_negative_const)?;
            items[position] = flip_sign(&items[position])?;
            Some(Expr::mul(items))
        }
        _ => None,
    }
}

fn is_negative_const(expr: &Expr) -> bool {
    match expr {
        Expr::Int(value) => value.is_negative(),
        Expr::Rat(value) => value.is_negative(),
        _ => false,
    }
}

fn flip_sign(expr: &Expr) -> Option<Expr> {
    match expr {
        Expr::Int(value) => value.to_i64().filter(|n| *n < 0).map(|n| Expr::int(-n)),
        Expr::Rat(value) if value.is_negative() => Some(Expr::Rat(value.neg_val())),
        _ => None,
    }
}

fn linear_slope(expr: &Expr, var: &SymbolId) -> Option<Rat> {
    let constant = |item: &Expr| match item {
        Expr::Int(value) => Some(Rat::from_int(value.clone())),
        Expr::Rat(value) => Some(value.clone()),
        _ => None,
    };
    match expr {
        Expr::Symbol(name) if name == var => Some(Rat::one()),
        Expr::Int(_) | Expr::Rat(_) => Some(Rat::zero()),
        Expr::Add(items) => items.iter().try_fold(Rat::zero(), |sum, item| {
            sum.checked_add(&linear_slope(item, var)?).ok()
        }),
        Expr::Mul(items) => {
            let (mut slope, mut seen) = (Rat::one(), false);
            for item in items {
                if item.free_symbols().contains(var) {
                    if seen {
                        return None;
                    }
                    seen = true;
                    slope = slope.checked_mul(&linear_slope(item, var)?).ok()?;
                } else {
                    slope = slope.checked_mul(&constant(item)?).ok()?;
                }
            }
            Some(if seen { slope } else { Rat::zero() })
        }
        _ => None,
    }
}
