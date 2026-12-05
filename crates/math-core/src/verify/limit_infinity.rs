//! Symbolic infinity classes that are independent of the numerical sampler.

use crate::ast::{DivergenceKind, Expr, SymbolId};
use crate::num::Rat;

use super::calc_support::LimitParts;

/// Certifies `exp(a*x + b) -> +inf` at `+inf` (for `a > 0`) or `-inf` (for `a < 0`).
pub(crate) fn exponential_divergence(parts: &LimitParts, kind: DivergenceKind) -> bool {
    if kind != DivergenceKind::PosInfinity {
        return false;
    }
    let Expr::Pow(base, exponent) = &parts.body else {
        return false;
    };
    if !matches!(base.as_ref(), Expr::Const(crate::ast::MathConst::E)) {
        return false;
    }
    let Some(slope) = linear_slope(exponent, &parts.var) else {
        return false;
    };
    (parts.point.is_pos_infinity() && slope.is_positive())
        || (parts.point.is_neg_infinity() && slope.is_negative())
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
