//! Domain-preserving normalization of M3 calculus nodes and `±∞` arithmetic.

use crate::ast::{Expr, MathConst, Unsupported};
use crate::num::Rat;

use super::eval::{as_rat, to_unsupported};
use super::normalize::{canon_at, expand_expr};
use super::normalize_collect::{collect_product, collect_sum};

type BoundPair = (Box<Expr>, Box<Expr>);

pub(super) fn canon(expr: &Expr, depth: usize) -> Result<Expr, Unsupported> {
    match expr {
        Expr::Deriv { body, var, order } => Ok(Expr::Deriv {
            body: Box::new(canon_at(body, depth)?),
            var: var.clone(),
            order: *order,
        }),
        Expr::Limit {
            body,
            var,
            point,
            dir,
        } => Ok(Expr::Limit {
            body: Box::new(canon_at(body, depth)?),
            var: var.clone(),
            point: Box::new(canon_at(point, depth)?),
            dir: *dir,
        }),
        Expr::Integral { body, var, bounds } => Ok(Expr::Integral {
            body: Box::new(canon_at(body, depth)?),
            var: var.clone(),
            bounds: canon_bounds(bounds, depth)?,
        }),
        Expr::EvalBar {
            body,
            var,
            lower,
            upper,
        } => Ok(Expr::EvalBar {
            body: Box::new(canon_at(body, depth)?),
            var: var.clone(),
            lower: Box::new(canon_at(lower, depth)?),
            upper: Box::new(canon_at(upper, depth)?),
        }),
        _ => Ok(expr.clone()),
    }
}

pub(super) fn expand(expr: &Expr, depth: usize) -> Result<Expr, Unsupported> {
    match expr {
        Expr::Deriv { body, var, order } => Ok(Expr::Deriv {
            body: Box::new(expand_expr(body, depth)?),
            var: var.clone(),
            order: *order,
        }),
        Expr::Limit {
            body,
            var,
            point,
            dir,
        } => Ok(Expr::Limit {
            body: Box::new(expand_expr(body, depth)?),
            var: var.clone(),
            point: Box::new(expand_expr(point, depth)?),
            dir: *dir,
        }),
        Expr::Integral { body, var, bounds } => Ok(Expr::Integral {
            body: Box::new(expand_expr(body, depth)?),
            var: var.clone(),
            bounds: expand_bounds(bounds, depth)?,
        }),
        Expr::EvalBar {
            body,
            var,
            lower,
            upper,
        } => Ok(Expr::EvalBar {
            body: Box::new(expand_expr(body, depth)?),
            var: var.clone(),
            lower: Box::new(expand_expr(lower, depth)?),
            upper: Box::new(expand_expr(upper, depth)?),
        }),
        _ => Ok(expr.clone()),
    }
}

fn canon_bounds(
    bounds: &Option<BoundPair>,
    depth: usize,
) -> Result<Option<BoundPair>, Unsupported> {
    match bounds {
        Some((lower, upper)) => Ok(Some((
            Box::new(canon_at(lower, depth)?),
            Box::new(canon_at(upper, depth)?),
        ))),
        None => Ok(None),
    }
}

fn expand_bounds(
    bounds: &Option<BoundPair>,
    depth: usize,
) -> Result<Option<BoundPair>, Unsupported> {
    match bounds {
        Some((lower, upper)) => Ok(Some((
            Box::new(expand_expr(lower, depth)?),
            Box::new(expand_expr(upper, depth)?),
        ))),
        None => Ok(None),
    }
}

/// Canonicalizes sums containing `±∞`, rejecting `∞ - ∞`.
pub(super) fn canon_add_infinity(flat: &[Expr], depth: usize) -> Result<Option<Expr>, Unsupported> {
    let (mut has_pos, mut has_neg) = (false, false);
    let mut finite = Vec::new();
    for term in flat {
        if term.is_pos_infinity() {
            has_pos = true;
        } else if term.is_neg_infinity() {
            has_neg = true;
        } else {
            finite.push(term.clone());
        }
    }
    if !has_pos && !has_neg {
        return Ok(None);
    }
    if has_pos && has_neg {
        return Err(Unsupported::OutOfScope("indeterminate_infinity"));
    }
    let inf = if has_pos {
        Expr::infinity()
    } else {
        Expr::neg_infinity()
    };
    if finite.iter().all(is_finite_const) {
        return Ok(Some(inf));
    }
    let mut terms = match canon_at(&Expr::add(finite), depth)? {
        Expr::Add(items) => items,
        Expr::Int(value) if value.is_zero() => Vec::new(),
        other => vec![other],
    };
    terms.push(inf);
    terms.sort();
    Ok(Some(collect_sum(terms)))
}

/// Canonicalizes products containing `±∞`, rejecting `0 * ∞`.
pub(super) fn canon_mul_infinity(flat: &[Expr], depth: usize) -> Result<Option<Expr>, Unsupported> {
    if !flat.iter().any(Expr::is_pos_infinity) {
        return Ok(None);
    }
    let mut coeff = Rat::one();
    let mut others = Vec::new();
    for factor in flat {
        if factor.is_pos_infinity() {
            continue;
        }
        if let Some(value) = as_rat(factor) {
            if value.is_zero() {
                return Err(Unsupported::OutOfScope("indeterminate_infinity"));
            }
            coeff = coeff.checked_mul(&value).map_err(to_unsupported)?;
        } else {
            others.push(factor.clone());
        }
    }
    let sign_inf = if coeff.is_negative() {
        Expr::neg_infinity()
    } else {
        Expr::infinity()
    };
    if others.is_empty() {
        return Ok(Some(sign_inf));
    }
    let mut factors = match canon_at(&Expr::mul(others), depth)? {
        Expr::Mul(items) => items,
        Expr::Int(value) if value.is_zero() => {
            return Err(Unsupported::OutOfScope("indeterminate_infinity"));
        }
        Expr::Int(value) if value.is_one() => Vec::new(),
        other => vec![other],
    };
    if coeff.is_negative() {
        factors.push(Expr::int(-1));
    }
    factors.push(Expr::infinity());
    factors.sort();
    Ok(Some(collect_product(factors)))
}

/// Canonicalizes powers involving `±∞`, rejecting `∞^0` and `(±1)^∞`.
pub(super) fn canon_pow_infinity(
    base: &Expr,
    exponent: &Expr,
) -> Result<Option<Expr>, Unsupported> {
    if base.is_pos_infinity() || base.is_neg_infinity() {
        return pow_inf_base(base.is_neg_infinity(), exponent);
    }
    if exponent.is_pos_infinity() || exponent.is_neg_infinity() {
        return pow_inf_exp(base, exponent.is_neg_infinity());
    }
    Ok(None)
}

fn pow_inf_base(neg_base: bool, exponent: &Expr) -> Result<Option<Expr>, Unsupported> {
    if let Some(power) = as_rat(exponent) {
        if power.is_zero() {
            return Err(Unsupported::OutOfScope("indeterminate_infinity"));
        }
        if power.is_negative() {
            return Ok(Some(Expr::int(0)));
        }
        if !neg_base {
            return Ok(Some(Expr::infinity()));
        }
        if power.is_integer()
            && let Some(n) = power.numer().to_i64()
        {
            return Ok(Some(if n % 2 == 0 {
                Expr::infinity()
            } else {
                Expr::neg_infinity()
            }));
        }
    }
    if !neg_base && exponent.is_pos_infinity() {
        return Ok(Some(Expr::infinity()));
    }
    if exponent.is_neg_infinity() {
        return Ok(Some(Expr::int(0)));
    }
    Ok(None)
}

fn pow_inf_exp(base: &Expr, neg_exp: bool) -> Result<Option<Expr>, Unsupported> {
    if let Some(value) = as_rat(base) {
        if value.is_one() || value == Rat::from_i64(-1) {
            return Err(Unsupported::OutOfScope("indeterminate_infinity"));
        }
        if value.is_zero() {
            return if neg_exp {
                Err(Unsupported::OutOfScope("division_by_zero"))
            } else {
                Ok(Some(Expr::int(0)))
            };
        }
        if value > Rat::one() {
            return Ok(Some(if neg_exp {
                Expr::int(0)
            } else {
                Expr::infinity()
            }));
        }
        if value.is_positive() {
            return Ok(Some(if neg_exp {
                Expr::infinity()
            } else {
                Expr::int(0)
            }));
        }
    }
    if matches!(base, Expr::Const(MathConst::E | MathConst::Pi)) {
        return Ok(Some(if neg_exp {
            Expr::int(0)
        } else {
            Expr::infinity()
        }));
    }
    Ok(None)
}

fn is_finite_const(expr: &Expr) -> bool {
    matches!(
        expr,
        Expr::Int(_) | Expr::Rat(_) | Expr::Const(MathConst::Pi | MathConst::E)
    )
}
