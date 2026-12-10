//! Exact expression rewrites used by the multi-step limit builders.

use crate::ast::{Expr, FuncKind, SymbolId, Unsupported};
use crate::canon::canon;
use crate::poly::{UniPoly, factor};

use super::limits::{diverges, point_rat};
use super::limits_helpers::{self, LimitData};
use super::{limits_asym, taylor_series};

/// Detects a `0/0` or `inf/inf` indeterminate ratio.
pub(super) fn indeterminate(numer: &Expr, denom: &Expr, data: &LimitData) -> bool {
    if data.point.is_pos_infinity() || data.point.is_neg_infinity() {
        let positive = data.point.is_pos_infinity();
        return diverges(&limits_asym::infinity_limit(numer, &data.var, positive))
            && diverges(&limits_asym::infinity_limit(denom, &data.var, positive));
    }
    let Some(x0) = point_rat(&data.point) else {
        return false;
    };
    matches!(
        (
            limits_helpers::value_at(numer, &data.var, &x0),
            limits_helpers::value_at(denom, &data.var, &x0),
        ),
        (Some(top), Some(bottom)) if top.is_zero() && bottom.is_zero()
    )
}

/// Factors numerator and denominator before a removable-factor cancellation.
pub(super) fn factored_ratio(body: &Expr, var: &SymbolId) -> Result<Option<Expr>, Unsupported> {
    let (numer, denom) = taylor_series::fraction(body);
    let (Some(numer), Some(denom)) = (
        UniPoly::from_expr(&numer, var)?,
        UniPoly::from_expr(&denom, var)?,
    ) else {
        return Ok(None);
    };
    let top = factor::factorization_to_expr(&factor::factor_unipoly(&numer)?, var);
    let bottom = factor::factorization_to_expr(&factor::factor_unipoly(&denom)?, var);
    Ok(Some(ratio(top, bottom)))
}

/// Divides a rational body by the highest occurring power of `var`.
pub(super) fn divide_by_power(
    body: &Expr,
    var: &SymbolId,
) -> Result<Option<(Expr, Expr)>, Unsupported> {
    let (numer, denom) = taylor_series::fraction(body);
    let (Some(numer), Some(denom)) = (
        UniPoly::from_expr(&numer, var)?,
        UniPoly::from_expr(&denom, var)?,
    ) else {
        return Ok(None);
    };
    let (Some(top), Some(bottom)) = (numer.degree(), denom.degree()) else {
        return Ok(None);
    };
    let power = top.max(bottom);
    if power == 0 {
        return Ok(None);
    }
    Ok(Some((
        laurent(&numer, var, power),
        laurent(&denom, var, power),
    )))
}

/// Rationalizes a square-root numerator whose denominator is the conjugate
/// difference, returning the reduced `1 / conjugate` body.
pub(super) fn conjugate_body(body: &Expr) -> Result<Option<Expr>, Unsupported> {
    let (numer, denom) = taylor_series::fraction(body);
    let numer = canon(&numer)?;
    let denom = canon(&denom)?;
    let Some((root, radicand, constant)) = sqrt_plus_const(&numer) else {
        return Ok(None);
    };
    let conjugate = Expr::add(vec![root, Expr::mul(vec![Expr::int(-1), constant.clone()])]);
    let squared = Expr::add(vec![
        radicand,
        Expr::mul(vec![Expr::int(-1), Expr::pow(constant, Expr::int(2))]),
    ]);
    let squared = canon(&squared)?;
    if denom != squared {
        return Ok(None);
    }
    canon(&ratio(Expr::int(1), conjugate)).map(Some)
}

pub(super) fn same_visible(left: &Expr, right: &Expr) -> bool {
    left == right
        || crate::display_ast::expr_to_display(left) == crate::display_ast::expr_to_display(right)
}

pub(super) fn ratio(numer: Expr, denom: Expr) -> Expr {
    if denom == Expr::int(1) {
        numer
    } else {
        Expr::mul(vec![numer, Expr::pow(denom, Expr::int(-1))])
    }
}

fn laurent(poly: &UniPoly, var: &SymbolId, power: usize) -> Expr {
    let mut terms = Vec::new();
    for (index, coeff) in poly.coeffs().iter().enumerate() {
        if coeff.is_zero() {
            continue;
        }
        let exponent = index as i64 - power as i64;
        let coefficient = limits_helpers::rat_expr(coeff);
        terms.push(if exponent == 0 {
            coefficient
        } else {
            Expr::mul(vec![
                coefficient,
                Expr::pow(Expr::Symbol(var.clone()), Expr::int(exponent)),
            ])
        });
    }
    match terms.len() {
        0 => Expr::int(0),
        1 => terms.remove(0),
        _ => Expr::add(terms),
    }
}

fn sqrt_plus_const(expr: &Expr) -> Option<(Expr, Expr, Expr)> {
    let Expr::Add(items) = expr else {
        return None;
    };
    let [left, right] = items.as_slice() else {
        return None;
    };
    let (root, radicand, constant) = match (sqrt_arg(left), sqrt_arg(right)) {
        (Some(radicand), None) => (left.clone(), radicand, right.clone()),
        (None, Some(radicand)) => (right.clone(), radicand, left.clone()),
        _ => return None,
    };
    constant
        .free_symbols()
        .is_empty()
        .then_some((root, radicand, constant))
}

fn sqrt_arg(expr: &Expr) -> Option<Expr> {
    let Expr::Func(FuncKind::Sqrt, args) = expr else {
        return None;
    };
    let [arg] = args.as_slice() else {
        return None;
    };
    Some(arg.clone())
}

/// Rewrites `cot`, `sec`, `csc` into `sin`/`cos` quotients for display steps.
pub(super) fn rewrite_recip_trig(expr: &Expr) -> Option<Expr> {
    let rewritten = rewrite_recip_inner(expr);
    (rewritten != *expr).then_some(rewritten)
}

fn rewrite_recip_inner(expr: &Expr) -> Expr {
    match expr {
        Expr::Func(FuncKind::Cot, args) if args.len() == 1 => {
            let a = rewrite_recip_inner(&args[0]);
            Expr::mul(vec![
                Expr::func(FuncKind::Cos, vec![a.clone()]),
                Expr::pow(Expr::func(FuncKind::Sin, vec![a]), Expr::int(-1)),
            ])
        }
        Expr::Func(FuncKind::Sec, args) if args.len() == 1 => {
            let a = rewrite_recip_inner(&args[0]);
            Expr::pow(Expr::func(FuncKind::Cos, vec![a]), Expr::int(-1))
        }
        Expr::Func(FuncKind::Csc, args) if args.len() == 1 => {
            let a = rewrite_recip_inner(&args[0]);
            Expr::pow(Expr::func(FuncKind::Sin, vec![a]), Expr::int(-1))
        }
        Expr::Add(items) => Expr::add(items.iter().map(rewrite_recip_inner).collect()),
        Expr::Mul(items) => Expr::mul(items.iter().map(rewrite_recip_inner).collect()),
        Expr::Pow(b, e) => Expr::pow(rewrite_recip_inner(b), rewrite_recip_inner(e)),
        Expr::Func(k, args) => Expr::func(*k, args.iter().map(rewrite_recip_inner).collect()),
        other => other.clone(),
    }
}
