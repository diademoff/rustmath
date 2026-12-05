//! Integration, FTC and area intermediate shapes for M3 depth.
//!
//! Substitution (`u`, `du`), by-parts (`u`, `dv`), partial-fraction,
//! FTC evaluation-bar and zero-split intermediates. All are derived from
//! the actual integrand with existing helpers.

#![forbid(unsafe_code)]

use crate::ast::{Expr, FuncKind, MethodId, SymbolId};

use super::deriv_rules;
use super::integrate;
use super::limits_helpers;

/// Method-specific indefinite-integral intermediates for step `args`.
pub(crate) fn method_shapes(method: MethodId, body: &Expr, var: &SymbolId) -> Vec<Expr> {
    match method {
        MethodId::IntegralSubstitution => substitution_shapes(body, var),
        MethodId::IntegralByParts => parts_shapes(body, var),
        MethodId::IntegralPartialFractions => frac_shapes(body, var),
        _ => Vec::new(),
    }
}

/// Inner composite argument as `u` plus its differential `du`.
fn substitution_shapes(body: &Expr, var: &SymbolId) -> Vec<Expr> {
    let Some(inner) = composite_inner(body, var) else {
        return Vec::new();
    };
    let Ok((differential, _)) = deriv_rules::differentiate(&inner, var) else {
        return vec![inner];
    };
    vec![inner, differential]
}

/// First composite function argument containing the variable.
fn composite_inner(body: &Expr, var: &SymbolId) -> Option<Expr> {
    match body {
        Expr::Func(_, args) => args
            .iter()
            .find(|arg| arg.free_symbols().contains(var))
            .cloned(),
        Expr::Pow(base, exponent) => {
            if exponent.free_symbols().contains(var) {
                return Some(base.as_ref().clone());
            }
            if base.free_symbols().contains(var) && !matches!(base.as_ref(), Expr::Symbol(_)) {
                return Some(base.as_ref().clone());
            }
            None
        }
        Expr::Add(items) | Expr::Mul(items) => {
            items.iter().find_map(|item| composite_inner(item, var))
        }
        _ => None,
    }
}

/// By-parts `u` and `dv` split of a product integrand.
fn parts_shapes(body: &Expr, var: &SymbolId) -> Vec<Expr> {
    let Expr::Mul(items) = body else {
        return Vec::new();
    };
    if items.len() < 2 {
        return Vec::new();
    }
    let mut index = 0;
    for (position, item) in items.iter().enumerate() {
        if item.free_symbols().contains(var) && prefers_u(item) {
            index = position;
            break;
        }
    }
    let choice = items.get(index).cloned().unwrap_or_else(|| body.clone());
    let rest: Vec<Expr> = items
        .iter()
        .enumerate()
        .filter(|(position, _)| *position != index)
        .map(|(_, item)| item.clone())
        .collect();
    let dv = Expr::mul(rest);
    let mut shapes = vec![choice, dv.clone()];
    if let Some(v) = parts_v(&dv, var) {
        shapes.push(v);
    }
    shapes
}

/// Prefers logarithmic/inverse-trig/polynomial factors as by-parts `u`.
fn prefers_u(expr: &Expr) -> bool {
    match expr {
        Expr::Func(kind, _) => matches!(
            kind,
            FuncKind::Ln | FuncKind::Asin | FuncKind::Acos | FuncKind::Atan
        ),
        Expr::Pow(_, _) | Expr::Symbol(_) => true,
        _ => false,
    }
}

/// Partial-fraction numerator/denominator decomposition evidence.
fn frac_shapes(body: &Expr, var: &SymbolId) -> Vec<Expr> {
    let Ok(Some(form)) = crate::poly::rational::extract_rational(body, var) else {
        return Vec::new();
    };
    vec![form.numer.to_expr(var), form.denom.to_expr(var)]
}

/// FTC evaluation bar `F(upper) - F(lower)` before arithmetic.
///
/// Kept unsimplified on purpose so the textbook `F(b) - F(a)` line stays
/// visible next to the evaluated answer; verification compares the bar
/// through exact equivalence rather than syntactic equality.
pub(crate) fn ftc_bar(
    primitive: &Expr,
    var: &SymbolId,
    lower: &Expr,
    upper: &Expr,
) -> Option<Expr> {
    let high = limits_helpers::substitute(primitive, var, upper);
    let low = limits_helpers::substitute(primitive, var, lower);
    Some(Expr::add(vec![high, Expr::mul(vec![Expr::int(-1), low])]))
}

/// Area zero-split count marker; subinterval endpoints travel in `args`.
pub(crate) fn split_marker(splits: usize) -> Expr {
    Expr::int(i64::try_from(splits).unwrap_or(0))
}

/// Integrates one factor for by-parts `v` evidence when elementary.
pub(crate) fn parts_v(dv: &Expr, var: &SymbolId) -> Option<Expr> {
    integrate::basic(dv, var, 0).ok().flatten()
}
