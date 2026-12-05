//! Derivative and limit intermediate shapes for M3 depth.
//!
//! Each constructor returns the textbook rewrite (rule expansion,
//! substitution, L'Hopital derivatives) before canonical simplification.
//! Callers store these in step `args`; verification still checks the final
//! `after` against the same existing obligation.

#![forbid(unsafe_code)]

use crate::ast::{Expr, SymbolId};

use super::deriv_rules;
use super::limits_helpers;
use super::taylor_series;

/// Raw sum/product/quotient/chain-rule expansion before canonicalization.
pub(crate) fn deriv_rule_shape(body: &Expr, var: &SymbolId) -> Option<Expr> {
    let (raw, _) = deriv_rules::differentiate(body, var).ok()?;
    Some(raw)
}

/// Direct substitution `body[x := point]` without canonicalization.
pub(crate) fn limit_substitution(body: &Expr, var: &SymbolId, point: &Expr) -> Expr {
    limits_helpers::substitute(body, var, point)
}

/// Numerator/denominator derivatives for one L'Hopital round.
pub(crate) fn lhopital_pair(body: &Expr, var: &SymbolId) -> Option<(Expr, Expr)> {
    let (numer, denom) = taylor_series::fraction(body);
    let (top, _) = deriv_rules::differentiate(&numer, var).ok()?;
    let (bottom, _) = deriv_rules::differentiate(&denom, var).ok()?;
    let top = crate::canon::canon(&top).ok()?;
    let bottom = crate::canon::canon(&bottom).ok()?;
    Some((top, bottom))
}

/// Textbook intermediates for one limit method: substitution always present,
/// plus the L'Hopital derivative pair for the L'Hopital method.
pub(crate) fn limit_shapes(method: &str, body: &Expr, var: &SymbolId, point: &Expr) -> Vec<Expr> {
    let mut shapes = vec![limit_substitution(body, var, point)];
    if method == "limit_lhopital"
        && let Some((top, bottom)) = lhopital_pair(body, var)
    {
        if !shapes.contains(&top) {
            shapes.push(top);
        }
        if !shapes.contains(&bottom) {
            shapes.push(bottom);
        }
    }
    shapes
}
