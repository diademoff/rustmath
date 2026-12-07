//! Exponential-lift verification (`ln(g(y)) = G(x) + C -> g(y) = C*e^(G(x))`).

use crate::ast::{Expr, FuncKind, SymbolId, VerifyFailure};
use crate::num::Rat;

use super::diff;
use super::m4_support::{is_zero, rat_value};
use super::ode_step_support::{
    add, contains_deriv, equivalent, is_constant_symbol, mul, neg, pow, total_diff,
};

/// Verifies `OdeStepKind::ExpLift` via `k * (A'B - AB') == A * B * before'`.
pub(super) fn check_exp_lift(
    before: &Expr,
    after: &Expr,
    dependent: &SymbolId,
    independent: &SymbolId,
) -> Result<(), VerifyFailure> {
    let ln_k = ln_coeff(before, dependent).ok_or(VerifyFailure::OdeMismatch)?;
    if ln_k.is_zero() || contains_deriv(after) {
        return Err(VerifyFailure::OdeMismatch);
    }
    if !before.free_symbols().iter().any(is_constant_symbol) {
        return Err(VerifyFailure::OdeMismatch);
    }
    let constant = after
        .free_symbols()
        .into_iter()
        .find(is_constant_symbol)
        .ok_or(VerifyFailure::OdeMismatch)?;
    let constant_expr = Expr::Symbol(constant.clone());
    let coefficient =
        diff::differentiate(after, &constant).map_err(|_| VerifyFailure::OdeMismatch)?;
    let remainder = add(vec![
        after.clone(),
        neg(mul(vec![constant_expr, coefficient.clone()])),
    ]);
    let second =
        diff::differentiate(&coefficient, &constant).map_err(|_| VerifyFailure::OdeMismatch)?;
    if is_zero(&remainder) || is_zero(&coefficient) || !is_zero(&second) {
        return Err(VerifyFailure::OdeMismatch);
    }
    let ratio = mul(vec![
        remainder.clone(),
        pow(coefficient.clone(), Expr::int(-1)),
    ]);
    let dratio_dy =
        diff::differentiate(&ratio, dependent).map_err(|_| VerifyFailure::OdeMismatch)?;
    if is_zero(&dratio_dy) {
        return Err(VerifyFailure::OdeMismatch);
    }
    let rem_d = total_diff(&remainder, dependent, independent).ok_or(VerifyFailure::OdeMismatch)?;
    let coeff_d =
        total_diff(&coefficient, dependent, independent).ok_or(VerifyFailure::OdeMismatch)?;
    let wronskian = add(vec![
        mul(vec![rem_d, coefficient.clone()]),
        neg(mul(vec![remainder.clone(), coeff_d])),
    ]);
    let before_d = total_diff(before, dependent, independent).ok_or(VerifyFailure::OdeMismatch)?;
    if is_zero(&wronskian) || is_zero(&before_d) {
        return Err(VerifyFailure::OdeMismatch);
    }
    let lhs = mul(vec![Expr::Rat(ln_k), wronskian]);
    let rhs = mul(vec![remainder, coefficient, before_d]);
    if equivalent(&lhs, &rhs, dependent) {
        Ok(())
    } else {
        Err(VerifyFailure::OdeMismatch)
    }
}

/// Extracts the unique nonzero rational coefficient multiplying a dependent `ln(...)` term.
fn ln_coeff(expr: &Expr, dependent: &SymbolId) -> Option<Rat> {
    let mut found: Option<Rat> = None;
    for term in add_terms(expr) {
        if let Some(coeff) = ln_term_coeff(term, dependent) {
            if found.is_some() {
                return None;
            }
            found = Some(coeff);
        } else if contains_log(term, dependent) {
            return None;
        }
    }
    found
}

fn add_terms(expr: &Expr) -> Vec<&Expr> {
    match expr {
        Expr::Add(items) => items.iter().flat_map(add_terms).collect(),
        other => vec![other],
    }
}

fn ln_term_coeff(term: &Expr, dependent: &SymbolId) -> Option<Rat> {
    if is_dep_ln(term, dependent) {
        return Some(Rat::one());
    }
    let Expr::Mul(factors) = term else {
        return None;
    };
    let mut coeff = Rat::one();
    let mut seen = false;
    for factor in factors {
        if is_dep_ln(factor, dependent) && !seen {
            seen = true;
        } else {
            let val = rat_value(factor)?;
            coeff = coeff.checked_mul(&val).ok()?;
        }
    }
    seen.then_some(coeff)
}

fn is_dep_ln(expr: &Expr, dependent: &SymbolId) -> bool {
    matches!(
        expr,
        Expr::Func(FuncKind::Ln, args) if args.len() == 1 && args[0].free_symbols().contains(dependent)
    )
}

fn contains_log(expr: &Expr, dependent: &SymbolId) -> bool {
    is_dep_ln(expr, dependent) || expr.any_child(|child| contains_log(child, dependent))
}
