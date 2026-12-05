//! Completeness licensing for the independent ODE checker.

use crate::ast::{Completeness, Expr, MAX_ODE_ORDER, OdeSolution, SymbolId, VerifyFailure};
use crate::poly::multivar::MultiPoly;

use super::ode_verify::{relation_residual, substitute_ode};

pub(super) fn check_completeness(
    equation: &Expr,
    solution: &OdeSolution,
    dependent: &SymbolId,
    independent: &SymbolId,
) -> Result<(), VerifyFailure> {
    if solution.completeness != Completeness::Complete {
        return Ok(());
    }
    if completeness_licensed(equation, dependent, independent) {
        Ok(())
    } else {
        Err(VerifyFailure::OdeMismatch)
    }
}

fn completeness_licensed(equation: &Expr, dependent: &SymbolId, independent: &SymbolId) -> bool {
    let order = ode_order(equation, dependent);
    if order == 0 || order > MAX_ODE_ORDER {
        return false;
    }
    let y0 = Expr::sym("#y0");
    let y1 = Expr::sym("#y1");
    let y2 = Expr::sym("#y2");
    let values = [y0, y1, y2];
    let residual = relation_residual(equation);
    let Some(replaced) = substitute_ode(&residual, dependent, &values) else {
        return false;
    };
    let Some(poly) = MultiPoly::from_expr(&replaced).ok().flatten() else {
        return false;
    };
    if !linear_in_dependents(&poly, independent, order == 2) {
        return false;
    }
    if order != 2 {
        return true;
    }
    linear_constant_coefficients(&poly, independent)
}

fn linear_in_dependents(poly: &MultiPoly, independent: &SymbolId, second_order: bool) -> bool {
    let dependent = [
        SymbolId::new("#y0"),
        SymbolId::new("#y1"),
        SymbolId::new("#y2"),
    ];
    for monomial in poly.terms().keys() {
        let total: u32 = dependent
            .iter()
            .map(|name| monomial.get(name).copied().unwrap_or(0))
            .sum();
        if total > 1 {
            return false;
        }
        if !second_order && monomial.contains_key(&dependent[2]) {
            return false;
        }
        let _ = independent;
    }
    true
}

fn linear_constant_coefficients(poly: &MultiPoly, independent: &SymbolId) -> bool {
    let dependent = [
        SymbolId::new("#y0"),
        SymbolId::new("#y1"),
        SymbolId::new("#y2"),
    ];
    for monomial in poly.terms().keys() {
        let uses_dependent = dependent.iter().any(|name| monomial.contains_key(name));
        if uses_dependent && monomial.contains_key(independent) {
            return false;
        }
        if !uses_dependent && monomial.len() > 1 && monomial.contains_key(independent) {
            // Nonhomogeneous terms may depend on `x`; that is still linear.
            continue;
        }
    }
    true
}

fn ode_order(expr: &Expr, dependent: &SymbolId) -> u8 {
    match expr {
        Expr::Deriv { body, order, .. } if refers_to(body, dependent) => *order,
        Expr::FuncCall { name, order, .. } if name == dependent => *order,
        Expr::Pow(base, exponent) => ode_order(base, dependent).max(ode_order(exponent, dependent)),
        Expr::Mul(items) | Expr::Add(items) | Expr::System(items) => items
            .iter()
            .map(|item| ode_order(item, dependent))
            .max()
            .unwrap_or(0),
        Expr::Func(_, args) => args
            .iter()
            .map(|item| ode_order(item, dependent))
            .max()
            .unwrap_or(0),
        Expr::Rel(_, left, right) => ode_order(left, dependent).max(ode_order(right, dependent)),
        _ => 0,
    }
}

pub(super) fn refers_to(expr: &Expr, dependent: &SymbolId) -> bool {
    match expr {
        Expr::Symbol(name) => name == dependent,
        Expr::FuncCall { name, .. } => name == dependent,
        other => other.any_child(|child| refers_to(child, dependent)),
    }
}
