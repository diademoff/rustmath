//! Series, conic and ODE intermediate shapes for M4 depth.
//!
//! Ratio/root test terms, comparison evidence, conic residual and
//! completed-square translation, ODE slope field, integrating factor and
//! characteristic-equation intermediates. All reuse existing obligations.

#![forbid(unsafe_code)]

use crate::ast::{Expr, RelOp, SymbolId};

use super::limits_helpers;
use super::ode_classify::OdeProblem;

/// Ratio-test term `a(n+1)/a(n)` for a series body.
pub(crate) fn ratio_term(body: &Expr, var: &SymbolId) -> Expr {
    let next = Expr::add(vec![Expr::Symbol(var.clone()), Expr::int(1)]);
    let shifted = limits_helpers::substitute(body, var, &next);
    Expr::mul(vec![shifted, Expr::pow(body.clone(), Expr::int(-1))])
}

/// Root-test term `a(n)^(1/n)` for a series body.
pub(crate) fn root_term(body: &Expr, var: &SymbolId) -> Expr {
    let rank = Expr::pow(Expr::Symbol(var.clone()), Expr::int(-1));
    Expr::pow(body.clone(), rank)
}

/// Comparison/test-term evidence for a convergence verdict.
pub(crate) fn series_shapes(body: &Expr, var: &SymbolId, comparison: Option<&Expr>) -> Vec<Expr> {
    let mut shapes = vec![ratio_term(body, var), root_term(body, var)];
    if let Some(reference) = comparison
        && !shapes.contains(reference)
    {
        shapes.push(reference.clone());
    }
    shapes
}

/// Conic residual `lhs - rhs` entering completed-square analysis.
pub(crate) fn conic_residual(problem: &Expr) -> Option<Expr> {
    let Expr::Rel(RelOp::Eq, left, right) = problem else {
        return None;
    };
    let residual = Expr::add(vec![
        left.as_ref().clone(),
        Expr::mul(vec![Expr::int(-1), right.as_ref().clone()]),
    ]);
    crate::canon::canon(&residual).ok()
}

/// Translation (completed-square) evidence for a conic problem.
pub(crate) fn conic_shapes(problem: &Expr) -> Vec<Expr> {
    conic_residual(problem).into_iter().collect()
}

/// Slope-field `dy/dx` evidence for a first-order ODE problem.
pub(crate) fn ode_first_shapes(problem_data: &OdeProblem) -> Vec<Expr> {
    super::ode_first::slope_shape(problem_data)
        .into_iter()
        .collect()
}

/// Characteristic equation `a r^2 + b r + c = 0` for second-order ODEs.
pub(crate) fn ode_second_shapes(problem_data: &OdeProblem) -> Vec<Expr> {
    super::ode_second::characteristic_shape(problem_data)
        .into_iter()
        .collect()
}

/// Particular-ansatz forcing evidence for second-order ODEs.
pub(crate) fn ode_forcing_shapes(problem_data: &OdeProblem) -> Vec<Expr> {
    let Some(coeffs) = super::ode_second::coefficients(
        &problem_data.equation,
        &problem_data.dependent,
        &problem_data.independent,
    ) else {
        return Vec::new();
    };
    Vec::from([coeffs.forcing])
}
