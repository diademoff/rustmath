//! Verified parametric equations and solve-for-variable case analysis.

use crate::ast::{Expr, Step, SymbolId, Unsupported};
use crate::poly::multivar::MultiPoly;

use super::kernels::{KernelOutcome, KernelStep};
use super::parametric_helpers::{finish, linear_branches, quadratic_branches};

/// Solves `A*x + B = 0` and `A*x^2 + B*x + C = 0` for one target symbol.
pub(crate) fn solve(
    current: &Expr,
    problem: &Expr,
    target: Option<&SymbolId>,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some(var) = target else {
        return Ok(None);
    };
    let Some((coefficients, degree)) = coefficients(problem, var)? else {
        return Ok(None);
    };
    let branches = match degree {
        1 => linear_branches(&coefficients[1], &coefficients[0], &[])?,
        2 => quadratic_branches(&coefficients[2], &coefficients[1], &coefficients[0], &[])?,
        _ => return Ok(None),
    };
    let (answer, obligation) = finish(branches, problem)?;
    let kind = Step::default_kind_for(&obligation);
    Ok(Some(KernelOutcome {
        step: KernelStep {
            after: current.clone(),
            obligation,
            args: Vec::new(),
            kind,
            rule: None,
            detail: None,
            substeps: Vec::new(),
        },
        answer: Some(answer),
        guards: Vec::new(),
        extra_steps: Vec::new(),
    }))
}

fn coefficients(
    problem: &Expr,
    var: &SymbolId,
) -> Result<Option<(Vec<MultiPoly>, u32)>, Unsupported> {
    let Some(residual) = super::poly_extract::equation_residual(problem) else {
        return Ok(None);
    };
    let Some(poly) = MultiPoly::from_expr(&residual)? else {
        return Ok(None);
    };
    let map = poly.coeffs_in(var);
    let degree = map.keys().next_back().copied().unwrap_or(0);
    if !(1..=2).contains(&degree) {
        return Ok(None);
    }
    let coefficients = (0..=degree)
        .map(|value| map.get(&value).cloned().unwrap_or_else(MultiPoly::zero))
        .collect();
    Ok(Some((coefficients, degree)))
}
