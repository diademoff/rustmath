//! Shared root substitution checks for real and complex domains.

#![forbid(unsafe_code)]

use std::collections::BTreeSet;

use crate::ast::{BaseSet, Constraint, Root, SymbolId, VerifyFailure};

use super::eval;
use super::obligations::VerificationContext;
use super::rational_eval::univariate;
use super::{complex_verify, domain_check};

pub(super) fn check_roots(
    ctx: &VerificationContext<'_>,
    var: &SymbolId,
    roots: &[Root],
) -> Option<VerifyFailure> {
    for root in roots {
        if ctx.active_domain.base_set == BaseSet::Complex {
            if !complex_verify::check_complex_root(ctx.original_problem, var, &root.expr) {
                return Some(VerifyFailure::InvalidRoot(root.expr.clone()));
            }
            if let Some(failure) = complex_nonzero_guard(ctx, var, &root.expr) {
                return Some(failure);
            }
            continue;
        }
        let Some(root_val) = eval::constant_value(&root.expr) else {
            return Some(VerifyFailure::InvalidRoot(root.expr.clone()));
        };
        let zero = match eval::residual_at(ctx.original_problem, var, &root.expr) {
            Some(value) => value.is_zero(),
            None => scaled_poly_zero(ctx.original_problem, var, &root_val),
        };
        if !zero {
            return Some(VerifyFailure::InvalidRoot(root.expr.clone()));
        }
        if let Some(constraint) = domain_check::violated_constraint(
            ctx.active_domain,
            ctx.original_problem,
            var,
            &root_val,
        ) {
            return Some(VerifyFailure::MissingDomainGuard(constraint));
        }
    }
    None
}

/// Checks `P(r) == 0` when `P(x) = s * Q(x)` for a nonzero constant `s` in
/// `Q(sqrt(d))` and `Q(x)` in `Q[x]`, avoiding cross-surd field conflicts.
fn scaled_poly_zero(
    problem: &crate::ast::Expr,
    var: &SymbolId,
    root_val: &crate::canon::surd::QuadSurd,
) -> bool {
    let Ok(Some(poly)) = eval::equation_residual(problem) else {
        return false;
    };
    let Some(coeffs) = univariate(&poly, var) else {
        return false;
    };
    let Some((&max_deg, lead)) = coeffs.iter().next_back() else {
        return true;
    };
    if lead.is_zero() || lead.b().is_zero() {
        return false;
    }
    let Ok(degree) = usize::try_from(max_deg) else {
        return false;
    };
    let mut dense = vec![crate::num::Rat::zero(); degree + 1];
    for (deg, coeff) in &coeffs {
        let Ok(ratio) = coeff.checked_div(lead) else {
            return false;
        };
        if !ratio.b().is_zero() {
            return false;
        }
        let Ok(slot) = usize::try_from(*deg) else {
            return false;
        };
        dense[slot] = ratio.a().clone();
    }
    crate::poly::unipoly::UniPoly::from_coeffs(dense)
        .ok()
        .and_then(|q| q.eval_surd(root_val).ok())
        .is_some_and(|val| val.is_zero())
}

pub(super) fn complex_root_isolation(
    ctx: &VerificationContext<'_>,
    var: &SymbolId,
    roots: &[Root],
    degree: u8,
) -> Option<VerifyFailure> {
    if let Some(failure) = check_roots(ctx, var, roots) {
        return Some(failure);
    }
    let total: u32 = roots.iter().map(|root| u32::from(root.multiplicity)).sum();
    if total != u32::from(degree) {
        return Some(VerifyFailure::VietaMismatch);
    }
    let poly = match eval::equation_residual(ctx.original_problem) {
        Ok(Some(poly)) => poly,
        _ => return Some(VerifyFailure::VietaMismatch),
    };
    let Some(coefficients) = univariate(&poly, var) else {
        return Some(VerifyFailure::VietaMismatch);
    };
    let actual = coefficients.keys().next_back().copied().unwrap_or(0);
    if actual != u32::from(degree) {
        return Some(VerifyFailure::VietaMismatch);
    }
    None
}

fn complex_nonzero_guard(
    ctx: &VerificationContext<'_>,
    var: &SymbolId,
    root: &crate::ast::Expr,
) -> Option<VerifyFailure> {
    let mut required = BTreeSet::new();
    domain_check::collect_required(
        ctx.original_problem,
        ctx.active_domain.base_set,
        &mut required,
    );
    for constraint in ctx.active_domain.constraints.iter().chain(required.iter()) {
        if let Constraint::NonZero(expr) = constraint {
            let substituted = domain_check::substitute_expr(expr, var, root);
            if !complex_verify::is_provably_nonzero(&substituted) {
                return Some(VerifyFailure::MissingDomainGuard(constraint.clone()));
            }
        }
    }
    None
}
