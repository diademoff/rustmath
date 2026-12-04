//! Rational-equation denominator clearing, candidate solving and pole filtering.

use crate::ast::{Constraint, Domain, Expr, RelOp, Root, SymbolId, Unsupported};
use crate::poly::rational::extract_rational;
use crate::poly::unipoly::UniPoly;

use super::alg_eq::{self, difference, equation_parts};

/// Outcome of solving a rational equation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum RationalSolution {
    /// The residual vanishes identically on the guarded domain.
    Identity(Domain),
    /// Verified roots plus rejected candidates.
    Filtered {
        /// Roots satisfying every denominator guard.
        kept: Vec<Root>,
        /// Poles and extraneous candidates.
        discarded: Vec<Expr>,
    },
}

/// Returns the non-vanishing guards of a rational equation.
///
/// # Errors
///
/// Propagates rational extraction failures.
pub(crate) fn rational_guards(problem: &Expr, var: &SymbolId) -> Result<Vec<Expr>, Unsupported> {
    let Some((left, right)) = equation_parts(problem) else {
        return Ok(Vec::new());
    };
    let Some(form) = extract_rational(&difference(left, right), var)? else {
        return Ok(Vec::new());
    };
    Ok(guard_expressions(&form, var))
}

fn guard_expressions(form: &crate::poly::rational::RationalForm, var: &SymbolId) -> Vec<Expr> {
    let mut guards = form.guards.clone();
    let denom = form.denom.to_expr(var);
    if form.denom != UniPoly::one() && !guards.contains(&denom) {
        guards.push(denom);
    }
    guards
}

/// Returns the forward implication `residual = 0`, unless it is an identity.
///
/// # Errors
///
/// Propagates rational extraction failures.
pub(crate) fn rational_implication(
    problem: &Expr,
    var: &SymbolId,
) -> Result<Option<Expr>, Unsupported> {
    let Some((left, right)) = equation_parts(problem) else {
        return Ok(None);
    };
    let residual = difference(left, right);
    let Some(form) = extract_rational(&residual, var)? else {
        return Ok(None);
    };
    if form.numer.is_zero() {
        return Ok(None);
    }
    Ok(Some(Expr::rel(
        RelOp::Eq,
        form.numer.to_expr(var),
        Expr::int(0),
    )))
}

/// Solves a rational equation and partitions candidates against every pole.
///
/// # Errors
///
/// Returns `"irreducible_high_degree_poly"` when a real root is unrepresentable.
pub(crate) fn rational_solution(
    problem: &Expr,
    var: &SymbolId,
) -> Result<RationalSolution, Unsupported> {
    let Some((left, right)) = equation_parts(problem) else {
        return Err(Unsupported::OutOfScope("method_not_applicable"));
    };
    let Some(form) = extract_rational(&difference(left, right), var)? else {
        return Err(Unsupported::OutOfScope("method_not_applicable"));
    };
    if form.numer.is_zero() {
        let mut domain = Domain::real();
        for guard in guard_expressions(&form, var) {
            domain.insert(Constraint::non_zero(guard));
        }
        return Ok(RationalSolution::Identity(domain));
    }
    let extraction = alg_eq::real_roots(&form.numer)?;
    if extraction.unresolved_real {
        return Err(Unsupported::OutOfScope("irreducible_high_degree_poly"));
    }
    let guards = guard_expressions(&form, var);
    let mut kept = Vec::new();
    let mut discarded = Vec::new();
    for (expr, multiplicity) in extraction.roots {
        if alg_eq::guards_hold(&guards, var, &expr)?
            && alg_eq::residual_is_zero(problem, var, &expr)?
        {
            kept.push(Root { expr, multiplicity });
        } else {
            discarded.push(expr);
        }
    }
    for guard in &guards {
        collect_guard_roots(guard, var, &kept, &mut discarded)?;
    }
    discarded.sort();
    discarded.dedup();
    Ok(RationalSolution::Filtered { kept, discarded })
}

fn collect_guard_roots(
    guard: &Expr,
    var: &SymbolId,
    kept: &[Root],
    discarded: &mut Vec<Expr>,
) -> Result<(), Unsupported> {
    let Ok(Some(poly)) = alg_eq::expression_unipoly(guard, var) else {
        return Ok(());
    };
    let Ok(extraction) = alg_eq::real_roots(&poly) else {
        return Ok(());
    };
    for (root, _) in extraction.roots {
        if !kept.iter().any(|kept| kept.expr == root) {
            discarded.push(root);
        }
    }
    Ok(())
}
