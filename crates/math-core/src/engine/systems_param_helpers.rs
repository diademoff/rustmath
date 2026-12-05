//! Determinant, rational-root and expression helpers for parametric systems.

use crate::ast::{Expr, Guard, MAX_EXPR_NODES, RelOp, SymbolId, Unsupported};
use crate::canon::canon;
use crate::canon::interval::canonical_guard;
use crate::num::Rat;
use crate::poly::factor::{factor_unipoly, rational_roots};
use crate::poly::rational::extract_rational;
use crate::poly::unipoly::UniPoly;

use super::poly_extract::rat_expr;

pub(super) fn det_matrix(matrix: &[Vec<UniPoly>]) -> Result<UniPoly, Unsupported> {
    let size = matrix.len();
    if size == 0 {
        return Ok(UniPoly::one());
    }
    if matrix.iter().any(|row| row.len() != size) {
        return Err(Unsupported::OutOfScope("invalid_system_matrix"));
    }
    if size == 1 {
        return Ok(matrix[0][0].clone());
    }
    let mut total = UniPoly::zero();
    for column in 0..size {
        let minor = matrix[1..]
            .iter()
            .map(|row| {
                row.iter()
                    .enumerate()
                    .filter(|(index, _)| *index != column)
                    .map(|(_, value)| value.clone())
                    .collect::<Vec<_>>()
            })
            .collect::<Vec<_>>();
        let sign = if column.is_multiple_of(2) { 1 } else { -1 };
        let term = matrix[0][column]
            .checked_mul(&det_matrix(&minor)?)?
            .checked_scale(&Rat::from_i64(sign))?;
        total = total.checked_add(&term)?;
    }
    Ok(total)
}

/// Extracts sorted distinct rational roots and verifies the remaining factor has no real roots.
pub(super) fn split_rational_roots(determinant: &UniPoly) -> Result<Vec<Rat>, Unsupported> {
    let rational = rational_roots(determinant)?;
    let mut residual = determinant.clone();
    let mut roots = Vec::with_capacity(rational.len());
    for (root, mult) in rational {
        let linear = UniPoly::from_coeffs(vec![root.neg_val(), Rat::one()])?;
        for _ in 0..mult {
            let (quotient, remainder) = residual.checked_div_rem(&linear)?;
            if !remainder.is_zero() {
                return Err(Unsupported::OutOfScope("det_irreducible_over_q"));
            }
            residual = quotient;
        }
        roots.push(root);
    }
    if residual.degree().is_some_and(|degree| degree >= 1)
        && crate::verify::sturm_real_root_count(&residual)? > 0
    {
        return Err(Unsupported::OutOfScope("det_irreducible_over_q"));
    }
    roots.sort();
    roots.dedup();
    Ok(roots)
}

pub(super) fn ratio(
    numerator: &UniPoly,
    denominator: &UniPoly,
    param: &SymbolId,
) -> Result<Expr, Unsupported> {
    let raw = Expr::mul(vec![
        numerator.to_expr(param),
        Expr::pow(denominator.to_expr(param), Expr::int(-1)),
    ]);
    let Some(form) = extract_rational(&raw, param)? else {
        return canon(&raw);
    };
    let reduced = if form.denom == UniPoly::one() {
        canon(&form.numer.to_expr(param))?
    } else {
        canon(&Expr::mul(vec![
            form.numer.to_expr(param),
            factored_denominator(&form.denom, param)?,
        ]))?
    };
    if reduced.node_count() > MAX_EXPR_NODES {
        return Err(Unsupported::OutOfScope("expr_node_budget_exceeded"));
    }
    Ok(reduced)
}

/// Splits an uncancelled denominator into its factors so every `p - r`
/// becomes its own negative power and matches the branch `NonZero` guards.
fn factored_denominator(denominator: &UniPoly, param: &SymbolId) -> Result<Expr, Unsupported> {
    let factorization = factor_unipoly(denominator)?;
    let mut factors = Vec::with_capacity(factorization.factors.len() + 1);
    if !factorization.content.is_one() {
        let inv = factorization
            .content
            .checked_recip()
            .map_err(|_| Unsupported::OutOfScope("division_by_zero"))?;
        factors.push(rat_expr(&inv));
    }
    for factor in factorization.factors {
        factors.push(Expr::pow(
            factor.poly.to_expr(param),
            Expr::int(-i64::from(factor.multiplicity)),
        ));
    }
    Ok(match factors.len() {
        0 => Expr::int(1),
        1 => factors.remove(0),
        _ => Expr::mul(factors),
    })
}

/// Builds the canonical `p - r` guard, keeping non-integer roots readable.
pub(super) fn root_guard(op: RelOp, param: &SymbolId, root: &Rat) -> Result<Guard, Unsupported> {
    if root.is_integer() {
        return canonical_guard(op, Expr::Symbol(param.clone()), rat_expr(root));
    }
    let lhs = canon(&Expr::add(vec![
        Expr::Symbol(param.clone()),
        rat_expr(&root.neg_val()),
    ]))?;
    Ok(Guard::new(op, lhs))
}

pub(super) fn replaced(
    matrix: &[Vec<UniPoly>],
    rhs: &[UniPoly],
    column: usize,
) -> Vec<Vec<UniPoly>> {
    let mut replaced = matrix.to_vec();
    for (row, value) in rhs.iter().enumerate() {
        replaced[row][column] = value.clone();
    }
    replaced
}
