//! Complex-polar and matrix intermediate shapes for M4 depth.
//!
//! Modulus/argument evidence, first-row cofactor expansion, adjugate
//! determinant factor and row-reduced evidence. All derive from the exact
//! solver operands, so the existing `MatrixCheck`/`ComplexIdentity`
//! certificates still verify.

#![forbid(unsafe_code)]

use crate::ast::{ComplexForm, Expr};

use super::matrix_ops::{self, Matrix};

/// Modulus `r = |z|` and principal argument `theta` intermediates.
pub(crate) fn polar_shapes(form: &ComplexForm) -> [Expr; 2] {
    [form.modulus.clone(), form.argument.clone()]
}

/// First-row cofactor expansion of a square matrix determinant.
pub(crate) fn cofactor_expansion(matrix: &Matrix) -> Option<Expr> {
    if matrix.is_empty() || matrix.len() != matrix[0].len() {
        return None;
    }
    if matrix.len() == 1 {
        return matrix[0].first().cloned();
    }
    let mut terms = Vec::new();
    for (column, entry) in matrix[0].iter().enumerate() {
        let minor = minor_matrix(matrix, column);
        let cofactor = matrix_ops::determinant(&minor).ok()?;
        let mut factors = vec![entry.clone(), cofactor];
        if column % 2 == 1 {
            factors.insert(0, Expr::int(-1));
        }
        terms.push(Expr::mul(factors));
    }
    Some(Expr::add(terms))
}

/// Minor matrix with the first row and `skip` column removed.
fn minor_matrix(matrix: &Matrix, skip: usize) -> Matrix {
    matrix
        .iter()
        .skip(1)
        .map(|row| {
            row.iter()
                .enumerate()
                .filter(|(column, _)| *column != skip)
                .map(|(_, cell)| cell.clone())
                .collect()
        })
        .collect()
}

/// Determinant scalar used as adjugate/inverse evidence.
pub(crate) fn determinant_scalar(matrix: &Matrix) -> Option<Expr> {
    matrix_ops::determinant(matrix).ok()
}

/// Row-reduced evidence for rank steps.
pub(crate) fn rref_matrix(matrix: &Matrix) -> Option<Matrix> {
    matrix_ops::rref(matrix).ok()
}

/// Matrix expression wrapper for step `args`.
pub(crate) fn matrix_arg(matrix: &Matrix) -> Option<Expr> {
    crate::canon::canon(&Expr::Matrix(matrix.clone())).ok()
}
