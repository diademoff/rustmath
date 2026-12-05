//! Independent eigenpair verification for matrices.

#![forbid(unsafe_code)]

use crate::ast::{Answer, Confidence, EigenPair, EigenResult, Expr, Step, SymbolId, VerifyFailure};

use super::complex_verify;
use super::eval;
use super::matrix_verify::{determinant, matrix_from_step};
use super::matrix_verify_core::{Matrix, multiply, rank_by};
use super::obligations::VerificationContext;

/// Verifies the `Answer::Eigen` certificate for a matrix step.
pub(super) fn check_eigen(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Result<Confidence, VerifyFailure> {
    let Some(Answer::Eigen(result)) = ctx.answer else {
        return Err(VerifyFailure::MatrixMismatch);
    };
    let matrix = matrix_from_step(ctx, step)?;
    if matrix.len() != matrix[0].len() {
        return Err(VerifyFailure::MatrixMismatch);
    }
    let variable = characteristic_variable(&result.char_poly)?;
    check_char_poly(&matrix, &variable, result)?;
    if !sorted_pairs(&result.pairs) {
        return Err(VerifyFailure::MatrixMismatch);
    }
    for pair in &result.pairs {
        check_pair(&matrix, &variable, result, pair)?;
    }
    Ok(Confidence::Proved)
}

fn characteristic_variable(char_poly: &Expr) -> Result<SymbolId, VerifyFailure> {
    let mut symbols = char_poly.free_symbols();
    match (symbols.len(), symbols.pop_first()) {
        (0, _) => Ok(SymbolId::new("lambda")),
        (1, Some(symbol)) => Ok(symbol),
        _ => Err(VerifyFailure::MatrixMismatch),
    }
}

fn check_char_poly(
    matrix: &Matrix,
    variable: &SymbolId,
    result: &EigenResult,
) -> Result<(), VerifyFailure> {
    let shifted = shift(matrix, &Expr::Symbol(variable.clone()));
    let Some(computed) = determinant(&shifted) else {
        return Err(VerifyFailure::MatrixMismatch);
    };
    if eval::eval_diff_is_zero(&computed, &result.char_poly) {
        Ok(())
    } else {
        Err(VerifyFailure::MatrixMismatch)
    }
}

fn sorted_pairs(pairs: &[EigenPair]) -> bool {
    pairs
        .windows(2)
        .all(|window| window[0].eigenvalue <= window[1].eigenvalue)
}

fn check_pair(
    matrix: &Matrix,
    variable: &SymbolId,
    result: &EigenResult,
    pair: &EigenPair,
) -> Result<(), VerifyFailure> {
    if pair.multiplicity == 0
        || !complex_verify::vanishes_at(&result.char_poly, variable, &pair.eigenvalue)
    {
        return Err(VerifyFailure::MatrixMismatch);
    }
    if !pair.eigenvectors.windows(2).all(|w| w[0] <= w[1]) {
        return Err(VerifyFailure::MatrixMismatch);
    }
    for vector in &pair.eigenvectors {
        check_vector(matrix, pair, vector)?;
    }
    check_independence(&pair.eigenvectors)
}

fn check_vector(matrix: &Matrix, pair: &EigenPair, vector: &[Expr]) -> Result<(), VerifyFailure> {
    if vector.len() != matrix.len() || is_zero_vector(vector) {
        return Err(VerifyFailure::MatrixMismatch);
    }
    let Some(first) = vector.iter().find(|entry| !complex_verify::is_zero(entry)) else {
        return Err(VerifyFailure::MatrixMismatch);
    };
    if !complex_verify::equivalent(first, &Expr::int(1)) {
        return Err(VerifyFailure::MatrixMismatch);
    }
    let shifted = shift(matrix, &pair.eigenvalue);
    let column = vector
        .iter()
        .map(|entry| vec![entry.clone()])
        .collect::<Matrix>();
    let Some(product) = multiply(&shifted, &column) else {
        return Err(VerifyFailure::MatrixMismatch);
    };
    if product.iter().flatten().all(complex_verify::is_zero) {
        Ok(())
    } else {
        Err(VerifyFailure::MatrixMismatch)
    }
}

fn check_independence(vectors: &[Vec<Expr>]) -> Result<(), VerifyFailure> {
    if vectors.is_empty() {
        return Ok(());
    }
    let rows = (0..vectors[0].len())
        .map(|index| {
            vectors
                .iter()
                .map(|vector| vector.get(index).cloned().unwrap_or_else(|| Expr::int(0)))
                .collect::<Vec<_>>()
        })
        .collect::<Vec<_>>();
    match rank_by(&rows, complex_verify::is_zero) {
        Some(rank) if rank == vectors.len() => Ok(()),
        _ => Err(VerifyFailure::MatrixMismatch),
    }
}

fn is_zero_vector(vector: &[Expr]) -> bool {
    vector.iter().all(complex_verify::is_zero)
}

fn shift(matrix: &Matrix, eigenvalue: &Expr) -> Matrix {
    matrix
        .iter()
        .enumerate()
        .map(|(row, cells)| {
            cells
                .iter()
                .enumerate()
                .map(|(column, cell)| {
                    if row == column {
                        Expr::add(vec![
                            cell.clone(),
                            Expr::mul(vec![Expr::int(-1), eigenvalue.clone()]),
                        ])
                    } else {
                        cell.clone()
                    }
                })
                .collect()
        })
        .collect()
}

/// Fixtures for integration tests; no solving logic.
#[doc(hidden)]
pub mod fixtures {
    use crate::ast::{Answer, EigenPair, EigenResult, Expr};

    /// Builds an eigendecomposition answer.
    #[must_use]
    pub fn eigen_result(char_poly: Expr, pairs: Vec<EigenPair>) -> Answer {
        Answer::Eigen(EigenResult { char_poly, pairs })
    }

    /// Builds one eigenvalue with its normalized eigenvectors.
    #[must_use]
    pub fn eigen_pair(
        eigenvalue: Expr,
        multiplicity: u8,
        eigenvectors: Vec<Vec<Expr>>,
    ) -> EigenPair {
        EigenPair {
            eigenvalue,
            multiplicity,
            eigenvectors,
        }
    }
}
