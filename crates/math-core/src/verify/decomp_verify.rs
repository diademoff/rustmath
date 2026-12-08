//! Independent exact verification of matrix decompositions.
//!
//! The checker never calls the engine: it reads `A` from the original problem
//! and the emitted factors from `step.args`, then recomputes every required
//! identity with exact matrix arithmetic.

#![forbid(unsafe_code)]

use crate::ast::{Confidence, DecompKind, Expr, FuncKind, RelOp, Step, VerifyFailure};

use super::matrix_verify_core::{
    CheckResult, Matrix, identity, is_one, is_permutation, is_zero, is_zero_expr, matrix_equal,
    matrix_expr, multiply, rank_by, transpose,
};
use super::obligations::VerificationContext;
use super::tcb_gates_v3::decomp_shape_gate_ok;

/// Verifies one decomposition conclusion directly against `step.after`.
pub(super) fn check_decomp(
    ctx: &VerificationContext<'_>,
    step: &Step,
    kind: DecompKind,
) -> CheckResult<Confidence> {
    let matrix = problem_matrix(ctx.original_problem)?;
    let factors = extract_after_factors(&step.after, kind)?;
    if !decomp_shape_gate_ok(
        kind,
        factors.len(),
        step.args.is_empty(),
        step.args == factors,
        true,
    ) {
        return Err(VerifyFailure::MatrixMismatch);
    }
    let ok = match kind {
        DecompKind::Lu => check_lu(&matrix, &factors)?,
        DecompKind::Qr => check_qr(&matrix, &factors)?,
        DecompKind::Nullspace => check_nullspace(&matrix, &factors)?,
        DecompKind::Colspace => check_colspace(&matrix, &factors)?,
    };
    if ok {
        Ok(Confidence::Proved)
    } else {
        Err(VerifyFailure::MatrixMismatch)
    }
}

fn extract_after_factors(after: &Expr, kind: DecompKind) -> CheckResult<Vec<Expr>> {
    let Expr::System(items) = after else {
        return Err(VerifyFailure::MatrixMismatch);
    };
    let mut labels = Vec::with_capacity(items.len());
    let mut values = Vec::with_capacity(items.len());
    for item in items {
        let Expr::Rel(RelOp::Eq, left, right) = item else {
            return Err(VerifyFailure::MatrixMismatch);
        };
        let Expr::Symbol(name) = left.as_ref() else {
            return Err(VerifyFailure::MatrixMismatch);
        };
        if !matches!(right.as_ref(), Expr::Matrix(_)) {
            return Err(VerifyFailure::MatrixMismatch);
        }
        labels.push(name.as_str());
        values.push(right.as_ref().clone());
    }
    let valid_labels = match kind {
        DecompKind::Lu => labels == ["L", "U", "P"],
        DecompKind::Qr => labels == ["Q", "R"],
        DecompKind::Nullspace | DecompKind::Colspace => {
            !labels.is_empty() && labels.iter().all(|name| !name.is_empty())
        }
    };
    if !valid_labels {
        return Err(VerifyFailure::MatrixMismatch);
    }
    Ok(values)
}

fn problem_matrix(problem: &Expr) -> CheckResult<Matrix> {
    match problem {
        Expr::Func(
            FuncKind::Lu | FuncKind::Qr | FuncKind::Nullspace | FuncKind::Colspace,
            args,
        ) => match args.as_slice() {
            [Expr::Matrix(_)] => matrix_expr(&args[0]),
            _ => Err(VerifyFailure::MatrixMismatch),
        },
        Expr::Matrix(_) => matrix_expr(problem),
        _ => Err(VerifyFailure::MatrixMismatch),
    }
}

fn arg_matrix(args: &[Expr], index: usize) -> CheckResult<Matrix> {
    args.get(index)
        .ok_or(VerifyFailure::MatrixMismatch)
        .and_then(matrix_expr)
}

fn is_square(matrix: &Matrix, size: usize) -> bool {
    matrix.len() == size && matrix.iter().all(|row| row.len() == size)
}

fn square(matrix: &Matrix) -> Option<usize> {
    let size = matrix.len();
    (size > 0 && matrix.iter().all(|row| row.len() == size)).then_some(size)
}

fn check_lu(matrix: &Matrix, args: &[Expr]) -> CheckResult<bool> {
    let Some(size) = square(matrix) else {
        return Ok(false);
    };
    let lower = arg_matrix(args, 0)?;
    let upper = arg_matrix(args, 1)?;
    let perm = arg_matrix(args, 2)?;
    if !is_square(&lower, size) || !is_square(&upper, size) || !is_square(&perm, size) {
        return Ok(false);
    }
    for row in 0..size {
        if !is_one(&lower[row][row]) {
            return Ok(false);
        }
        for column in 0..size {
            if column > row && !is_zero_expr(&lower[row][column]) {
                return Ok(false);
            }
            if column < row && !is_zero_expr(&upper[row][column]) {
                return Ok(false);
            }
        }
    }
    if !is_permutation(&perm) {
        return Ok(false);
    }
    let Some(left) = multiply(&perm, matrix) else {
        return Ok(false);
    };
    let Some(right) = multiply(&lower, &upper) else {
        return Ok(false);
    };
    let ok = matrix_equal(&left, &right);
    Ok(ok)
}

fn check_qr(matrix: &Matrix, args: &[Expr]) -> CheckResult<bool> {
    let columns = matrix.first().map(Vec::len).unwrap_or(0);
    if columns == 0 || matrix.is_empty() || matrix.iter().any(|row| row.len() != columns) {
        return Ok(false);
    }
    let q = arg_matrix(args, 0)?;
    let r = arg_matrix(args, 1)?;
    if q.len() != matrix.len() || q.iter().any(|row| row.len() != columns) {
        return Ok(false);
    }
    if r.len() != columns || r.iter().any(|row| row.len() != columns) {
        return Ok(false);
    }
    for (row, cells) in r.iter().enumerate() {
        for cell in cells.iter().take(row) {
            if !is_zero_expr(cell) {
                return Ok(false);
            }
        }
    }
    let transposed = transpose(&q);
    let Some(gram) = multiply(&transposed, &q) else {
        return Ok(false);
    };
    if !matrix_equal(&gram, &identity(columns)) {
        return Ok(false);
    }
    let Some(product) = multiply(&q, &r) else {
        return Ok(false);
    };
    Ok(matrix_equal(&product, matrix))
}

fn check_nullspace(matrix: &Matrix, args: &[Expr]) -> CheckResult<bool> {
    let width = matrix.first().map(Vec::len).unwrap_or(0);
    if width == 0 {
        return Ok(false);
    }
    let Some(rank) = rank_by(matrix, is_zero) else {
        return Ok(false);
    };
    let expected = width.saturating_sub(rank);
    let vectors = column_args(args, width)?;
    if expected == 0 {
        return Ok(vectors.is_empty()
            || (vectors.len() == 1 && vectors[0].iter().all(|row| row.iter().all(is_zero_expr))));
    }
    if vectors.len() != expected {
        return Ok(false);
    }
    for vector in &vectors {
        let Some(product) = multiply(matrix, vector) else {
            return Ok(false);
        };
        if !product.iter().flatten().all(is_zero_expr) {
            return Ok(false);
        }
    }
    Ok(independent(&vectors))
}

fn check_colspace(matrix: &Matrix, args: &[Expr]) -> CheckResult<bool> {
    let Some(rank) = rank_by(matrix, is_zero) else {
        return Ok(false);
    };
    let vectors = column_args(args, matrix.len())?;
    if vectors.len() != rank {
        return Ok(false);
    }
    let Some(width) = matrix.first().map(Vec::len) else {
        return Ok(false);
    };
    for vector in &vectors {
        let is_column = (0..width).any(|column| {
            let candidate: Matrix = matrix.iter().map(|row| vec![row[column].clone()]).collect();
            matrix_equal(vector, &candidate)
        });
        if !is_column {
            return Ok(false);
        }
    }
    Ok(independent(&vectors))
}

fn column_args(args: &[Expr], height: usize) -> CheckResult<Vec<Matrix>> {
    let mut vectors = Vec::with_capacity(args.len());
    for arg in args {
        let vector = matrix_expr(arg)?;
        if vector.len() != height || vector.iter().any(|row| row.len() != 1) {
            return Err(VerifyFailure::MatrixMismatch);
        }
        vectors.push(vector);
    }
    Ok(vectors)
}

fn independent(vectors: &[Matrix]) -> bool {
    if vectors.is_empty() {
        return true;
    }
    let height = vectors[0].len();
    let mut stacked = vec![vec![Expr::int(0); vectors.len()]; height];
    for (column, vector) in vectors.iter().enumerate() {
        for row in 0..height {
            stacked[row][column] = vector[row][0].clone();
        }
    }
    rank_by(&stacked, is_zero) == Some(vectors.len())
}
