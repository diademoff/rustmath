//! Independent matrix and vector verifier dispatch.

#![forbid(unsafe_code)]

use crate::ast::{Answer, Confidence, Expr, MatrixCheckKind, Obligation, Step, VerifyFailure};

use super::eval;
use super::matrix_verify_core::{
    CheckResult, Matrix, eval_matrix_expr, identity, int_u32, is_zero, matrix_equal, matrix_expr,
    multiply, rank_by, validate,
};
use super::matrix_verify_eigen;
use super::matrix_verify_vector;
use super::obligations::VerificationContext;

/// Checks that the final answer matches an M4 certificate step.
pub(super) fn check_m4_answer(
    obligation: &Obligation,
    answer: &Answer,
    after: &Expr,
) -> Option<VerifyFailure> {
    match obligation {
        Obligation::ComplexIdentity { check_polar } => match answer {
            Answer::Expr(value) if !check_polar && eval::equivalent(value, after) => None,
            Answer::Complex(_) if *check_polar => None,
            _ => Some(VerifyFailure::ComplexMismatch),
        },
        Obligation::CombinatoricsCheck => match answer {
            Answer::Expr(value) if eval::equivalent(value, after) => None,
            _ => Some(VerifyFailure::CombinatoricsMismatch),
        },
        Obligation::MatrixCheck { kind } => check_matrix_answer(*kind, answer, after),
        _ => Some(VerifyFailure::NonZeroResidual),
    }
}

/// Checks that the final answer matches a matrix certificate step.
pub(super) fn check_matrix_answer(
    kind: MatrixCheckKind,
    answer: &Answer,
    after: &Expr,
) -> Option<VerifyFailure> {
    match (kind, answer) {
        (MatrixCheckKind::Eigen, Answer::Eigen(_)) => None,
        (MatrixCheckKind::Eigen, _) => Some(VerifyFailure::MatrixMismatch),
        (_, Answer::Expr(value)) if eval::equivalent(value, after) => None,
        _ => Some(VerifyFailure::MatrixMismatch),
    }
}

pub(super) fn check_matrix(
    ctx: &VerificationContext<'_>,
    step: &Step,
    kind: MatrixCheckKind,
) -> Result<Confidence, VerifyFailure> {
    let ok = match kind {
        MatrixCheckKind::Arithmetic => check_arithmetic(ctx, step)?,
        MatrixCheckKind::Determinant => check_determinant(ctx, step)?,
        MatrixCheckKind::Inverse => check_inverse(ctx, step)?,
        MatrixCheckKind::Rank => check_rank(ctx, step)?,
        MatrixCheckKind::Eigen => return matrix_verify_eigen::check_eigen(ctx, step),
        MatrixCheckKind::VectorDot => matrix_verify_vector::check_dot(step)?,
        MatrixCheckKind::VectorCross => matrix_verify_vector::check_cross(step)?,
        MatrixCheckKind::VectorNorm => matrix_verify_vector::check_norm(step)?,
    };
    if ok {
        Ok(Confidence::Proved)
    } else {
        Err(VerifyFailure::MatrixMismatch)
    }
}

fn check_arithmetic(ctx: &VerificationContext<'_>, step: &Step) -> CheckResult<bool> {
    let Some(left) = arithmetic_operand(ctx, &step.before)? else {
        return Ok(false);
    };
    let Some(right) = eval_matrix_expr(&step.after)? else {
        return Ok(false);
    };
    Ok(matrix_equal(&left, &right))
}

/// Reads the step operand, falling back to the original matrix expression when
/// canonicalization collapsed an all-zero matrix sum into a scalar `0`.
fn arithmetic_operand(ctx: &VerificationContext<'_>, before: &Expr) -> CheckResult<Option<Matrix>> {
    if let Some(matrix) = eval_matrix_expr(before)? {
        return Ok(Some(matrix));
    }
    eval_matrix_expr(ctx.original_problem)
}

fn check_determinant(ctx: &VerificationContext<'_>, step: &Step) -> CheckResult<bool> {
    let matrix = determinant_matrix(ctx, step)?;
    let Some(value) = determinant(&matrix) else {
        return Ok(false);
    };
    Ok(eval::eval_diff_is_zero(&value, &step.after))
}

fn determinant_matrix(ctx: &VerificationContext<'_>, step: &Step) -> CheckResult<Matrix> {
    if let Expr::Det(inner) = &step.before {
        return matrix_expr(inner);
    }
    if let Some(matrix) = eval_matrix_expr(&step.before)? {
        return Ok(matrix);
    }
    if let Expr::Det(inner) = ctx.original_problem {
        return matrix_expr(inner);
    }
    if let Some(matrix) = arg_matrix(step) {
        return Ok(matrix);
    }
    Err(VerifyFailure::MatrixMismatch)
}

fn arg_matrix(step: &Step) -> Option<Matrix> {
    step.args.first().and_then(|expr| matrix_expr(expr).ok())
}

/// Laplace expansion determinant.
pub(super) fn determinant(matrix: &Matrix) -> Option<Expr> {
    if matrix.is_empty() || matrix.len() != matrix[0].len() {
        return None;
    }
    determinant_recursive(matrix)
}

fn determinant_recursive(matrix: &Matrix) -> Option<Expr> {
    let size = matrix.len();
    if size == 1 {
        return Some(matrix[0][0].clone());
    }
    let mut terms = Vec::new();
    for column in 0..size {
        let minor = minor_matrix(matrix, column);
        let value = determinant_recursive(&minor)?;
        let mut factors = vec![matrix[0][column].clone(), value];
        if column % 2 == 1 {
            factors.insert(0, Expr::int(-1));
        }
        terms.push(Expr::mul(factors));
    }
    Some(Expr::add(terms))
}

fn minor_matrix(matrix: &Matrix, skip_column: usize) -> Matrix {
    matrix
        .iter()
        .skip(1)
        .map(|row| {
            row.iter()
                .enumerate()
                .filter(|(column, _)| *column != skip_column)
                .map(|(_, cell)| cell.clone())
                .collect()
        })
        .collect()
}

fn check_inverse(ctx: &VerificationContext<'_>, step: &Step) -> CheckResult<bool> {
    if let Some(result) = extraction_inverse(ctx, step)? {
        return Ok(result);
    }
    let (left, right) = inverse_operands(step)?;
    is_inverse_pair(&left, &right)
}

/// Verifies the final Gauss-Jordan extraction `[I | A^-1] -> A^-1`.
fn extraction_inverse(ctx: &VerificationContext<'_>, step: &Step) -> CheckResult<Option<bool>> {
    let Ok(before) = matrix_expr(&step.before) else {
        return Ok(None);
    };
    let size = before.len();
    if before.iter().any(|row| row.len() != 2 * size) {
        return Ok(None);
    }
    let left: Matrix = before.iter().map(|row| row[..size].to_vec()).collect();
    let right: Matrix = before.iter().map(|row| row[size..].to_vec()).collect();
    let identity = identity(size);
    if !matrix_equal(&left, &identity) {
        return Ok(None);
    }
    let Ok(after) = matrix_expr(&step.after) else {
        return Ok(Some(false));
    };
    if !matrix_equal(&right, &after) {
        return Ok(Some(false));
    }
    let Some(original) = original_inverse_matrix(ctx, step) else {
        return Ok(Some(false));
    };
    is_inverse_pair(&original, &right).map(Some)
}

fn original_inverse_matrix(ctx: &VerificationContext<'_>, step: &Step) -> Option<Matrix> {
    if let Expr::Matrix(rows) = ctx.original_problem
        && let Ok(matrix) = validate(rows)
    {
        return Some(matrix);
    }
    arg_matrix(step)
}

fn is_inverse_pair(left: &Matrix, right: &Matrix) -> CheckResult<bool> {
    if left.is_empty()
        || right.is_empty()
        || left.len() != left[0].len()
        || right.len() != left.len()
    {
        return Ok(false);
    }
    let (Some(forward), Some(backward)) = (multiply(left, right), multiply(right, left)) else {
        return Ok(false);
    };
    let identity = identity(left.len());
    Ok(matrix_equal(&forward, &identity) && matrix_equal(&backward, &identity))
}

fn inverse_operands(step: &Step) -> CheckResult<(Matrix, Matrix)> {
    if step.args.len() >= 2 {
        return Ok((matrix_expr(&step.args[0])?, matrix_expr(&step.args[1])?));
    }
    Ok((matrix_expr(&step.before)?, matrix_expr(&step.after)?))
}

fn check_rank(ctx: &VerificationContext<'_>, step: &Step) -> CheckResult<bool> {
    let Some(matrix) = rank_matrix(ctx, step)? else {
        return Ok(false);
    };
    let Some(expected) = int_u32(&step.after) else {
        return Ok(false);
    };
    let Some(actual) = rank_by(&matrix, is_zero) else {
        return Ok(false);
    };
    Ok(actual == usize::try_from(expected).unwrap_or(usize::MAX))
}

fn rank_matrix(ctx: &VerificationContext<'_>, step: &Step) -> CheckResult<Option<Matrix>> {
    if let Some(matrix) = eval_matrix_expr(&step.before)? {
        return Ok(Some(matrix));
    }
    if let Expr::Matrix(rows) = ctx.original_problem {
        return validate(rows).map(Some);
    }
    Ok(arg_matrix(step))
}

/// Extracts the operand matrix for rank/eigen steps.
pub(super) fn matrix_from_step(ctx: &VerificationContext<'_>, step: &Step) -> CheckResult<Matrix> {
    if let Some(matrix) = eval_matrix_expr(&step.before)? {
        return Ok(matrix);
    }
    if let Expr::Matrix(rows) = ctx.original_problem {
        return validate(rows);
    }
    if let Some(matrix) = arg_matrix(step) {
        return Ok(matrix);
    }
    Err(VerifyFailure::MatrixMismatch)
}
