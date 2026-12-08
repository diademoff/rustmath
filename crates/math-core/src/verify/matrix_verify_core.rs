//! Shared exact matrix arithmetic helpers.

#![forbid(unsafe_code)]

use crate::ast::{Expr, MAX_MATRIX_DIM, VerifyFailure};

use super::eval;

pub(super) type Matrix = Vec<Vec<Expr>>;

pub(super) type CheckResult<T> = Result<T, VerifyFailure>;

/// Widest accepted matrix, enough for `[A | I]` and `[A | b]` at 5x5.
pub(super) const MAX_AUGMENTED_WIDTH: usize = 10;

pub(super) fn validate(rows: &[Vec<Expr>]) -> CheckResult<Matrix> {
    if rows.is_empty() || rows.len() > MAX_MATRIX_DIM {
        return Err(VerifyFailure::BudgetExceeded("MAX_MATRIX_DIM"));
    }
    let width = rows[0].len();
    if width == 0 || width > MAX_AUGMENTED_WIDTH {
        return Err(VerifyFailure::BudgetExceeded("MAX_MATRIX_DIM"));
    }
    if rows.iter().any(|row| row.len() != width) {
        return Err(VerifyFailure::MatrixMismatch);
    }
    Ok(rows.to_vec())
}

/// Extracts a literal matrix expression.
pub(super) fn matrix_expr(expr: &Expr) -> CheckResult<Matrix> {
    match expr {
        Expr::Matrix(rows) => validate(rows),
        _ => Err(VerifyFailure::MatrixMismatch),
    }
}

pub(super) fn eval_matrix_expr(expr: &Expr) -> CheckResult<Option<Matrix>> {
    match expr {
        Expr::Matrix(rows) => validate(rows).map(Some),
        Expr::Add(items) => fold_add(items),
        Expr::Mul(items) => fold_mul(items),
        Expr::Pow(base, exponent) => eval_power(base, exponent),
        _ => Ok(None),
    }
}

fn fold_add(items: &[Expr]) -> CheckResult<Option<Matrix>> {
    let mut total: Option<Matrix> = None;
    for item in items {
        let current = eval_matrix_expr(item)?;
        match (&mut total, current) {
            (None, Some(matrix)) => total = Some(matrix),
            (Some(left), Some(right)) if same_shape(left, &right) => {
                add_assign(left, &right);
            }
            (Some(_), Some(_)) => return Ok(None),
            _ => return Ok(None),
        }
    }
    Ok(total)
}

fn fold_mul(items: &[Expr]) -> CheckResult<Option<Matrix>> {
    let mut total = Product::Scalar(Expr::int(1));
    for item in items {
        total = match (total, eval_matrix_expr(item)?) {
            (Product::Scalar(scale), Some(matrix)) => {
                Product::Matrix(scale_matrix(&scale, &matrix))
            }
            (Product::Matrix(left), Some(right)) => {
                let Some(product) = multiply(&left, &right) else {
                    return Ok(None);
                };
                Product::Matrix(product)
            }
            (Product::Matrix(left), None) => Product::Matrix(scale_matrix(item, &left)),
            (Product::Scalar(left), None) => Product::Scalar(Expr::mul(vec![left, item.clone()])),
        };
    }
    match total {
        Product::Matrix(matrix) => Ok(Some(matrix)),
        Product::Scalar(_) => Ok(None),
    }
}

enum Product {
    Scalar(Expr),
    Matrix(Matrix),
}

fn eval_power(base: &Expr, exponent: &Expr) -> CheckResult<Option<Matrix>> {
    let Some(matrix) = eval_matrix_expr(base)? else {
        return Ok(None);
    };
    let Some(power) = int_u32(exponent) else {
        return Ok(None);
    };
    Ok(matrix_power(&matrix, power))
}

pub(super) fn int_u32(expr: &Expr) -> Option<u32> {
    match expr {
        Expr::Int(value) => u32::try_from(value.to_i64()?).ok(),
        Expr::Rat(value) if value.is_integer() => u32::try_from(value.numer().to_i64()?).ok(),
        _ => None,
    }
}

fn same_shape(left: &Matrix, right: &Matrix) -> bool {
    left.len() == right.len() && left.iter().zip(right).all(|(a, b)| a.len() == b.len())
}

fn add_assign(total: &mut Matrix, right: &Matrix) {
    for (row, extra) in total.iter_mut().zip(right) {
        for (cell, addend) in row.iter_mut().zip(extra) {
            *cell = Expr::add(vec![cell.clone(), addend.clone()]);
        }
    }
}

fn scale_matrix(factor: &Expr, matrix: &Matrix) -> Matrix {
    matrix
        .iter()
        .map(|row| {
            row.iter()
                .map(|cell| Expr::mul(vec![factor.clone(), cell.clone()]))
                .collect()
        })
        .collect()
}

/// Multiplies two matrices in the given order.
pub(super) fn multiply(left: &Matrix, right: &Matrix) -> Option<Matrix> {
    if left.is_empty() || right.is_empty() || left[0].len() != right.len() {
        return None;
    }
    let width = right[0].len();
    let mut out = vec![vec![Expr::int(0); width]; left.len()];
    for i in 0..left.len() {
        for j in 0..width {
            let sum = (0..right.len())
                .map(|k| Expr::mul(vec![left[i][k].clone(), right[k][j].clone()]))
                .collect::<Vec<_>>();
            out[i][j] = Expr::add(sum);
        }
    }
    Some(out)
}

fn matrix_power(base: &Matrix, exponent: u32) -> Option<Matrix> {
    let size = base.len();
    let mut result = identity(size);
    let mut square = base.clone();
    let mut power = exponent;
    while power > 0 {
        if power & 1 == 1 {
            result = multiply(&result, &square)?;
        }
        power >>= 1;
        if power > 0 {
            square = multiply(&square, &square)?;
        }
    }
    Some(result)
}

pub(super) fn identity(size: usize) -> Matrix {
    (0..size)
        .map(|i| {
            (0..size)
                .map(|j| Expr::int(if i == j { 1 } else { 0 }))
                .collect()
        })
        .collect()
}

pub(super) fn matrix_equal(left: &Matrix, right: &Matrix) -> bool {
    same_shape(left, right)
        && left
            .iter()
            .zip(right)
            .all(|(a, b)| a.iter().zip(b).all(|(x, y)| eval::eval_diff_is_zero(x, y)))
}

pub(super) fn is_zero(expr: &Expr) -> bool {
    eval::eval_diff_is_zero(expr, &Expr::int(0))
}

pub(super) fn rank_by<F: Fn(&Expr) -> bool>(matrix: &Matrix, zero: F) -> Option<usize> {
    if matrix.is_empty() {
        return None;
    }
    let width = matrix[0].len();
    if matrix.iter().any(|row| row.len() != width) {
        return None;
    }
    for row in matrix {
        for cell in row {
            if !cell.free_symbols().is_empty() && !zero(cell) {
                return None;
            }
        }
    }
    let mut rows = matrix.clone();
    let mut rank = 0;
    let mut column = 0;
    while rank < rows.len() && column < width {
        let Some(pivot) = (rank..rows.len())
            .find(|row| rows[*row][column].free_symbols().is_empty() && !zero(&rows[*row][column]))
        else {
            column += 1;
            continue;
        };
        rows.swap(rank, pivot);
        let pivot_value = rows[rank][column].clone();
        for row in rank + 1..rows.len() {
            if zero(&rows[row][column]) {
                continue;
            }
            eliminate(&mut rows, row, rank, column, &pivot_value)?;
        }
        rank += 1;
        column += 1;
    }
    Some(rank)
}

fn eliminate(
    rows: &mut [Vec<Expr>],
    row: usize,
    pivot_row: usize,
    column: usize,
    pivot: &Expr,
) -> Option<()> {
    if !pivot.free_symbols().is_empty() {
        return None;
    }
    let factor = Expr::mul(vec![
        rows[row][column].clone(),
        Expr::pow(pivot.clone(), Expr::int(-1)),
    ]);
    for index in column..rows[row].len() {
        let term = Expr::mul(vec![factor.clone(), rows[pivot_row][index].clone()]);
        let subtraction = Expr::mul(vec![Expr::int(-1), term]);
        rows[row][index] = Expr::add(vec![rows[row][index].clone(), subtraction]);
    }
    Some(())
}

/// Transposes a rectangular matrix.
pub(super) fn transpose(matrix: &Matrix) -> Matrix {
    let width = matrix.first().map(Vec::len).unwrap_or(0);
    (0..width)
        .map(|column| matrix.iter().map(|row| row[column].clone()).collect())
        .collect()
}

/// Structural exact zero, falling back to algebraic equality for expressions.
pub(super) fn is_zero_expr(expr: &Expr) -> bool {
    match expr {
        Expr::Int(value) => value.is_zero(),
        Expr::Rat(value) => value.is_zero(),
        _ => is_zero(expr),
    }
}

/// Structural exact one.
pub(super) fn is_one(expr: &Expr) -> bool {
    match expr {
        Expr::Int(value) => value.to_i64() == Some(1),
        Expr::Rat(value) => value.is_integer() && value.numer().to_i64() == Some(1),
        _ => is_zero_expr(&Expr::add(vec![expr.clone(), Expr::int(-1)])),
    }
}

/// True when the square matrix is a permutation matrix.
pub(super) fn is_permutation(matrix: &Matrix) -> bool {
    is_permutation_rows(matrix) && is_permutation_rows(&transpose(matrix))
}

fn is_permutation_rows(matrix: &Matrix) -> bool {
    for row in matrix {
        let mut ones = 0;
        for cell in row {
            if is_one(cell) {
                ones += 1;
            } else if !is_zero_expr(cell) {
                return false;
            }
        }
        if ones != 1 {
            return false;
        }
    }
    matrix.len() == matrix.first().map(Vec::len).unwrap_or(0)
}
