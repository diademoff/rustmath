//! Exact matrix arithmetic, determinant, inverse and rank.

#![forbid(unsafe_code)]

use crate::ast::{Expr, MAX_MATRIX_DIM, Unsupported};
use crate::canon::canon;

/// Rectangular matrix of exact expressions.
pub(crate) type Matrix = Vec<Vec<Expr>>;

const DIM: &str = "matrix_dim_or_nesting";
const SINGULAR: &str = "singular_matrix";

fn dim_error() -> Unsupported {
    Unsupported::OutOfScope(DIM)
}

/// Validates a rectangular `1..=MAX_MATRIX_DIM` matrix.
pub(crate) fn validate(rows: &[Vec<Expr>]) -> Result<Matrix, Unsupported> {
    if rows.is_empty() || rows.len() > MAX_MATRIX_DIM {
        return Err(dim_error());
    }
    let width = rows[0].len();
    if width == 0 || width > MAX_MATRIX_DIM || rows.iter().any(|row| row.len() != width) {
        return Err(dim_error());
    }
    Ok(rows.to_vec())
}

/// Returns the dimension of a square matrix.
pub(crate) fn square(matrix: &Matrix) -> Result<usize, Unsupported> {
    let size = matrix.len();
    if size == 0 || size > MAX_MATRIX_DIM || matrix.iter().any(|row| row.len() != size) {
        return Err(dim_error());
    }
    Ok(size)
}

/// Returns true when a canonical expression is exact zero.
pub(crate) fn is_zero(expr: &Expr) -> Result<bool, Unsupported> {
    let value = canon(expr)?;
    match &value {
        Expr::Int(number) if number.is_zero() => return Ok(true),
        Expr::Rat(number) if number.is_zero() => return Ok(true),
        _ => {}
    }
    if value.free_symbols().is_empty()
        && let Ok(complex) = super::complex::eval(&value, 0)
    {
        return Ok(complex.re.is_zero() && complex.im.is_zero());
    }
    Ok(false)
}

fn negate(expr: &Expr) -> Expr {
    Expr::mul(vec![Expr::int(-1), expr.clone()])
}

/// Adds two matrices of equal shape.
pub(crate) fn add(left: &Matrix, right: &Matrix) -> Result<Matrix, Unsupported> {
    if !same_shape(left, right) {
        return Err(dim_error());
    }
    Ok(left
        .iter()
        .zip(right)
        .map(|(a, b)| {
            a.iter()
                .zip(b)
                .map(|(x, y)| Expr::add(vec![x.clone(), y.clone()]))
                .collect()
        })
        .collect())
}

fn same_shape(left: &Matrix, right: &Matrix) -> bool {
    left.len() == right.len() && left.iter().zip(right).all(|(a, b)| a.len() == b.len())
}

/// Multiplies a matrix by a scalar expression on the left.
pub(crate) fn scale(factor: &Expr, matrix: &Matrix) -> Matrix {
    matrix
        .iter()
        .map(|row| {
            row.iter()
                .map(|cell| Expr::mul(vec![factor.clone(), cell.clone()]))
                .collect()
        })
        .collect()
}

/// Multiplies two matrices in the given fixed order.
pub(crate) fn multiply(left: &Matrix, right: &Matrix) -> Result<Matrix, Unsupported> {
    if left.is_empty() || right.is_empty() || left[0].len() != right.len() {
        return Err(dim_error());
    }
    let width = right[0].len();
    let mut out = vec![vec![Expr::int(0); width]; left.len()];
    for (index, row) in left.iter().enumerate() {
        for column in 0..width {
            let terms = (0..right.len())
                .map(|k| Expr::mul(vec![row[k].clone(), right[k][column].clone()]))
                .collect::<Vec<_>>();
            out[index][column] = Expr::add(terms);
        }
    }
    Ok(out)
}

/// Returns the identity matrix of the given size.
pub(crate) fn identity(size: usize) -> Matrix {
    (0..size)
        .map(|row| {
            (0..size)
                .map(|column| Expr::int(if row == column { 1 } else { 0 }))
                .collect()
        })
        .collect()
}

/// Raises a square matrix to an integer power, delegating negatives to inverse.
pub(crate) fn power(matrix: &Matrix, exponent: i64) -> Result<Matrix, Unsupported> {
    square(matrix)?;
    if exponent < 0 {
        let inverted = inverse(matrix)?;
        return power_positive(&inverted, exponent.unsigned_abs());
    }
    power_positive(matrix, exponent.unsigned_abs())
}

fn power_positive(matrix: &Matrix, exponent: u64) -> Result<Matrix, Unsupported> {
    let mut result = identity(matrix.len());
    let mut square = matrix.clone();
    let mut remaining = exponent;
    while remaining > 0 {
        if remaining & 1 == 1 {
            result = multiply(&result, &square)?;
        }
        remaining >>= 1;
        if remaining > 0 {
            square = multiply(&square, &square)?;
        }
    }
    Ok(result)
}

/// Laplace expansion determinant.
pub(crate) fn determinant(matrix: &Matrix) -> Result<Expr, Unsupported> {
    let size = square(matrix)?;
    if size == 1 {
        return Ok(matrix[0][0].clone());
    }
    let mut terms = Vec::new();
    for column in 0..size {
        let minor = minor(matrix, column);
        let value = determinant(&minor)?;
        let mut factors = vec![matrix[0][column].clone(), value];
        if column % 2 == 1 {
            factors.insert(0, Expr::int(-1));
        }
        terms.push(Expr::mul(factors));
    }
    Ok(Expr::add(terms))
}

fn minor(matrix: &Matrix, skip: usize) -> Matrix {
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

/// Reduced row echelon form over exact expressions.
pub(crate) fn rref(matrix: &Matrix) -> Result<Matrix, Unsupported> {
    let Some(width) = matrix.first().map(Vec::len) else {
        return Err(dim_error());
    };
    if matrix.iter().any(|row| row.len() != width) {
        return Err(dim_error());
    }
    let mut rows = matrix.clone();
    let mut pivot = 0usize;
    for column in 0..width {
        if pivot == rows.len() {
            break;
        }
        let Some(found) = find_pivot(&rows, pivot, column)? else {
            continue;
        };
        rows.swap(pivot, found);
        let value = rows[pivot][column].clone();
        normalize_row(&mut rows[pivot], &value)?;
        for index in 0..rows.len() {
            if index != pivot {
                eliminate(&mut rows, index, pivot, column)?;
            }
        }
        pivot += 1;
    }
    Ok(rows)
}

fn find_pivot(
    rows: &[Vec<Expr>],
    start: usize,
    column: usize,
) -> Result<Option<usize>, Unsupported> {
    for (index, row) in rows.iter().enumerate().skip(start) {
        if !is_zero(&row[column])? {
            return Ok(Some(index));
        }
    }
    Ok(None)
}

fn normalize_row(row: &mut [Expr], pivot: &Expr) -> Result<(), Unsupported> {
    let inverse = Expr::pow(pivot.clone(), Expr::int(-1));
    for cell in row {
        *cell = canon(&Expr::mul(vec![cell.clone(), inverse.clone()]))?;
    }
    Ok(())
}

fn eliminate(
    rows: &mut [Vec<Expr>],
    target: usize,
    pivot_row: usize,
    column: usize,
) -> Result<(), Unsupported> {
    let factor = rows[target][column].clone();
    if is_zero(&factor)? {
        return Ok(());
    }
    let pivot_values = rows[pivot_row].clone();
    for (index, pivot) in pivot_values.iter().enumerate() {
        let term = Expr::mul(vec![factor.clone(), pivot.clone()]);
        rows[target][index] = canon(&Expr::add(vec![rows[target][index].clone(), negate(&term)]))?;
    }
    rows[target][column] = Expr::int(0);
    Ok(())
}

/// Ranks a matrix by exact row reduction.
pub(crate) fn rank(matrix: &Matrix) -> Result<usize, Unsupported> {
    let reduced = rref(matrix)?;
    let mut rank = 0usize;
    for row in &reduced {
        let mut nonzero = false;
        for cell in row {
            if !is_zero(cell)? {
                nonzero = true;
                break;
            }
        }
        if nonzero {
            rank += 1;
        }
    }
    Ok(rank)
}

/// Exact Gauss-Jordan inverse of a square matrix.
pub(crate) fn inverse(matrix: &Matrix) -> Result<Matrix, Unsupported> {
    let size = square(matrix)?;
    if is_zero(&determinant(matrix)?)? {
        return Err(Unsupported::OutOfScope(SINGULAR));
    }
    let mut augmented = matrix.clone();
    for (index, row) in augmented.iter_mut().enumerate() {
        for column in 0..size {
            row.push(Expr::int(if index == column { 1 } else { 0 }));
        }
    }
    let reduced = rref(&augmented)?;
    let mut inverse = vec![vec![Expr::int(0); size]; size];
    for (row, cells) in reduced.iter().enumerate() {
        for column in 0..size {
            let target = Expr::int(if row == column { 1 } else { 0 });
            if !is_zero(&Expr::add(vec![cells[column].clone(), negate(&target)]))? {
                return Err(Unsupported::OutOfScope(SINGULAR));
            }
            inverse[row][column] = cells[size + column].clone();
        }
    }
    Ok(inverse)
}
