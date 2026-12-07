//! Raw cellwise expansion of matrix arithmetic expressions.
//!
//! Cells stay unevaluated (`1*2 + 3*4`) so the didactic step differs from the
//! evaluated result while the `MatrixCheck` verifier recomputes both sides.

#![forbid(unsafe_code)]

use crate::ast::{Expr, Unsupported};

use super::matrix_ops::{self, Matrix};

const MAX_CELL_DEPTH: usize = 32;
const MAX_CELL_POWER: u32 = 8;

/// Expands matrix arithmetic into an unevaluated cell matrix.
pub(crate) fn cellwise(expr: &Expr, depth: usize) -> Result<Option<Matrix>, Unsupported> {
    if depth > MAX_CELL_DEPTH {
        return Ok(None);
    }
    let next = depth + 1;
    match expr {
        Expr::Matrix(rows) => matrix_ops::validate(rows).map(Some),
        Expr::Add(items) => fold_add(items, next),
        Expr::Mul(items) => fold_mul(items, next),
        Expr::Pow(base, exponent) => power_cells(base, exponent, next),
        _ => Ok(None),
    }
}

fn fold_add(items: &[Expr], depth: usize) -> Result<Option<Matrix>, Unsupported> {
    let mut total: Option<Matrix> = None;
    for item in items {
        let Some(current) = cellwise(item, depth)? else {
            return Ok(None);
        };
        total = match total {
            None => Some(current),
            Some(left) => Some(matrix_ops::add(&left, &current)?),
        };
    }
    Ok(total)
}

enum Product {
    Scalar(Expr),
    Matrix(Matrix),
}

fn fold_mul(items: &[Expr], depth: usize) -> Result<Option<Matrix>, Unsupported> {
    let mut total = Product::Scalar(Expr::int(1));
    for item in items {
        total = match (total, cellwise(item, depth)?) {
            (Product::Scalar(factor), Some(matrix)) => {
                Product::Matrix(matrix_ops::scale(&factor, &matrix))
            }
            (Product::Matrix(left), Some(right)) => {
                Product::Matrix(matrix_ops::multiply(&left, &right)?)
            }
            (Product::Matrix(left), None) => Product::Matrix(matrix_ops::scale(item, &left)),
            (Product::Scalar(left), None) => Product::Scalar(Expr::mul(vec![left, item.clone()])),
        };
    }
    match total {
        Product::Matrix(matrix) => Ok(Some(matrix)),
        Product::Scalar(_) => Ok(None),
    }
}

fn power_cells(base: &Expr, exponent: &Expr, depth: usize) -> Result<Option<Matrix>, Unsupported> {
    let Some(matrix) = cellwise(base, depth)? else {
        return Ok(None);
    };
    let Some(power) = as_u32(exponent) else {
        return Ok(None);
    };
    if power > MAX_CELL_POWER {
        return Ok(None);
    }
    matrix_ops::square(&matrix)?;
    let mut result = matrix_ops::identity(matrix.len());
    for _ in 0..power {
        result = matrix_ops::multiply(&result, &matrix)?;
    }
    Ok(Some(result))
}

fn as_u32(expr: &Expr) -> Option<u32> {
    match expr {
        Expr::Int(value) => u32::try_from(value.to_i64()?).ok(),
        Expr::Rat(value) if value.is_integer() => u32::try_from(value.numer().to_i64()?).ok(),
        _ => None,
    }
}
