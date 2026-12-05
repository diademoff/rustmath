//! Five verified strategies for numeric 2x2 and 3x3 linear systems.
//!
//! Each strategy emits one row-equivalent intermediate system followed by the
//! shared terminal answer step. The independent verifier re-runs RREF on both
//! sides of every intermediate step.

use crate::ast::{Expr, MethodId, Obligation, RelOp, SymbolId, Unsupported};
use crate::num::Rat;

use super::kernels::{KernelOutcome, outcome};
use super::poly_extract::num_error;
use super::systems::{
    Dense, Rows, coefficient_matrix, det, equiv_step, extract, rref, solution_answer,
    solved_system, system_expr,
};

/// True for the five numeric system methods.
pub(crate) fn is_system(method: MethodId) -> bool {
    matches!(
        method,
        MethodId::SystemGaussian
            | MethodId::SystemSubstitution
            | MethodId::SystemElimination
            | MethodId::SystemCramer
            | MethodId::SystemMatrixInverse
    )
}

/// Brings every equation to `left - right = 0` before the row operations.
pub(crate) fn standard_form(
    current: &Expr,
    _vars: &[SymbolId],
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Expr::System(equations) = current else {
        return Ok(None);
    };
    let mut after = Vec::with_capacity(equations.len());
    for equation in equations {
        let Expr::Rel(RelOp::Eq, left, right) = equation else {
            return Ok(None);
        };
        after.push(Expr::rel(
            RelOp::Eq,
            Expr::add(vec![
                left.as_ref().clone(),
                Expr::mul(vec![Expr::int(-1), right.as_ref().clone()]),
            ]),
            Expr::int(0),
        ));
    }
    finish(current, Expr::system(after), Vec::new())
}

/// Gaussian forward phase: one row-echelon rewrite with the selected pivots.
pub(crate) fn gaussian_eliminate(
    current: &Expr,
    problem: &Expr,
    vars: &[SymbolId],
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some(dense) = extract(problem, vars)? else {
        return Ok(None);
    };
    let after = forward_elimination(dense.rows.clone(), vars.len())?;
    let pivots = pivot_columns(&dense.rows, vars.len());
    finish(
        current,
        system_expr(vars, &after),
        pivots
            .into_iter()
            .map(index_expr)
            .collect::<Result<Vec<_>, _>>()?,
    )
}

/// Back-substitution phase: the exact reduced system with solved pivots.
pub(crate) fn back_substitute(
    _current: &Expr,
    problem: &Expr,
    vars: &[SymbolId],
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some(dense) = extract(problem, vars)? else {
        return Ok(None);
    };
    let reduced = rref(dense.rows, vars.len())?;
    if reduced.inconsistent {
        return Ok(None);
    }
    Ok(Some(outcome(
        system_expr(vars, &reduced.matrix),
        Obligation::SystemSubstitution,
        Some(solution_answer(vars, &reduced)?),
        reduced
            .pivots
            .iter()
            .map(|index| index_expr(*index))
            .collect::<Result<Vec<_>, _>>()?,
    )))
}

fn index_expr(index: usize) -> Result<Expr, Unsupported> {
    let value = i64::try_from(index).map_err(|_| Unsupported::OutOfScope("system_too_large"))?;
    Ok(Expr::int(value))
}

fn pivot_columns(rows: &[Vec<Rat>], columns: usize) -> Vec<usize> {
    let mut pivots = Vec::new();
    let mut rank = 0;
    for column in 0..columns {
        if (rank..rows.len()).any(|row| !rows[row][column].is_zero()) {
            pivots.push(column);
            rank += 1;
        }
    }
    pivots
}

/// Substitution: isolates one variable and substitutes it into the others.
pub(crate) fn substitution(
    current: &Expr,
    problem: &Expr,
    vars: &[SymbolId],
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some(dense) = extract(problem, vars)? else {
        return Ok(None);
    };
    let count = vars.len();
    let Some(pivot_row) = dense
        .rows
        .iter()
        .position(|row| row[..count].iter().any(|value| !value.is_zero()))
    else {
        return Ok(None);
    };
    let Some(column) = (0..count).find(|index| !dense.rows[pivot_row][*index].is_zero()) else {
        return Ok(None);
    };
    let pivot = dense.rows[pivot_row][column].clone();
    let mut after = Vec::with_capacity(dense.rows.len());
    let mut isolated = Vec::with_capacity(count + 1);
    for value in &dense.rows[pivot_row] {
        isolated.push(value.checked_div(&pivot).map_err(num_error)?);
    }
    for (index, row) in dense.rows.iter().enumerate() {
        if index == pivot_row {
            after.push(isolated.clone());
            continue;
        }
        let scale = row[column].checked_div(&pivot).map_err(num_error)?;
        let mut reduced = Vec::with_capacity(count + 1);
        for position in 0..=count {
            let term = scale
                .checked_mul(&dense.rows[pivot_row][position])
                .map_err(num_error)?;
            reduced.push(row[position].checked_sub(&term).map_err(num_error)?);
        }
        after.push(reduced);
    }
    finish(current, system_expr(vars, &after), Vec::new())
}

/// Elimination: forward elimination to a row-echelon system.
pub(crate) fn elimination(
    current: &Expr,
    problem: &Expr,
    vars: &[SymbolId],
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some(dense) = extract(problem, vars)? else {
        return Ok(None);
    };
    let after = forward_elimination(dense.rows.clone(), vars.len())?;
    if after == dense.rows {
        return Ok(None);
    }
    finish(current, system_expr(vars, &after), Vec::new())
}

fn forward_elimination(mut matrix: Rows, columns: usize) -> Result<Rows, Unsupported> {
    let mut rank = 0;
    for column in 0..columns {
        let Some(pivot) = (rank..matrix.len()).find(|row| !matrix[*row][column].is_zero()) else {
            continue;
        };
        matrix.swap(rank, pivot);
        for row in rank + 1..matrix.len() {
            if matrix[row][column].is_zero() {
                continue;
            }
            let factor = matrix[row][column]
                .checked_div(&matrix[rank][column])
                .map_err(num_error)?;
            for index in column..=columns {
                let term = factor
                    .checked_mul(&matrix[rank][index])
                    .map_err(num_error)?;
                matrix[row][index] = matrix[row][index].checked_sub(&term).map_err(num_error)?;
            }
        }
        rank += 1;
    }
    Ok(matrix)
}

/// Cramer: exact determinants of `A` and every replaced column.
pub(crate) fn cramer(
    current: &Expr,
    problem: &Expr,
    vars: &[SymbolId],
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some(dense) = extract(problem, vars)? else {
        return Ok(None);
    };
    let count = vars.len();
    if dense.rows.len() != count {
        return Ok(None);
    }
    let matrix = coefficient_matrix(&dense);
    let rhs = rhs_column(&dense);
    let determinant = det(&matrix)?;
    if determinant.is_zero() {
        return Ok(None);
    }
    let mut args = Vec::with_capacity(count + 1);
    args.push(super::poly_extract::rat_expr(&determinant));
    let mut values = Vec::with_capacity(count);
    for column in 0..count {
        let mut replaced = matrix.clone();
        for row in 0..count {
            replaced[row][column] = rhs[row].clone();
        }
        let numerator = det(&replaced)?;
        args.push(super::poly_extract::rat_expr(&numerator));
        values.push(numerator.checked_div(&determinant).map_err(num_error)?);
    }
    finish(current, solved_system(vars, &values), args)
}

/// Matrix inverse: exact cofactor/adjugate divided by `det(A)`.
pub(crate) fn inverse(
    current: &Expr,
    problem: &Expr,
    vars: &[SymbolId],
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some(dense) = extract(problem, vars)? else {
        return Ok(None);
    };
    let count = vars.len();
    if dense.rows.len() != count {
        return Ok(None);
    }
    let matrix = coefficient_matrix(&dense);
    let rhs = rhs_column(&dense);
    let determinant = det(&matrix)?;
    if determinant.is_zero() {
        return Ok(None);
    }
    let inverse = inverse_matrix(&matrix, &determinant)?;
    let mut values = Vec::with_capacity(count);
    let mut args = Vec::with_capacity(count * count);
    for row in &inverse {
        for entry in row {
            args.push(super::poly_extract::rat_expr(entry));
        }
        let mut total = Rat::zero();
        for (entry, value) in row.iter().zip(&rhs) {
            let term = entry.checked_mul(value).map_err(num_error)?;
            total = total.checked_add(&term).map_err(num_error)?;
        }
        values.push(total);
    }
    finish(current, solved_system(vars, &values), args)
}

fn inverse_matrix(matrix: &[Vec<Rat>], determinant: &Rat) -> Result<Vec<Vec<Rat>>, Unsupported> {
    let size = matrix.len();
    let mut inverse = vec![vec![Rat::zero(); size]; size];
    for (row, values) in inverse.iter_mut().enumerate() {
        for (column, slot) in values.iter_mut().enumerate() {
            let minor = matrix
                .iter()
                .enumerate()
                .filter(|(index, _)| *index != column)
                .map(|(_, values)| {
                    values
                        .iter()
                        .enumerate()
                        .filter(|(index, _)| *index != row)
                        .map(|(_, value)| value.clone())
                        .collect::<Vec<_>>()
                })
                .collect::<Vec<_>>();
            let sign = if (row + column).is_multiple_of(2) {
                1
            } else {
                -1
            };
            let cofactor = det(&minor)?
                .checked_mul(&Rat::from_i64(sign))
                .map_err(num_error)?;
            *slot = cofactor.checked_div(determinant).map_err(num_error)?;
        }
    }
    Ok(inverse)
}

fn rhs_column(dense: &Dense) -> Vec<Rat> {
    let width = dense.vars.len();
    dense.rows.iter().map(|row| row[width].clone()).collect()
}

fn finish(
    current: &Expr,
    after: Expr,
    args: Vec<Expr>,
) -> Result<Option<KernelOutcome>, Unsupported> {
    if after == *current {
        return Ok(None);
    }
    Ok(Some(equiv_step(after, args)))
}
