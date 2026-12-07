//! Five verified strategies for numeric 2x2 and 3x3 linear systems.
//!
//! Every strategy emits verified intermediate systems, determinants, or
//! augmented matrices; the independent verifier re-derives each one.

#![forbid(unsafe_code)]

use crate::ast::{
    CalcKind, CalcLine, Confidence, Expr, MethodId, Obligation, StepDetail, SymbolId, Unsupported,
};
use crate::num::Rat;

use super::kernels::{KernelOutcome, outcome};
use super::m2_sys_steps;
use super::poly_extract::{num_error, rat_expr};
use super::systems::{
    Dense, Rows, Rref, coefficient_matrix, det, equiv_step, extract, solved_system, system_expr,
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

/// Rewrites every equation into clean `Ax = b` form, skipping no-ops.
pub(crate) fn standard_form(
    current: &Expr,
    vars: &[SymbolId],
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Expr::System(_) = current else {
        return Ok(None);
    };
    let Some(dense) = extract(current, vars)? else {
        return Ok(None);
    };
    let after = system_expr(vars, &dense.rows);
    if after == *current
        || crate::display_ast::expr_to_display(&after)
            == crate::display_ast::expr_to_display(current)
    {
        return Ok(None);
    }
    Ok(Some(equiv_step(after, Vec::new())))
}

/// Gaussian forward phase: augmented matrix plus every row operation to RREF.
pub(crate) fn gaussian_eliminate(
    _current: &Expr,
    problem: &Expr,
    vars: &[SymbolId],
) -> Result<Option<KernelOutcome>, Unsupported> {
    m2_sys_steps::gaussian(problem, vars)
}

/// Back-substitution phase: extract the reduced matrix or conclude.
pub(crate) fn back_substitute(
    current: &Expr,
    problem: &Expr,
    vars: &[SymbolId],
) -> Result<Option<KernelOutcome>, Unsupported> {
    m2_sys_steps::back_substitute(current, problem, vars)
}

/// Substitution: isolates one variable and substitutes it into the rest.
pub(crate) fn substitution(
    current: &Expr,
    problem: &Expr,
    vars: &[SymbolId],
) -> Result<Option<KernelOutcome>, Unsupported> {
    m2_sys_steps::substitution(current, problem, vars)
}

/// Elimination: combines scaled equations to clear one pivot column.
pub(crate) fn elimination(
    current: &Expr,
    problem: &Expr,
    vars: &[SymbolId],
) -> Result<Option<KernelOutcome>, Unsupported> {
    m2_sys_steps::elimination(current, problem, vars)
}

/// Cramer: exact determinants of `A` and every replaced column.
pub(crate) fn cramer(
    _current: &Expr,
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
    let mut lines = vec![det_line("Delta", &matrix, &determinant)];
    let mut args = vec![rat_expr(&determinant)];
    let mut values = Vec::with_capacity(count);
    for column in 0..count {
        let mut replaced = matrix.clone();
        for row in 0..count {
            replaced[row][column] = rhs[row].clone();
        }
        let numerator = det(&replaced)?;
        lines.push(det_line(
            &format!("Delta_{}", column + 1),
            &replaced,
            &numerator,
        ));
        args.push(rat_expr(&numerator));
        values.push(numerator.checked_div(&determinant).map_err(num_error)?);
    }
    let mut result = outcome(
        solved_system(vars, &values),
        Obligation::SystemEquivStep,
        None,
        args,
    );
    result.step.rule = Some("system_cramer");
    result.step.detail = Some(StepDetail::Calculations(lines));
    Ok(Some(result))
}

fn det_line(name: &str, matrix: &[Vec<Rat>], value: &Rat) -> CalcLine {
    CalcLine {
        kind: CalcKind::Det,
        lhs: Some(Expr::sym(name)),
        var: None,
        formula: Some(Expr::det(super::m2_sys_proof::matrix_expr(matrix))),
        chain: vec![rat_expr(value)],
        confidence: Confidence::Proved,
    }
}

/// Matrix inverse: exact adjugate divided by `det(A)`, then `A^-1 * b`.
pub(crate) fn inverse(
    _current: &Expr,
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
            args.push(rat_expr(entry));
        }
        let mut total = Rat::zero();
        for (entry, value) in row.iter().zip(&rhs) {
            let term = entry.checked_mul(value).map_err(num_error)?;
            total = total.checked_add(&term).map_err(num_error)?;
        }
        values.push(total);
    }
    Ok(Some(m2_sys_steps::inverse_outcome(
        solved_system(vars, &values),
        args,
        &matrix,
        &inverse,
    )))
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

/// First pivot with a `+-1` coefficient, falling back to the first nonzero.
pub(crate) fn choose_pivot(rows: &[Vec<Rat>], columns: usize) -> Option<(usize, usize)> {
    for (row_index, row) in rows.iter().enumerate() {
        for (column, value) in row.iter().take(columns).enumerate() {
            if value.is_one() || value.neg_val().is_one() {
                return Some((row_index, column));
            }
        }
    }
    for (row_index, row) in rows.iter().enumerate() {
        for (column, value) in row.iter().take(columns).enumerate() {
            if !value.is_zero() {
                return Some((row_index, column));
            }
        }
    }
    None
}

/// Exact Gauss-Jordan reduction that records every non-trivial row operation.
pub(crate) fn rref_trace(
    mut matrix: Rows,
    columns: usize,
) -> Result<(Rref, Vec<Rows>), Unsupported> {
    let mut trace = Vec::new();
    let mut pivots = Vec::new();
    let mut rank = 0;
    for column in 0..columns {
        let Some(pivot) = (rank..matrix.len()).find(|row| !matrix[*row][column].is_zero()) else {
            continue;
        };
        if pivot != rank {
            matrix.swap(rank, pivot);
            trace.push(matrix.clone());
        }
        let divisor = matrix[rank][column].clone();
        if !divisor.is_one() {
            for value in matrix[rank].iter_mut().skip(column) {
                *value = value.checked_div(&divisor).map_err(num_error)?;
            }
            trace.push(matrix.clone());
        }
        for row in 0..matrix.len() {
            if row == rank || matrix[row][column].is_zero() {
                continue;
            }
            let factor = matrix[row][column].clone();
            for index in column..=columns {
                let term = factor
                    .checked_mul(&matrix[rank][index])
                    .map_err(num_error)?;
                matrix[row][index] = matrix[row][index].checked_sub(&term).map_err(num_error)?;
            }
            trace.push(matrix.clone());
        }
        pivots.push(column);
        rank += 1;
    }
    let inconsistent = matrix
        .iter()
        .any(|row| row[..columns].iter().all(Rat::is_zero) && !row[columns].is_zero());
    Ok((
        Rref {
            matrix,
            pivots,
            inconsistent,
        },
        trace,
    ))
}
