//! Five verified strategies for numeric 2x2 and 3x3 linear systems.
//!
//! Every strategy emits verified intermediate systems, determinants, or
//! augmented matrices; the independent verifier re-derives each one.

#![forbid(unsafe_code)]

use crate::ast::{
    CalcKind, CalcLine, Confidence, Expr, MethodId, Obligation, StepDetail, StepKind, SymbolId,
    Unsupported,
};
use crate::num::Rat;

use super::eval_chain;
use super::kernels::{KernelOutcome, KernelStep, outcome};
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
    let mut ratio_lines = Vec::with_capacity(count);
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
        let value = numerator.checked_div(&determinant).map_err(num_error)?;
        ratio_lines.push(ratio_line(vars, column, &numerator, &determinant, &value));
        values.push(value);
    }
    let mut result = outcome(
        solved_system(vars, &values),
        Obligation::SystemEquivStep,
        None,
        args,
    );
    result.step.rule = Some("system_cramer");
    result.step.detail = Some(StepDetail::Calculations(lines));
    result.extra_steps.push((
        None,
        KernelStep {
            after: result.step.after.clone(),
            obligation: Obligation::ExprIdentity,
            args: Vec::new(),
            kind: StepKind::Conclusion,
            rule: None,
            detail: Some(StepDetail::Calculations(ratio_lines)),
            substeps: Vec::new(),
        },
    ));
    Ok(Some(result))
}

/// `x = Delta_1 / Delta = ...` with every arithmetic stage shown.
fn ratio_line(
    vars: &[SymbolId],
    column: usize,
    numerator: &Rat,
    denominator: &Rat,
    value: &Rat,
) -> CalcLine {
    let quotient = Expr::mul(vec![
        rat_expr(numerator),
        Expr::pow(rat_expr(denominator), Expr::int(-1)),
    ]);
    CalcLine {
        kind: CalcKind::ExprChain,
        lhs: vars.get(column).cloned().map(Expr::Symbol),
        var: None,
        formula: None,
        chain: eval_chain::arith_eval_chain(&quotient, &rat_expr(value)),
        confidence: Confidence::Proved,
    }
}

fn det_line(name: &str, matrix: &[Vec<Rat>], value: &Rat) -> CalcLine {
    let chain = match determinant_expansion(matrix) {
        Some(expansion) => eval_chain::arith_eval_chain(&expansion, &rat_expr(value)),
        None => vec![rat_expr(value)],
    };
    CalcLine {
        kind: CalcKind::Det,
        lhs: Some(Expr::sym(name)),
        var: None,
        formula: Some(Expr::det(super::m2_sys_proof::matrix_expr(matrix))),
        chain,
        confidence: Confidence::Proved,
    }
}

/// Cofactor expansion of a 2x2 or 3x3 numeric matrix, or `None`.
fn determinant_expansion(matrix: &[Vec<Rat>]) -> Option<Expr> {
    match matrix.len() {
        2 => Some(Expr::add(vec![
            Expr::mul(vec![entry(matrix, 0, 0)?, entry(matrix, 1, 1)?]),
            Expr::mul(vec![
                Expr::int(-1),
                entry(matrix, 0, 1)?,
                entry(matrix, 1, 0)?,
            ]),
        ])),
        3 => Some(Expr::add(vec![
            Expr::mul(vec![entry(matrix, 0, 0)?, minor(matrix, [1, 2], [1, 2])?]),
            Expr::mul(vec![
                Expr::int(-1),
                entry(matrix, 0, 1)?,
                minor(matrix, [1, 2], [0, 2])?,
            ]),
            Expr::mul(vec![entry(matrix, 0, 2)?, minor(matrix, [1, 2], [0, 1])?]),
        ])),
        _ => None,
    }
}

fn minor(matrix: &[Vec<Rat>], rows: [usize; 2], columns: [usize; 2]) -> Option<Expr> {
    Some(Expr::add(vec![
        Expr::mul(vec![
            entry(matrix, rows[0], columns[0])?,
            entry(matrix, rows[1], columns[1])?,
        ]),
        Expr::mul(vec![
            Expr::int(-1),
            entry(matrix, rows[0], columns[1])?,
            entry(matrix, rows[1], columns[0])?,
        ]),
    ]))
}

fn entry(matrix: &[Vec<Rat>], row: usize, column: usize) -> Option<Expr> {
    Some(rat_expr(matrix.get(row)?.get(column)?))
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
