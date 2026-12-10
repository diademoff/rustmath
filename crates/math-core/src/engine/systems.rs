//! Exact rational linear-system kernels shared by the five system methods.
//!
//! The engine extracts a dense augmented matrix `[A|b]`, runs exact rational
//! Gauss-Jordan elimination and renders intermediate systems as `Expr::System`
//! values. Every emitted step is re-checked independently by `verify`.

use std::collections::{BTreeMap, BTreeSet};

use crate::ast::{
    Answer, BaseSet, Completeness, Expr, MethodId, Obligation, PhaseId, RelOp, SymbolId,
    Unsupported,
};
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;

use super::kernels::{KernelOutcome, outcome};
use super::poly_extract::{num_error, rat_expr};
use super::systems_methods;

/// Dense augmented rows: `[a_0 ... a_{n-1} | b]`.
pub(crate) type Rows = Vec<Vec<Rat>>;

/// One numeric system with its ordered unknowns.
pub(crate) struct Dense {
    pub(crate) vars: Vec<SymbolId>,
    pub(crate) rows: Rows,
}

/// Row-reduced form together with pivot columns and inconsistency flag.
pub(crate) struct Rref {
    pub(crate) matrix: Rows,
    pub(crate) pivots: Vec<usize>,
    pub(crate) inconsistent: bool,
}

/// Dispatches one named system kernel.
pub(crate) fn named(
    name: &str,
    current: &Expr,
    problem: &Expr,
    vars: &[SymbolId],
) -> Result<Option<KernelOutcome>, Unsupported> {
    match name {
        "system_gaussian_rref" => systems_methods::gaussian_eliminate(current, problem, vars),
        "system_substitution" => systems_methods::substitution(current, problem, vars),
        "system_elimination" => systems_methods::elimination(current, problem, vars),
        "system_cramer" => systems_methods::cramer(current, problem, vars),
        "system_matrix_inverse" => systems_methods::inverse(current, problem, vars),
        _ => Ok(None),
    }
}

/// Dispatches one intermediate system phase.
pub(crate) fn phase(
    phase: PhaseId,
    method: MethodId,
    current: &Expr,
    problem: &Expr,
    vars: &[SymbolId],
) -> Result<Option<KernelOutcome>, Unsupported> {
    match (phase, method) {
        (PhaseId::NormalizeSides, MethodId::SystemGaussian) => {
            if has_surd_equation(current, vars)? {
                systems_methods::standard_form(current, vars)
            } else {
                Ok(None)
            }
        }
        (PhaseId::NormalizeSides, _) => systems_methods::standard_form(current, vars),
        (PhaseId::EliminateVariable, MethodId::SystemGaussian) => {
            systems_methods::gaussian_eliminate(current, problem, vars)
        }
        (PhaseId::EliminateVariable, MethodId::SystemSubstitution) => {
            systems_methods::substitution(current, problem, vars)
        }
        (PhaseId::EliminateVariable, MethodId::SystemElimination) => {
            systems_methods::elimination(current, problem, vars)
        }
        (PhaseId::BackSubstitute, _) => systems_methods::back_substitute(current, problem, vars),
        (PhaseId::ComputeDeterminants, MethodId::SystemCramer) => {
            systems_methods::cramer(current, problem, vars)
        }
        (PhaseId::InvertMatrix, MethodId::SystemMatrixInverse) => {
            systems_methods::inverse(current, problem, vars)
        }
        (PhaseId::VerifyAnswer, _) => terminal(method, current, problem, vars),
        _ => Ok(None),
    }
}

/// Emits the terminal verified system answer.
pub(crate) fn terminal(
    _method: MethodId,
    current: &Expr,
    problem: &Expr,
    vars: &[SymbolId],
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some(dense) = extract(problem, vars)? else {
        return Ok(None);
    };
    let reduced = rref(dense.rows, vars.len())?;
    if reduced.inconsistent {
        return Ok(Some(outcome(
            current.clone(),
            Obligation::NoSolutionProof,
            Some(Answer::NoSolution {
                base_set: BaseSet::Real,
            }),
            Vec::new(),
        )));
    }
    Ok(Some(outcome(
        current.clone(),
        Obligation::SystemSubstitution,
        Some(solution_answer(vars, &reduced)?),
        Vec::new(),
    )))
}

/// True when the system is square with a nonzero determinant.
pub(crate) fn nonsingular(problem: &Expr, vars: &[SymbolId]) -> Result<bool, Unsupported> {
    let Some(dense) = extract(problem, vars)? else {
        return Ok(false);
    };
    if dense.rows.len() != vars.len() {
        return Ok(false);
    }
    let matrix = coefficient_matrix(&dense);
    Ok(!det(&matrix)?.is_zero())
}

/// Extracts the dense augmented matrix of a linear system.
pub(crate) fn extract(problem: &Expr, vars: &[SymbolId]) -> Result<Option<Dense>, Unsupported> {
    let Expr::System(equations) = problem else {
        return Ok(None);
    };
    let mut rows = Vec::with_capacity(equations.len());
    for equation in equations {
        let Some(row) = equation_row(equation, vars)? else {
            return Ok(None);
        };
        rows.push(row);
    }
    Ok(Some(Dense {
        vars: vars.to_vec(),
        rows,
    }))
}

fn has_surd_equation(problem: &Expr, vars: &[SymbolId]) -> Result<bool, Unsupported> {
    let Expr::System(equations) = problem else {
        return Ok(false);
    };
    for equation in equations {
        if let Some((_, Some(_))) = super::surd_scale::scaled_linear_row(equation, vars)? {
            return Ok(true);
        }
    }
    Ok(false)
}

fn equation_row(equation: &Expr, vars: &[SymbolId]) -> Result<Option<Vec<Rat>>, Unsupported> {
    let Expr::Rel(RelOp::Eq, left, right) = equation else {
        return Ok(None);
    };
    let residual = Expr::add(vec![
        left.as_ref().clone(),
        Expr::mul(vec![Expr::int(-1), right.as_ref().clone()]),
    ]);
    let Some(poly) = MultiPoly::from_expr(&residual)? else {
        return Ok(super::surd_scale::scaled_linear_row(equation, vars)?.map(|(row, _)| row));
    };
    let mut row = vec![Rat::zero(); vars.len() + 1];
    for (monomial, coefficient) in poly.terms() {
        let mut selected = None;
        for (var, exponent) in monomial {
            let Some(index) = vars.iter().position(|candidate| candidate == var) else {
                return Ok(None);
            };
            if *exponent != 1 || selected.replace(index).is_some() {
                return Ok(None);
            }
        }
        let slot = selected.unwrap_or(vars.len());
        row[slot] = row[slot].checked_add(coefficient).map_err(num_error)?;
    }
    row[vars.len()] = row[vars.len()].neg_val();
    Ok(Some(row))
}

/// Exact rational Gauss-Jordan elimination on an augmented matrix.
pub(crate) fn rref(mut matrix: Rows, columns: usize) -> Result<Rref, Unsupported> {
    let mut pivots = Vec::new();
    let mut rank = 0;
    for column in 0..columns {
        let Some(pivot) = (rank..matrix.len()).find(|row| !matrix[*row][column].is_zero()) else {
            continue;
        };
        matrix.swap(rank, pivot);
        let divisor = matrix[rank][column].clone();
        for value in matrix[rank].iter_mut().skip(column) {
            *value = value.checked_div(&divisor).map_err(num_error)?;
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
        }
        pivots.push(column);
        rank += 1;
    }
    let inconsistent = matrix
        .iter()
        .any(|row| row[..columns].iter().all(Rat::is_zero) && !row[columns].is_zero());
    Ok(Rref {
        matrix,
        pivots,
        inconsistent,
    })
}

/// Renders dense rows as an `Expr::System` equation list.
pub(crate) fn system_expr(vars: &[SymbolId], rows: &[Vec<Rat>]) -> Expr {
    Expr::system(
        rows.iter()
            .map(|row| {
                let mut terms = Vec::new();
                for (index, var) in vars.iter().enumerate() {
                    let coefficient = &row[index];
                    if coefficient.is_zero() {
                        continue;
                    }
                    let term = Expr::Symbol(var.clone());
                    terms.push(if coefficient.is_one() {
                        term
                    } else {
                        Expr::mul(vec![rat_expr(coefficient), term])
                    });
                }
                let left = if terms.is_empty() {
                    Expr::int(0)
                } else {
                    Expr::add(terms)
                };
                Expr::rel(RelOp::Eq, left, rat_expr(&row[vars.len()]))
            })
            .collect(),
    )
}

/// Renders a fully solved system `var_i = values[i]`.
pub(crate) fn solved_system(vars: &[SymbolId], values: &[Rat]) -> Expr {
    Expr::system(
        vars.iter()
            .zip(values)
            .map(|(var, value)| Expr::rel(RelOp::Eq, Expr::Symbol(var.clone()), rat_expr(value)))
            .collect(),
    )
}

/// Builds the canonical `SystemSolution` answer from a reduced system.
pub(crate) fn solution_answer(vars: &[SymbolId], reduced: &Rref) -> Result<Answer, Unsupported> {
    let count = vars.len();
    let pivots = reduced.pivots.iter().copied().collect::<BTreeSet<_>>();
    let free_vars = vars
        .iter()
        .enumerate()
        .filter(|(index, _)| !pivots.contains(index))
        .map(|(_, var)| var.clone())
        .collect::<Vec<_>>();
    let mut assignments = BTreeMap::new();
    for (row, &column) in reduced.pivots.iter().enumerate() {
        let rhs = &reduced.matrix[row][count];
        let mut terms = Vec::new();
        if !rhs.is_zero() {
            terms.push(rat_expr(rhs));
        }
        for index in 0..count {
            if pivots.contains(&index) {
                continue;
            }
            let coefficient = reduced.matrix[row][index].neg_val();
            if coefficient.is_zero() {
                continue;
            }
            let term = Expr::Symbol(vars[index].clone());
            terms.push(if coefficient.is_one() {
                term
            } else {
                Expr::mul(vec![rat_expr(&coefficient), term])
            });
        }
        let value = crate::canon::canon(&sum_expr(terms))?;
        assignments.insert(vars[column].clone(), value);
    }
    Ok(Answer::SystemSolution {
        assignments,
        free_vars,
        completeness: Completeness::Complete,
    })
}

fn sum_expr(mut terms: Vec<Expr>) -> Expr {
    match terms.len() {
        0 => Expr::int(0),
        1 => terms.remove(0),
        _ => Expr::add(terms),
    }
}

/// Exact determinant of a square rational matrix.
pub(crate) fn det(matrix: &[Vec<Rat>]) -> Result<Rat, Unsupported> {
    let size = matrix.len();
    if size == 0 {
        return Ok(Rat::one());
    }
    if matrix.iter().any(|row| row.len() != size) {
        return Err(Unsupported::OutOfScope("invalid_system_matrix"));
    }
    if size == 1 {
        return Ok(matrix[0][0].clone());
    }
    let mut total = Rat::zero();
    for column in 0..size {
        let minor = matrix[1..]
            .iter()
            .map(|row| {
                row.iter()
                    .enumerate()
                    .filter(|(index, _)| *index != column)
                    .map(|(_, value)| value.clone())
                    .collect::<Vec<_>>()
            })
            .collect::<Vec<_>>();
        let sign = if column.is_multiple_of(2) { 1 } else { -1 };
        let scale = Rat::from_i64(sign);
        let cofactor = matrix[0][column]
            .checked_mul(&det(&minor)?)
            .and_then(|value| value.checked_mul(&scale))
            .map_err(num_error)?;
        total = total.checked_add(&cofactor).map_err(num_error)?;
    }
    Ok(total)
}

/// Copies the coefficient columns of an augmented system.
pub(crate) fn coefficient_matrix(dense: &Dense) -> Vec<Vec<Rat>> {
    dense
        .rows
        .iter()
        .map(|row| row[..dense.vars.len()].to_vec())
        .collect()
}

/// Wraps one intermediate row-equivalence step.
pub(crate) fn equiv_step(after: Expr, args: Vec<Expr>) -> KernelOutcome {
    outcome(after, Obligation::SystemEquivStep, None, args)
}
