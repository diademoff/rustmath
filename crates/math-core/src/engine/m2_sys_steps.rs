//! Textbook step construction for the five numeric linear-system methods.
//!
//! Each solver emits a chain of row-equivalent systems or augmented matrices;
//! the independent verifier re-derives every row operation and every extracted
//! system, while [`m2_sys_proof`](super::m2_sys_proof) builds nested proofs.

#![forbid(unsafe_code)]

use crate::ast::{
    Answer, Expr, MatrixStepKind, MethodId, Obligation, RelOp, SymbolId, Unsupported,
};
use crate::num::Rat;

use super::kernels::{KernelOutcome, KernelStep, outcome};
use super::m2_sys_proof::{matrix_expr, reduced_detail};
use super::poly_extract::{num_error, rat_expr};
use super::systems::{Rref, extract, solved_system, system_expr};
use super::systems_methods::{choose_pivot, rref_trace};

pub(crate) const AUGMENT: &str = "system_augment";
pub(crate) const ROW_OP: &str = "system_row_op";
pub(crate) const EXTRACT: &str = "system_extract";
const NO_SOLUTION: &str = "system_no_solution";

pub(crate) use super::m2_sys_proof::inverse_outcome;

fn coefficient_term(coefficient: &Rat, var: &SymbolId) -> Expr {
    let symbol = Expr::Symbol(var.clone());
    if coefficient.is_one() {
        symbol
    } else {
        Expr::mul(vec![rat_expr(coefficient), symbol])
    }
}

fn sum_terms(mut terms: Vec<Expr>) -> Expr {
    match terms.len() {
        0 => Expr::int(0),
        1 => terms.remove(0),
        _ => Expr::add(terms),
    }
}

pub(crate) fn row_equation(vars: &[SymbolId], row: &[Rat]) -> Expr {
    let terms = vars
        .iter()
        .enumerate()
        .filter(|(index, _)| !row[*index].is_zero())
        .map(|(index, var)| coefficient_term(&row[index], var))
        .collect::<Vec<_>>();
    Expr::rel(RelOp::Eq, sum_terms(terms), rat_expr(&row[vars.len()]))
}

fn isolated_equation(vars: &[SymbolId], row: &[Rat], column: usize) -> Result<Expr, Unsupported> {
    let pivot = &row[column];
    let rhs = row[vars.len()].checked_div(pivot).map_err(num_error)?;
    let mut terms = Vec::with_capacity(vars.len());
    for (index, var) in vars.iter().enumerate() {
        if index == column {
            continue;
        }
        let coefficient = row[index].checked_div(pivot).map_err(num_error)?.neg_val();
        if !coefficient.is_zero() {
            terms.push(coefficient_term(&coefficient, var));
        }
    }
    if !rhs.is_zero() {
        terms.push(rat_expr(&rhs));
    }
    Ok(Expr::rel(
        RelOp::Eq,
        Expr::Symbol(vars[column].clone()),
        sum_terms(terms),
    ))
}

fn replace_row(vars: &[SymbolId], rows: &[Vec<Rat>], pivot_row: usize, isolated: &Expr) -> Expr {
    Expr::system(
        rows.iter()
            .enumerate()
            .map(|(index, row)| {
                if index == pivot_row {
                    isolated.clone()
                } else {
                    row_equation(vars, row)
                }
            })
            .collect(),
    )
}

fn kernel_step(after: Expr, obligation: Obligation, rule: &'static str) -> KernelStep {
    let mut result = outcome(after, obligation, None, Vec::new());
    result.step.rule = Some(rule);
    result.step
}

fn row_op(after: Expr) -> KernelStep {
    // The YAML kernel rule supplies the fallback rule id for Gaussian row steps.
    outcome(
        after,
        Obligation::MatrixStep {
            kind: MatrixStepKind::RowOp,
        },
        None,
        Vec::new(),
    )
    .step
}

/// Gaussian elimination: augmented matrix plus every row operation to RREF.
pub(crate) fn gaussian(
    problem: &Expr,
    vars: &[SymbolId],
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some(dense) = extract(problem, vars)? else {
        return Ok(None);
    };
    let (_reduced, trace) = rref_trace(dense.rows.clone(), vars.len())?;
    let mut result = outcome(
        matrix_expr(&dense.rows),
        Obligation::MatrixStep {
            kind: MatrixStepKind::AugmentSystem,
        },
        None,
        Vec::new(),
    );
    result.step.rule = Some(AUGMENT);
    for rows in trace {
        result.extra_steps.push((None, row_op(matrix_expr(&rows))));
    }
    Ok(Some(result))
}

/// Extracts the reduced matrix into a system, or concludes inconsistency.
pub(crate) fn back_substitute(
    current: &Expr,
    problem: &Expr,
    vars: &[SymbolId],
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some(dense) = extract(problem, vars)? else {
        return Ok(None);
    };
    let (reduced, _) = rref_trace(dense.rows, vars.len())?;
    if reduced.inconsistent {
        let mut result = outcome(
            system_expr(vars, &reduced.matrix),
            Obligation::NoSolutionProof,
            Some(Answer::NoSolution {
                base_set: crate::ast::BaseSet::Real,
            }),
            Vec::new(),
        );
        result.step.rule = Some(NO_SOLUTION);
        return Ok(Some(result));
    }
    if matches!(current, Expr::Matrix(_)) {
        let mut result = outcome(
            system_expr(vars, &reduced.matrix),
            Obligation::MatrixStep {
                kind: MatrixStepKind::ExtractSystem,
            },
            None,
            Vec::new(),
        );
        result.step.rule = Some(EXTRACT);
        return Ok(Some(result));
    }
    back_substitute_system(current, &reduced, vars)
}

fn back_substitute_system(
    current: &Expr,
    reduced: &Rref,
    vars: &[SymbolId],
) -> Result<Option<KernelOutcome>, Unsupported> {
    let count = vars.len();
    if reduced.pivots.len() != count {
        return Ok(None);
    }
    let values = reduced
        .matrix
        .iter()
        .take(count)
        .map(|row| row[count].clone())
        .collect::<Vec<_>>();
    let after = solved_system(vars, &values);
    if after == *current {
        return Ok(None);
    }
    Ok(Some(outcome(
        after,
        Obligation::SystemEquivStep,
        None,
        Vec::new(),
    )))
}

/// Substitution: isolate one variable, then substitute it into the rest.
pub(crate) fn substitution(
    current: &Expr,
    problem: &Expr,
    vars: &[SymbolId],
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some(dense) = extract(problem, vars)? else {
        return Ok(None);
    };
    let Some((pivot_row, column)) = choose_pivot(&dense.rows, vars.len()) else {
        return Ok(None);
    };
    let pivot = dense.rows[pivot_row][column].clone();
    let isolated = isolated_equation(vars, &dense.rows[pivot_row], column)?;
    let mut rows = dense.rows.clone();
    for (index, row) in rows.iter_mut().enumerate() {
        if index == pivot_row {
            continue;
        }
        let factor = row[column].checked_div(&pivot).map_err(num_error)?;
        if factor.is_zero() {
            continue;
        }
        for position in 0..=vars.len() {
            let term = factor
                .checked_mul(&dense.rows[pivot_row][position])
                .map_err(num_error)?;
            row[position] = row[position].checked_sub(&term).map_err(num_error)?;
        }
    }
    let isolated_system = replace_row(vars, &dense.rows, pivot_row, &isolated);
    let substituted = replace_row(vars, &rows, pivot_row, &isolated);
    let isolation_changed = isolated_system != *current;
    let substitution_changed = substituted != isolated_system;
    if !isolation_changed && !substitution_changed {
        return Ok(None);
    }
    let detail = reduced_detail(vars, &rows, pivot_row, column, MethodId::SystemSubstitution)?;
    let mut subst = kernel_step(
        substituted,
        Obligation::SystemEquivStep,
        "system_substitution",
    );
    subst.detail = detail;
    if !isolation_changed {
        return Ok(Some(KernelOutcome {
            step: subst,
            answer: None,
            guards: Vec::new(),
            extra_steps: Vec::new(),
        }));
    }
    let mut main = outcome(
        isolated_system,
        Obligation::SystemEquivStep,
        None,
        Vec::new(),
    );
    main.step.rule = Some("system_substitution");
    if substitution_changed {
        main.extra_steps.push((None, subst));
    }
    Ok(Some(main))
}

/// Elimination: combine scaled equations to clear one pivot column.
pub(crate) fn elimination(
    current: &Expr,
    problem: &Expr,
    vars: &[SymbolId],
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some(dense) = extract(problem, vars)? else {
        return Ok(None);
    };
    let Some((pivot_row, column)) = choose_pivot(&dense.rows, vars.len()) else {
        return Ok(None);
    };
    let pivot = dense.rows[pivot_row][column].clone();
    let mut rows = dense.rows.clone();
    let mut changed = false;
    for (index, row) in rows.iter_mut().enumerate() {
        if index == pivot_row {
            continue;
        }
        let factor = row[column].checked_div(&pivot).map_err(num_error)?;
        if factor.is_zero() {
            continue;
        }
        for position in 0..=vars.len() {
            let term = factor
                .checked_mul(&dense.rows[pivot_row][position])
                .map_err(num_error)?;
            row[position] = row[position].checked_sub(&term).map_err(num_error)?;
        }
        changed = true;
    }
    if !changed {
        return Ok(None);
    }
    let after = system_expr(vars, &rows);
    if after == *current {
        return Ok(None);
    }
    let mut result = outcome(after, Obligation::SystemEquivStep, None, Vec::new());
    result.step.rule = Some("system_elimination");
    result.step.detail =
        reduced_detail(vars, &rows, pivot_row, column, MethodId::SystemElimination)?;
    Ok(Some(result))
}
