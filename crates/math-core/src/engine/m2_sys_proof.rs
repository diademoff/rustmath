//! Nested system sub-proofs and matrix-style certificates for linear systems.
//!
//! Reduced `(n-1)` systems are proved by a compact Gaussian chain, single
//! equations by root isolation, and `A^-1` by the `[A | I] -> [I | A^-1]` chain.

#![forbid(unsafe_code)]

use crate::ast::{
    Answer, Completeness, Confidence, Domain, Expr, MatrixCheckKind, MatrixStepKind, MethodId,
    Obligation, RelOp, Root, RuleId, Step, StepDetail, SubProof, SubProofRole, SymbolId,
    Unsupported,
};
use crate::num::Rat;

use super::kernels::{KernelOutcome, outcome};
use super::poly_extract::rat_expr;
use super::systems::{extract, solution_answer, system_expr};
use super::systems_methods::rref_trace;

use super::m2_sys_steps::{AUGMENT, EXTRACT, ROW_OP, row_equation};

/// Renders dense rational rows as an `Expr::Matrix`.
pub(crate) fn matrix_expr(rows: &[Vec<Rat>]) -> Expr {
    Expr::matrix(
        rows.iter()
            .map(|row| row.iter().map(rat_expr).collect())
            .collect(),
    )
}

/// Builds a sub-proof for the reduced system left after one elimination.
pub(crate) fn reduced_detail(
    vars: &[SymbolId],
    rows: &[Vec<Rat>],
    pivot_row: usize,
    column: usize,
    method: MethodId,
) -> Result<Option<StepDetail>, Unsupported> {
    let remaining = vars
        .iter()
        .enumerate()
        .filter(|(index, _)| *index != column)
        .map(|(_, var)| var.clone())
        .collect::<Vec<_>>();
    let reduced = rows
        .iter()
        .enumerate()
        .filter(|(index, _)| *index != pivot_row)
        .map(|(_, row)| {
            row.iter()
                .enumerate()
                .filter(|(index, _)| *index != column)
                .map(|(_, value)| value.clone())
                .collect::<Vec<_>>()
        })
        .collect::<Vec<_>>();
    if remaining.is_empty() {
        return Ok(None);
    }
    let proof = if reduced.len() == 1 && remaining.len() == 1 {
        linear_proof(remaining[0].clone(), &reduced[0], method)
    } else if reduced.len() >= 2 {
        system_proof(system_expr(&remaining, &reduced), remaining, method)
    } else {
        None
    };
    Ok(proof.map(|proof| StepDetail::SubProof(Box::new(proof))))
}

fn linear_proof(var: SymbolId, row: &[Rat], method: MethodId) -> Option<SubProof> {
    let pivot = &row[0];
    if pivot.is_zero() {
        return None;
    }
    let root = row[1].checked_div(pivot).ok()?;
    let problem = row_equation(std::slice::from_ref(&var), row);
    let after = Expr::rel(RelOp::Eq, Expr::Symbol(var.clone()), rat_expr(&root));
    let rule = RuleId::new("kernel_verify_answer");
    let obligation = Obligation::RootIsolation { degree: 1 };
    let step = if crate::verify::is_no_op(&problem, &after) {
        Step::conclusion(
            rule,
            problem.clone(),
            after,
            obligation,
            Confidence::Proved,
            Vec::new(),
        )
    } else {
        Step::transform(
            rule,
            problem.clone(),
            after,
            obligation,
            Confidence::Proved,
            Vec::new(),
        )
    };
    Some(SubProof {
        role: SubProofRole::SystemEliminated,
        problem,
        method,
        target_vars: vec![var],
        domain: Domain::real(),
        steps: vec![step],
        answer: Answer::RootSet {
            roots: vec![Root {
                expr: rat_expr(&root),
                multiplicity: 1,
            }],
            completeness: Completeness::Complete,
        },
        confidence: Confidence::Proved,
    })
}

fn system_proof(problem: Expr, vars: Vec<SymbolId>, method: MethodId) -> Option<SubProof> {
    let dense = extract(&problem, &vars).ok()??;
    let (reduced, trace) = rref_trace(dense.rows.clone(), vars.len()).ok()?;
    if reduced.inconsistent {
        return None;
    }
    let mut previous = matrix_expr(&dense.rows);
    let mut steps = vec![Step::transform(
        RuleId::new(AUGMENT),
        problem.clone(),
        previous.clone(),
        Obligation::MatrixStep {
            kind: MatrixStepKind::AugmentSystem,
        },
        Confidence::Proved,
        Vec::new(),
    )];
    for rows in trace {
        let after = matrix_expr(&rows);
        steps.push(Step::transform(
            RuleId::new(ROW_OP),
            previous,
            after.clone(),
            Obligation::MatrixStep {
                kind: MatrixStepKind::RowOp,
            },
            Confidence::Proved,
            Vec::new(),
        ));
        previous = after;
    }
    let after = system_expr(&vars, &reduced.matrix);
    steps.push(Step::transform(
        RuleId::new(EXTRACT),
        previous,
        after.clone(),
        Obligation::MatrixStep {
            kind: MatrixStepKind::ExtractSystem,
        },
        Confidence::Proved,
        Vec::new(),
    ));
    let answer = solution_answer(&vars, &reduced).ok()?;
    steps.push(Step::conclusion(
        RuleId::new("kernel_verify_answer"),
        after.clone(),
        after,
        Obligation::SystemSubstitution,
        Confidence::Proved,
        Vec::new(),
    ));
    Some(SubProof {
        role: SubProofRole::SystemEliminated,
        problem,
        method,
        target_vars: vars,
        domain: Domain::real(),
        steps,
        answer,
        confidence: Confidence::Proved,
    })
}

/// Attaches the `[A | I] -> [I | A^-1] -> A^-1` certificate to the inverse step.
pub(crate) fn inverse_outcome(
    after: Expr,
    args: Vec<Expr>,
    matrix: &[Vec<Rat>],
    inverse: &[Vec<Rat>],
) -> KernelOutcome {
    let mut result = outcome(after, Obligation::SystemEquivStep, None, args);
    result.step.rule = Some("system_matrix_inverse");
    result.step.detail = Some(StepDetail::SubProof(Box::new(inverse_proof(
        matrix, inverse,
    ))));
    result
}

fn inverse_proof(matrix: &[Vec<Rat>], inverse: &[Vec<Rat>]) -> SubProof {
    let identity = identity_matrix(matrix.len());
    let augmented = augment(matrix, &identity);
    let reduced = augment(&identity, inverse);
    let inverse_expr = matrix_expr(inverse);
    let steps = vec![
        Step::transform(
            RuleId::new(AUGMENT),
            matrix_expr(matrix),
            augmented.clone(),
            Obligation::MatrixStep {
                kind: MatrixStepKind::AugmentIdentity,
            },
            Confidence::Proved,
            Vec::new(),
        ),
        Step::transform(
            RuleId::new(ROW_OP),
            augmented,
            reduced.clone(),
            Obligation::MatrixStep {
                kind: MatrixStepKind::RowOp,
            },
            Confidence::Proved,
            Vec::new(),
        ),
        Step::conclusion(
            RuleId::new("matrix_inverse_eval"),
            reduced,
            inverse_expr.clone(),
            Obligation::MatrixCheck {
                kind: MatrixCheckKind::Inverse,
            },
            Confidence::Proved,
            Vec::new(),
        ),
    ];
    SubProof {
        role: SubProofRole::SystemMatrixInv,
        problem: matrix_expr(matrix),
        method: MethodId::SystemMatrixInverse,
        target_vars: Vec::new(),
        domain: Domain::real(),
        steps,
        answer: Answer::Expr(inverse_expr),
        confidence: Confidence::Proved,
    }
}

fn identity_matrix(size: usize) -> Vec<Vec<Rat>> {
    (0..size)
        .map(|row| {
            (0..size)
                .map(|column| {
                    if row == column {
                        Rat::one()
                    } else {
                        Rat::zero()
                    }
                })
                .collect()
        })
        .collect()
}

fn augment(left: &[Vec<Rat>], right: &[Vec<Rat>]) -> Expr {
    matrix_expr(
        &left
            .iter()
            .zip(right)
            .map(|(left, right)| {
                let mut row = left.clone();
                row.extend(right.iter().cloned());
                row
            })
            .collect::<Vec<_>>(),
    )
}
