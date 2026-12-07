//! Multi-step matrix and vector textbook traces with independent verification.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::ast::{
    Answer, Confidence, Expr, MatrixCheckKind, MatrixStepKind, MethodId, Obligation, Opts,
    Solution, StepDetail, StepKind, SubProofRole,
};
use math_core::{solve, verify};

fn i(value: i64) -> Expr {
    Expr::int(value)
}

fn mat(rows: Vec<Vec<i64>>) -> Expr {
    Expr::matrix(
        rows.into_iter()
            .map(|row| row.into_iter().map(i).collect())
            .collect(),
    )
}

fn left(vector: Vec<i64>) -> Expr {
    Expr::matrix(vec![vector.into_iter().map(i).collect()])
}

fn column(vector: Vec<i64>) -> Expr {
    Expr::matrix(vector.into_iter().map(|value| vec![i(value)]).collect())
}

fn forced(method: MethodId) -> Opts {
    Opts::new().with_method(method)
}

fn trace(problem: &Expr, opts: &Opts) -> Solution {
    let solution = solve(problem, opts).unwrap();
    assert!(verify(&solution).passed(), "verify failed for {problem}");
    assert_eq!(solution.confidence, Confidence::Proved);
    assert!(solution.steps.len() >= 2, "too few steps for {problem}");
    for step in &solution.steps {
        assert!(
            !(step.kind == StepKind::Transform && step.before == step.after),
            "no-op transform for {problem}"
        );
    }
    solution
}

fn answer(solution: &Solution) -> Expr {
    match &solution.answer {
        Answer::Expr(value) => value.clone(),
        other => panic!("expected expression answer, got {other:?}"),
    }
}

fn has_obligation(solution: &Solution, probe: impl Fn(&Obligation) -> bool) -> bool {
    solution.steps.iter().any(|step| probe(&step.obligation))
}

#[test]
fn arithmetic_add_sub_mul_and_scale_are_multi_step() {
    let add = Expr::add(vec![
        mat(vec![vec![1, 2], vec![3, 4]]),
        mat(vec![vec![5, 6], vec![7, 8]]),
    ]);
    let scaled = trace(
        &Expr::mul(vec![i(3), mat(vec![vec![1, 2], vec![3, 4]])]),
        &Opts::new(),
    );
    assert_eq!(answer(&scaled), mat(vec![vec![3, 6], vec![9, 12]]));
    let sub = Expr::add(vec![
        mat(vec![vec![5, 6], vec![7, 8]]),
        Expr::mul(vec![i(-1), mat(vec![vec![1, 2], vec![3, 4]])]),
    ]);
    let subtracted = trace(&sub, &Opts::new());
    assert_eq!(answer(&subtracted), mat(vec![vec![4, 4], vec![4, 4]]));
    let summed = trace(&add, &Opts::new());
    assert_eq!(answer(&summed), mat(vec![vec![6, 8], vec![10, 12]]));
    let product = Expr::mul(vec![
        mat(vec![vec![1, 2], vec![3, 4]]),
        mat(vec![vec![5, 6], vec![7, 8]]),
    ]);
    let multiplied = trace(&product, &Opts::new());
    assert_eq!(answer(&multiplied), mat(vec![vec![19, 22], vec![43, 50]]));
}

#[test]
fn determinant_expands_then_evaluates() {
    let two = trace(&Expr::det(mat(vec![vec![1, 2], vec![3, 4]])), &Opts::new());
    assert_eq!(answer(&two), i(-2));
    assert!(has_obligation(&two, |obligation| matches!(
        obligation,
        Obligation::MatrixCheck {
            kind: MatrixCheckKind::Determinant
        }
    )));
    let three = trace(
        &Expr::det(mat(vec![vec![1, 2, 3], vec![4, 5, 6], vec![7, 8, 10]])),
        &Opts::new(),
    );
    assert_eq!(answer(&three), i(-3));
}

#[test]
fn inverse_uses_augmentation_row_ops_and_extraction() {
    for (matrix, expected) in [
        (
            mat(vec![vec![1, 2], vec![3, 4]]),
            Expr::matrix(vec![
                vec![i(-2), i(1)],
                vec![Expr::rat(3, 2), Expr::rat(-1, 2)],
            ]),
        ),
        (
            mat(vec![vec![2, 1, 0], vec![1, 2, 1], vec![0, 1, 2]]),
            Expr::matrix(vec![
                vec![Expr::rat(3, 4), Expr::rat(-1, 2), Expr::rat(1, 4)],
                vec![Expr::rat(-1, 2), i(1), Expr::rat(-1, 2)],
                vec![Expr::rat(1, 4), Expr::rat(-1, 2), Expr::rat(3, 4)],
            ]),
        ),
    ] {
        let solution = trace(&matrix, &forced(MethodId::MatrixInverse));
        assert_eq!(answer(&solution), expected);
        assert_eq!(
            solution.steps[0].obligation,
            Obligation::MatrixStep {
                kind: MatrixStepKind::AugmentIdentity
            }
        );
        assert!(has_obligation(&solution, |obligation| matches!(
            obligation,
            Obligation::MatrixStep {
                kind: MatrixStepKind::RowOp
            }
        )));
        let last = solution.steps.last().unwrap();
        assert_eq!(
            last.obligation,
            Obligation::MatrixCheck {
                kind: MatrixCheckKind::Inverse
            }
        );
    }
}

#[test]
fn rank_reduces_rows_then_counts_pivots() {
    for (matrix, expected) in [
        (mat(vec![vec![1, 2], vec![3, 4]]), 2),
        (mat(vec![vec![1, 2, 3], vec![4, 5, 6], vec![7, 8, 10]]), 3),
        (mat(vec![vec![1, 2], vec![2, 4]]), 1),
    ] {
        let solution = trace(&matrix, &forced(MethodId::MatrixRank));
        assert_eq!(answer(&solution), i(expected));
        assert!(has_obligation(&solution, |obligation| matches!(
            obligation,
            Obligation::MatrixStep {
                kind: MatrixStepKind::RowOp
            }
        )));
        let last = solution.steps.last().unwrap();
        assert_eq!(
            last.obligation,
            Obligation::MatrixCheck {
                kind: MatrixCheckKind::Rank
            }
        );
    }
}

#[test]
fn eigen_forms_characteristic_polynomial_subproof() {
    for matrix in [
        mat(vec![vec![2, 0], vec![0, 3]]),
        mat(vec![vec![2, 0], vec![0, 2]]),
        mat(vec![vec![4]]),
        mat(vec![vec![1, 0, 0], vec![0, 2, 0], vec![0, 0, 3]]),
    ] {
        let solution = trace(&matrix, &forced(MethodId::MatrixEigen));
        assert!(matches!(solution.answer, Answer::Eigen(_)));
        assert!(solution.steps.iter().any(|step| matches!(
            &step.detail,
            Some(StepDetail::SubProof(proof)) if proof.role == SubProofRole::EigenCharPoly
        )));
    }
}

#[test]
fn vector_operations_expand_then_evaluate() {
    let dot = trace(
        &Expr::mul(vec![left(vec![1, 2]), left(vec![3, 4])]),
        &forced(MethodId::VectorOps),
    );
    assert_eq!(answer(&dot), i(11));
    assert!(has_obligation(&dot, |obligation| matches!(
        obligation,
        Obligation::MatrixCheck {
            kind: MatrixCheckKind::VectorDot
        }
    )));
    let cross = trace(
        &Expr::mul(vec![left(vec![1, 2, 3]), left(vec![4, 5, 6])]),
        &forced(MethodId::VectorOps),
    );
    assert_eq!(answer(&cross), column(vec![-3, 6, -3]));
    assert!(has_obligation(&cross, |obligation| matches!(
        obligation,
        Obligation::MatrixCheck {
            kind: MatrixCheckKind::VectorCross
        }
    )));
    let norm = trace(
        &Expr::func(math_core::ast::FuncKind::Abs, vec![left(vec![3, 4])]),
        &Opts::new(),
    );
    assert_eq!(answer(&norm), i(5));
    assert!(has_obligation(&norm, |obligation| matches!(
        obligation,
        Obligation::MatrixCheck {
            kind: MatrixCheckKind::VectorNorm
        }
    )));
}

#[test]
fn matrix_power_minus_one_uses_gauss_jordan_steps() {
    let inverse = trace(
        &Expr::pow(mat(vec![vec![4, 7], vec![2, 6]]), i(-1)),
        &Opts::new(),
    );
    assert!(has_obligation(&inverse, |obligation| matches!(
        obligation,
        Obligation::MatrixStep {
            kind: MatrixStepKind::AugmentIdentity
        }
    )));
    assert!(has_obligation(&inverse, |obligation| matches!(
        obligation,
        Obligation::MatrixStep {
            kind: MatrixStepKind::RowOp
        }
    )));
}
