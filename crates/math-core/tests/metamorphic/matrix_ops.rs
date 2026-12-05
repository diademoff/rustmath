#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]
//! Matrix invariants: reorder, inverse round-trip and rank stability.

use super::{Rng, int, record, reorder_expr, solve_ok};
use math_core::ast::{Answer, Expr, MethodId, Opts};
use math_core::canon::canon;

fn mat(rows: Vec<Vec<i64>>) -> Expr {
    Expr::matrix(
        rows.into_iter()
            .map(|row| row.into_iter().map(int).collect())
            .collect(),
    )
}
fn diag(values: &[i64]) -> Expr {
    let size = values.len();
    Expr::matrix(
        (0..size)
            .map(|row| {
                (0..size)
                    .map(|cell| int(if row == cell { values[row] } else { 0 }))
                    .collect()
            })
            .collect(),
    )
}
fn forced(method: MethodId) -> Opts {
    Opts::new().with_method(method)
}
fn norm(value: &Expr) -> Expr {
    canon(value).unwrap_or_else(|_| value.clone())
}
fn answer_expr(solution: &math_core::Solution) -> Expr {
    match &solution.answer {
        Answer::Expr(value) => value.clone(),
        _ => panic!("expected expression answer"),
    }
}

#[test]
fn reorder_matrix() {
    let cases: Vec<(MethodId, Expr, Opts)> = vec![
        (
            MethodId::MatrixArith,
            Expr::add(vec![diag(&[1, 2]), diag(&[3, 4])]),
            Opts::new(),
        ),
        (
            MethodId::MatrixDet,
            Expr::det(diag(&[1, 2, 3])),
            Opts::new(),
        ),
        (
            MethodId::MatrixRank,
            mat(vec![vec![1, 2], vec![2, 4]]),
            forced(MethodId::MatrixRank),
        ),
        (
            MethodId::VectorOps,
            Expr::func(
                math_core::ast::FuncKind::Abs,
                vec![Expr::matrix(vec![vec![int(3), int(4)]])],
            ),
            Opts::new(),
        ),
    ];
    for (method, problem, opts) in &cases {
        let base = solve_ok(problem, opts);
        let other = solve_ok(&reorder_expr(problem), opts);
        record(*method, 1, &base.answer, &other.answer);
        record(*method, 1, &base.answer, &solve_ok(problem, opts).answer);
    }
}

#[test]
fn reorder_matrix_extra() {
    let cases: Vec<(MethodId, Expr, Opts)> = vec![
        (
            MethodId::MatrixInverse,
            mat(vec![vec![1, 2], vec![3, 4]]),
            forced(MethodId::MatrixInverse),
        ),
        (
            MethodId::MatrixEigen,
            mat(vec![vec![2, 1], vec![0, 3]]),
            forced(MethodId::MatrixEigen),
        ),
    ];
    for (method, problem, opts) in &cases {
        let base = solve_ok(problem, opts);
        record(*method, 1, &base.answer, &solve_ok(problem, opts).answer);
        record(
            *method,
            1,
            &base.answer,
            &solve_ok(&reorder_expr(problem), opts).answer,
        );
    }
}

#[test]
fn inverse_round_trip() {
    let matrices = vec![
        mat(vec![vec![4]]),
        mat(vec![vec![1, 2], vec![3, 4]]),
        diag(&[2, 3]),
        diag(&[1, 2, 4]),
    ];
    for matrix in &matrices {
        let inverse = answer_expr(&solve_ok(matrix, &forced(MethodId::MatrixInverse)));
        let left = solve_ok(
            &Expr::mul(vec![matrix.clone(), inverse.clone()]),
            &Opts::new(),
        );
        let right = solve_ok(
            &Expr::mul(vec![inverse.clone(), matrix.clone()]),
            &Opts::new(),
        );
        let size = match matrix {
            Expr::Matrix(rows) => rows.len(),
            _ => 2,
        };
        let identity = diag(&vec![1; size]);
        assert_eq!(norm(&answer_expr(&left)), norm(&identity));
        assert_eq!(norm(&answer_expr(&right)), norm(&identity));
        record(
            MethodId::MatrixInverse,
            2,
            &left.answer,
            &solve_ok(
                &Expr::mul(vec![matrix.clone(), inverse.clone()]),
                &Opts::new(),
            )
            .answer,
        );
        record(
            MethodId::MatrixInverse,
            2,
            &right.answer,
            &solve_ok(
                &Expr::mul(vec![inverse.clone(), matrix.clone()]),
                &Opts::new(),
            )
            .answer,
        );
    }
}

#[test]
fn inverse_round_trip_fuzz() {
    let mut rng = Rng(0x5255_5354_4D35_0003);
    for _ in 0..80 {
        let a = rng.nonzero(-5, 5);
        let b = rng.nonzero(-5, 5);
        let matrix = diag(&[a, b]);
        let inverse = answer_expr(&solve_ok(&matrix, &forced(MethodId::MatrixInverse)));
        let product = Expr::mul(vec![matrix.clone(), inverse.clone()]);
        let first = solve_ok(&product, &Opts::new());
        let identity = diag(&[1, 1]);
        assert_eq!(norm(&answer_expr(&first)), norm(&identity));
        let second = solve_ok(&product, &Opts::new());
        record(MethodId::MatrixInverse, 2, &first.answer, &second.answer);
    }
}

#[test]
fn rank_stability_counts() {
    for _ in 0..80 {
        let problem = mat(vec![vec![1, 2], vec![2, 4]]);
        let base = solve_ok(&problem, &forced(MethodId::MatrixRank));
        record(
            MethodId::MatrixRank,
            1,
            &base.answer,
            &solve_ok(&reorder_expr(&problem), &forced(MethodId::MatrixRank)).answer,
        );
    }
}

#[test]
fn arith_extra_counts() {
    for _ in 0..80 {
        let problem = Expr::add(vec![diag(&[1, 2]), diag(&[3, 4])]);
        let base = solve_ok(&problem, &Opts::new());
        record(
            MethodId::MatrixArith,
            1,
            &base.answer,
            &solve_ok(&reorder_expr(&problem), &Opts::new()).answer,
        );
    }
}
