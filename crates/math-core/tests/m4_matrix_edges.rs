//! M4-07 matrix regression edges found by fuzzing and blind review.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::ast::{Answer, Expr, MethodId, Opts, Unsupported};
use math_core::canon::canon;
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

#[test]
fn arith_1x1_zero_matrix_verifies() {
    let problem = Expr::add(vec![
        mat(vec![vec![-1]]),
        Expr::mul(vec![i(-1), mat(vec![vec![-1]])]),
    ]);
    let solution = solve(&problem, &Opts::new()).unwrap();
    assert!(verify(&solution).passed());
    let Answer::Expr(value) = &solution.answer else {
        panic!("expected expression answer");
    };
    assert_eq!(canon(value).unwrap(), mat(vec![vec![0]]));
}

#[test]
fn eigen_complex_requires_allow_complex() {
    let problem = mat(vec![vec![0, -1], vec![1, 0]]);
    let opts = Opts::new().with_method(MethodId::MatrixEigen);
    assert_eq!(
        solve(&problem, &opts).unwrap_err(),
        Unsupported::OutOfScope("complex_eigenvalues_require_allow_complex")
    );
}
