//! V2.6 linear-algebra decomposition acceptance tests.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::ast::{Answer, Expr, MethodId, Opts, Solution};
use math_core::{parse_protocol, solve, to_expr, verify};

fn solved(protocol: &str) -> Solution {
    let node = parse_protocol(protocol).expect("parse protocol");
    let expr = to_expr(&node).expect("convert protocol");
    let solution = solve(&expr, &Opts::new()).expect("solve");
    assert!(
        verify(&solution).passed(),
        "verification failed for {protocol}: {:?}",
        verify(&solution)
    );
    solution
}

fn matrix_arg(solution: &Solution, index: usize) -> Expr {
    solution.steps.last().expect("steps").args[index].clone()
}

fn corrupt_last_arg(solution: &mut Solution, index: usize, row: usize, column: usize) {
    let last = solution.steps.last_mut().expect("steps");
    let Expr::Matrix(rows) = &mut last.args[index] else {
        panic!("expected matrix argument");
    };
    rows[row][column] = Expr::add(vec![rows[row][column].clone(), Expr::int(1)]);
}

#[test]
fn inverse_accepts_unary_minus_product_exponent() {
    let solution = solved("{mat({mat_row({1},{2})},{mat_row({3},{4})})^-1}");
    assert_eq!(solution.method, MethodId::MatrixInverse);
    assert!(matches!(solution.answer, Answer::Expr(Expr::Matrix(_))));
}

#[test]
fn lu_two_by_two_without_pivoting_is_clean() {
    let solution = solved("{lu({mat({mat_row({4},{3})},{mat_row({6},{3})})})}");
    assert_eq!(solution.method, MethodId::MatrixLu);
    assert_eq!(
        matrix_arg(&solution, 2),
        Expr::matrix(vec![
            vec![Expr::int(1), Expr::int(0)],
            vec![Expr::int(0), Expr::int(1)],
        ])
    );
}

#[test]
fn lu_three_by_three_with_pivoting_verifies() {
    let solution = solved(
        "{lu({mat({mat_row({1},{2},{3})},{mat_row({4},{5},{6})},{mat_row({7},{8},{10})})})}",
    );
    assert_eq!(solution.method, MethodId::MatrixLu);
}

#[test]
fn lu_rejects_corrupted_lower_factor() {
    let mut solution = solved("{lu({mat({mat_row({4},{3})},{mat_row({6},{3})})})}");
    corrupt_last_arg(&mut solution, 0, 1, 0);
    assert!(!verify(&solution).passed());
}

#[test]
fn qr_two_by_two_is_orthonormal() {
    let solution = solved("{qr({mat({mat_row({1},{1})},{mat_row({1},{0})})})}");
    assert_eq!(solution.method, MethodId::MatrixQr);
}

#[test]
fn qr_three_by_three_gram_schmidt() {
    let solution = solved(
        "{gram_schmidt({mat({mat_row({1},{1},{0})},{mat_row({0},{1},{1})},{mat_row({0},{0},{1})})})}",
    );
    assert_eq!(solution.method, MethodId::MatrixQr);
}

#[test]
fn qr_rejects_corrupted_orthonormal_factor() {
    let mut solution = solved("{qr({mat({mat_row({1},{1})},{mat_row({1},{0})})})}");
    corrupt_last_arg(&mut solution, 0, 0, 0);
    assert!(!verify(&solution).passed());
}

#[test]
fn nullspace_rank_deficient_has_one_vector() {
    let solution = solved("{nullspace({mat({mat_row({1},{2})},{mat_row({2},{4})})})}");
    assert_eq!(solution.method, MethodId::MatrixSubspace);
    assert_eq!(solution.steps.last().expect("steps").args.len(), 1);
}

#[test]
fn nullspace_full_column_rank_is_trivial() {
    let solution = solved("{nullspace({mat({mat_row({1},{0})},{mat_row({0},{1})})})}");
    let vector = matrix_arg(&solution, 0);
    assert_eq!(
        vector,
        Expr::matrix(vec![vec![Expr::int(0)], vec![Expr::int(0)]])
    );
}

#[test]
fn nullspace_rejects_corrupted_basis_vector() {
    let mut solution = solved("{nullspace({mat({mat_row({1},{2})},{mat_row({2},{4})})})}");
    corrupt_last_arg(&mut solution, 0, 0, 0);
    assert!(!verify(&solution).passed());
}

#[test]
fn colspace_emits_pivot_columns() {
    let solution = solved("{colspace({mat({mat_row({1},{2},{3})},{mat_row({4},{5},{6})})})}");
    assert_eq!(solution.method, MethodId::MatrixSubspace);
    assert_eq!(solution.steps.last().expect("steps").args.len(), 2);
}

#[test]
fn colspace_rejects_non_column_vector() {
    let mut solution = solved("{colspace({mat({mat_row({1},{2},{3})},{mat_row({4},{5},{6})})})}");
    corrupt_last_arg(&mut solution, 0, 0, 0);
    assert!(!verify(&solution).passed());
}

#[test]
fn lu_rejects_forged_after_and_answer_with_valid_args() {
    let mut solution = solved("{lu({mat({mat_row({4},{3})},{mat_row({6},{3})})})}");
    let forged = to_expr(
        &parse_protocol("{system({=({L},{mat({mat_row({1},{0})},{mat_row({99},{1})})})},{=({U},{mat({mat_row({4},{3})},{mat_row({0},{1})})})},{=({P},{mat({mat_row({1},{0})},{mat_row({0},{1})})})})}")
            .expect("parse"),
    )
    .expect("expr");
    solution.steps.last_mut().expect("steps").after = forged.clone();
    solution.answer = Answer::Expr(forged);
    assert!(!verify(&solution).passed());
}

#[test]
fn nullspace_rectangular_2x3_verifies() {
    let solution = solved("{nullspace({mat({mat_row({1},{2},{3})},{mat_row({4},{5},{6})})})}");
    assert_eq!(solution.method, MethodId::MatrixSubspace);
    let Expr::Matrix(rows) = matrix_arg(&solution, 0) else {
        panic!("expected basis column vector");
    };
    assert_eq!(rows.len(), 3);
}
