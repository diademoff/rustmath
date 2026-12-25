//! Wave 4 linear algebra tests: 4x4 1-param linear systems (nonsingular & singular),
//! 2x2 trig-coefficient linear systems auto-detection, 4x4 matrix equation `X*J = J*X`,
//! and rank-deficient QR decomposition with exact rational Gram-Schmidt.
#![forbid(unsafe_code)]
#![allow(clippy::expect_used)]

use math_core::ast::{Answer, Confidence, MethodId, Opts};
use math_core::{parse_protocol, solve_with_report, to_expr_for_solve};

fn solve_proved(proto: &str, opts: &Opts) -> Answer {
    let node = parse_protocol(proto).expect("parse protocol");
    let expr = to_expr_for_solve(&node).expect("to_expr_for_solve");
    let (sol, rep) = solve_with_report(&expr, opts).expect("expected solution");
    assert!(rep.passed(), "verify failed for {proto}: {rep:?}");
    assert_eq!(sol.confidence, Confidence::Proved, "{proto}");
    sol.answer
}

#[test]
fn solves_four_by_four_parametric_linear_systems() {
    let opts = Opts::default();
    // prosk_718 / dem_3_219: nonsingular 4x4 1-param system, det = (λ-1)^3*(λ+3)
    let a1 = solve_proved(
        "{system({=({λ*x_1+x_2+x_3+x_4},{1})},{=({x_1+λ*x_2+x_3+x_4},{1})},{=({x_1+x_2+λ*x_3+x_4},{1})},{=({x_1+x_2+x_3+λ*x_4},{1})})}",
        &opts,
    );
    assert!(matches!(a1, Answer::Conditional { ref branches } if branches.len() == 3));

    // prosk_712 / dem_3_218: identically singular 4x4 with λ only on RHS (rank 2, consistent iff λ=-1)
    let a2 = solve_proved(
        "{system({=({5*x_1-3*x_2+2*x_3+4*x_4},{3})},{=({4*x_1-2*x_2+3*x_3+7*x_4},{1})},{=({8*x_1-6*x_2-x_3-5*x_4},{9})},{=({7*x_1-3*x_2+7*x_3+17*x_4},{λ})})}",
        &opts,
    );
    assert!(matches!(a2, Answer::Conditional { ref branches } if branches.len() == 2));

    // prosk_713: singular 4x4 with λ in A (rank 3 for λ != 0, inconsistent for λ = 0)
    let a3 = solve_proved(
        "{system({=({3*x_1+2*x_2+5*x_3+4*x_4},{3})},{=({2*x_1+3*x_2+6*x_3+8*x_4},{5})},{=({x_1-6*x_2-9*x_3-20*x_4},{-11})},{=({4*x_1+x_2+4*x_3+λ*x_4},{2})})}",
        &opts,
    );
    assert!(matches!(a3, Answer::Conditional { ref branches } if branches.len() == 2));

    // prosk_715 / dem_3_220: singular 4x4 (rank 3 for λ != 8, rank 2 for λ = 8)
    let a4 = solve_proved(
        "{system({=({2*x_1-x_2+3*x_3+4*x_4},{5})},{=({4*x_1-2*x_2+5*x_3+6*x_4},{7})},{=({6*x_1-3*x_2+7*x_3+8*x_4},{9})},{=({λ*x_1-4*x_2+9*x_3+10*x_4},{11})})}",
        &opts,
    );
    assert!(matches!(a4, Answer::Conditional { ref branches } if branches.len() == 2));

    // prosk_714 and prosk_716
    for proto in [
        "{system({=({2*x_1+5*x_2+x_3+3*x_4},{2})},{=({4*x_1+6*x_2+3*x_3+5*x_4},{4})},{=({4*x_1+14*x_2+x_3+7*x_4},{4})},{=({2*x_1-3*x_2+3*x_3+λ*x_4},{7})})}",
        "{system({=({2*x_1+3*x_2+x_3+2*x_4},{3})},{=({4*x_1+6*x_2+3*x_3+4*x_4},{5})},{=({6*x_1+9*x_2+5*x_3+6*x_4},{7})},{=({8*x_1+12*x_2+7*x_3+λ*x_4},{9})})}",
    ] {
        let a = solve_proved(proto, &opts);
        assert!(matches!(a, Answer::Conditional { ref branches } if branches.len() == 2));
    }
}

#[test]
fn solves_trig_coeff_linear_systems_without_explicit_system_vars() {
    let opts = Opts::default();
    // prosk_26
    let a1 = solve_proved(
        "{system({=({x*cos({α})-y*sin({α})},{cos({β})})},{=({x*sin({α})+y*cos({α})},{sin({β})})})}",
        &opts,
    );
    assert!(matches!(a1, Answer::SystemSolution { .. }));

    // prosk_27
    let a2 = solve_proved(
        "{system({=({x*tan({α})+y},{sin({α+β})})},{=({x-y*tan({α})},{cos({α+β})})})}",
        &opts,
    );
    assert!(matches!(a2, Answer::SystemSolution { .. }));
}

#[test]
fn solves_four_by_four_commuting_matrix_equation() {
    // prosk_825: X * J_4 = J_4 * X
    let j = "mat({mat_row({0},{1},{0},{0})},{mat_row({0},{0},{1},{0})},{mat_row({0},{0},{0},{1})},{mat_row({0},{0},{0},{0})})";
    let proto = format!("{{X*{j}={j}*X}}");
    let ans = solve_proved(&proto, &Opts::default());
    assert!(matches!(ans, Answer::Expr(math_core::Expr::Matrix(_))));
}

#[test]
fn solves_rank_deficient_qr_decompositions() {
    let qr = Opts::new().with_method(MethodId::MatrixQr);
    for proto in [
        // prosk_1362 (4x3 rank 2)
        "{mat({mat_row({1},{5},{3})},{mat_row({1},{8},{9})},{mat_row({-1},{-2},{3})},{mat_row({-2},{-3},{8})})}",
        // prosk_1363 (4x4 rank 3)
        "{mat({mat_row({2},{7},{1},{5})},{mat_row({1},{4},{1},{7})},{mat_row({3},{3},{-6},{7})},{mat_row({-1},{-3},{0},{8})})}",
        // prosk_1366 (4x3 rank 2)
        "{mat({mat_row({1},{2},{0})},{mat_row({0},{1},{1})},{mat_row({2},{2},{-2})},{mat_row({1},{3},{1})})}",
        // prosk_1370 (4x4 rank 3)
        "{mat({mat_row({1},{1},{1},{4})},{mat_row({1},{2},{0},{-1})},{mat_row({1},{2},{0},{-3})},{mat_row({1},{-1},{3},{4})})}",
        // prosk_1371 (4x4 rank 3)
        "{mat({mat_row({2},{1},{1},{5})},{mat_row({1},{1},{2},{2})},{mat_row({1},{3},{8},{-2})},{mat_row({-1},{0},{1},{2})})}",
    ] {
        let ans = solve_proved(proto, &qr);
        assert!(matches!(ans, Answer::Expr(math_core::Expr::System(_))));
    }
}
