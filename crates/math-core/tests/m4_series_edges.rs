//! M4-08 series edge cases: zero series and the unit-ratio root test.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::ast::{
    Answer, ConvergenceVerdict, Expr, MethodId, Opts, SeriesTestKind, Solution, SymbolId,
};
use math_core::canon::canon;
use math_core::{solve, verify};

fn var(name: &str) -> SymbolId {
    SymbolId::new(name)
}
fn sym(name: &str) -> Expr {
    Expr::Symbol(var(name))
}
fn int(value: i64) -> Expr {
    Expr::int(value)
}
fn inf() -> Expr {
    Expr::infinity()
}
fn norm(expr: &Expr) -> Expr {
    canon(expr).unwrap()
}
fn solved(problem: &Expr) -> Solution {
    let solution = solve(problem, &Opts::new()).unwrap();
    assert!(verify(&solution).passed());
    solution
}
fn series_answer(solution: &Solution) -> (ConvergenceVerdict, SeriesTestKind) {
    match &solution.answer {
        Answer::Series(value) => (value.verdict, value.test),
        _ => panic!("expected series answer"),
    }
}
fn series_sum(solution: &Solution) -> Option<Expr> {
    match &solution.answer {
        Answer::Series(value) => value.sum.clone(),
        _ => panic!("expected series answer"),
    }
}

#[test]
fn zero_series_converges_absolutely() {
    let problem = Expr::sum(int(0), var("n"), int(1), inf());
    let solution = solved(&problem);
    assert_eq!(solution.method, MethodId::SeriesConvergence);
    assert_eq!(
        series_answer(&solution),
        (
            ConvergenceVerdict::ConvergesAbsolutely,
            SeriesTestKind::Geometric
        )
    );
    assert_eq!(
        series_sum(&solution).map(|value| norm(&value)),
        Some(int(0))
    );
}

#[test]
fn root_test_unit_ratio_uses_nth_term() {
    let problem = Expr::sum(Expr::pow(int(-1), sym("n")), var("n"), int(1), inf());
    let solution = solved(&problem);
    assert_eq!(
        series_answer(&solution),
        (
            ConvergenceVerdict::Diverges,
            SeriesTestKind::NthTermDivergence
        )
    );
}
