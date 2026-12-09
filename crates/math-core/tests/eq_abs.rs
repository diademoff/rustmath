//! Absolute-value equation coverage for M2-09.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::ast::{Answer, BaseSet, Confidence, Expr, Obligation, Opts, Solution};
use math_core::{parse_protocol, solve, to_expr, verify};

fn expr(input: &str) -> Expr {
    to_expr(&parse_protocol(input).unwrap()).unwrap()
}

fn solve_ok(input: &str) -> Solution {
    let solution = solve(&expr(input), &Opts::new()).unwrap();
    let report = verify(&solution);
    assert!(report.passed(), "{input}: {report:?}");
    assert_eq!(solution.confidence, Confidence::Proved, "{input}");
    solution
}

fn roots(solution: &Solution) -> Vec<Expr> {
    match &solution.answer {
        Answer::RootSet { roots, .. } => roots.iter().map(|root| root.expr.clone()).collect(),
        other => panic!("expected roots, got {other:?}"),
    }
}

fn assert_roots(input: &str, expected: &[Expr]) {
    let mut found = roots(&solve_ok(input));
    let mut expected = expected.to_vec();
    found.sort();
    expected.sort();
    assert_eq!(found, expected, "{input}");
}

fn num(value: i64) -> Expr {
    Expr::int(value)
}

fn rational(numerator: i64, denominator: i64) -> Expr {
    Expr::rat(numerator, denominator)
}

fn assert_no_solution(input: &str) {
    assert_eq!(
        solve_ok(input).answer,
        Answer::NoSolution {
            base_set: BaseSet::Real
        },
        "{input}"
    );
}

fn discarded(input: &str) -> Vec<Expr> {
    let solution = solve_ok(input);
    let last = solution.steps.last().expect("answer step");
    match &last.obligation {
        Obligation::DomainFilter { discarded } => discarded.clone(),
        other => panic!("expected a domain filter, got {other:?}"),
    }
}

#[test]
fn abs_value_three() {
    assert_roots("{abs({x})=3}", &[num(-3), num(3)]);
}

#[test]
fn abs_value_zero() {
    assert_roots("{abs({x})=0}", &[num(0)]);
}

#[test]
fn abs_value_negative_has_no_solution() {
    assert_no_solution("{abs({x})=-1}");
}

#[test]
fn abs_linear_rhs_discards_negative_branch() {
    assert_roots("{abs({x-1})=2*x-5}", &[num(4)]);
    assert_eq!(discarded("{abs({x-1})=2*x-5}"), vec![num(2)]);
}

#[test]
fn abs_two_sides() {
    assert_roots("{abs({2*x-1})=abs({x+3})}", &[rational(-2, 3), num(4)]);
}

#[test]
fn abs_two_terms_linear() {
    assert_roots("{abs({x-1})+abs({x-3})=4}", &[num(0), num(4)]);
}

#[test]
fn abs_shifted_constant() {
    assert_roots("{abs({x+2})=5}", &[num(-7), num(3)]);
}

#[test]
fn abs_two_sides_constant() {
    assert_roots("{abs({x})=abs({4})}", &[num(-4), num(4)]);
}

#[test]
fn abs_scaled_argument() {
    assert_roots("{abs({2*x})=6}", &[num(-3), num(3)]);
}

#[test]
fn abs_zero_shift() {
    assert_roots("{abs({x-2})=0}", &[num(2)]);
}

#[test]
fn abs_linear_rhs_keeps_zero() {
    assert_roots("{abs({x-1})=x+1}", &[num(0)]);
}

#[test]
fn abs_linear_rhs_discards_one_branch() {
    assert_roots("{abs({x+1})=2*x}", &[num(1)]);
    assert_eq!(discarded("{abs({x+1})=2*x}"), vec![rational(-1, 3)]);
}

#[test]
fn abs_two_terms_larger_constant() {
    assert_roots("{abs({x-1})+abs({x-3})=6}", &[num(-1), num(5)]);
}

#[test]
fn abs_scaled_shifted_argument() {
    assert_roots("{abs({3*x-2})=7}", &[rational(-5, 3), num(3)]);
}

#[test]
fn nested_abs_equations_solve_all_branches() {
    assert_roots(
        "{abs({abs({x-3})-4})=3}",
        &[num(-4), num(2), num(4), num(10)],
    );
    assert_roots("{abs({abs({x-3})-3})=4}", &[num(-4), num(10)]);
    assert_roots("{abs({abs({x-4})-2})=2}", &[num(0), num(4), num(8)]);
}
