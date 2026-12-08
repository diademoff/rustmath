//! Advanced algebra coverage for reciprocal polynomials, exponentials,
//! logarithmic verification, interval absolute equations and inequalities.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::ast::{Answer, Confidence, Expr, FuncKind, Interval, Opts, Solution};
use math_core::{parse_protocol, solve, to_expr, verify};

fn expression(input: &str) -> Expr {
    to_expr(&parse_protocol(input).unwrap()).unwrap()
}

fn solve_ok(input: &str) -> Solution {
    let solution = solve(&expression(input), &Opts::new()).unwrap();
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

fn intervals(solution: &Solution) -> Vec<String> {
    match &solution.answer {
        Answer::IntervalSet { intervals, .. } => {
            intervals.iter().map(Interval::to_string).collect()
        }
        other => panic!("expected intervals, got {other:?}"),
    }
}

fn assert_intervals(input: &str, expected: &[&str]) {
    let found = intervals(&solve_ok(input));
    let expected = expected
        .iter()
        .map(|value| (*value).to_string())
        .collect::<Vec<_>>();
    assert_eq!(found, expected, "{input}");
}

fn num(value: i64) -> Expr {
    Expr::int(value)
}

fn rational(numerator: i64, denominator: i64) -> Expr {
    Expr::rat(numerator, denominator)
}

fn sqrt(value: i64) -> Expr {
    Expr::func(FuncKind::Sqrt, vec![Expr::int(value)])
}

fn minus(value: Expr) -> Expr {
    Expr::mul(vec![num(-1), value])
}

fn log(value: Expr, base: Expr) -> Expr {
    Expr::log(value, base)
}

#[test]
fn reciprocal_quartic_shifted_two() {
    assert_roots(
        "{x^4-5*x^3+6*x^2-5*x+1=0}",
        &[
            Expr::add(vec![num(2), minus(sqrt(3))]),
            Expr::add(vec![num(2), sqrt(3)]),
        ],
    );
}

#[test]
fn reciprocal_quartic_golden() {
    assert_roots(
        "{x^4-3*x^3+2*x^2-3*x+1=0}",
        &[
            Expr::add(vec![
                rational(3, 2),
                Expr::mul(vec![rational(-1, 2), sqrt(5)]),
            ]),
            Expr::add(vec![
                rational(3, 2),
                Expr::mul(vec![rational(1, 2), sqrt(5)]),
            ]),
        ],
    );
}

#[test]
fn reciprocal_quartic_two_and_sqrt_three() {
    assert_roots(
        "{x^4-4*x^3+2*x^2-4*x+1=0}",
        &[
            Expr::add(vec![num(2), minus(sqrt(3))]),
            Expr::add(vec![num(2), sqrt(3)]),
        ],
    );
}

#[test]
fn exponential_cubic_substitution() {
    assert_roots("{8^x-3*2^x+2=0}", &[num(0)]);
}

#[test]
fn exponential_degenerate_common_factor() {
    assert_roots("{4^x-2^x=0}", &[num(0)]);
}

#[test]
fn exponential_different_base_takes_logs() {
    assert_roots("{2^x=3^(x-1)}", &[log(num(3), rational(3, 2))]);
}

#[test]
fn logarithm_irrational_root_sums() {
    assert_roots(
        "{log({x},{2})+log({x+6},{2})=3}",
        &[Expr::add(vec![num(-3), sqrt(17)])],
    );
}

#[test]
fn logarithm_product_same_base() {
    assert_roots("{log({x+1},{2})+log({x+3},{2})=3}", &[num(1)]);
}

#[test]
fn logarithm_base_change() {
    assert_roots("{log({x},{4})+log({x},{2})=3}", &[num(4)]);
}

#[test]
fn absolute_equation_interval_solution() {
    assert_intervals("{abs({x-1})+abs({x+2})=3}", &["[-2, 1]"]);
}

#[test]
fn radical_inequality_linear_rhs() {
    assert_intervals("{root2({x+2})>x}", &["[-2, 2)"]);
}

#[test]
fn nested_absolute_inequality() {
    assert_intervals("{abs({abs({x-1})-2})<=3}", &["[-4, 6]"]);
}

#[test]
fn logarithm_inequality_fractional_base() {
    assert_intervals("{log({x+1},{1/2})>=-2}", &["(-1, 3]"]);
}
