//! End-to-end coverage for numeric 2x2 linear systems (M2-13a).
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use std::collections::BTreeMap;

use math_core::ast::{Answer, Confidence, Expr, MethodId, Obligation, Opts, Solution, SymbolId};
use math_core::{parse_protocol, solve, to_expr, verify};

const UNIQUE_2X2: &str = "{system({=({x+y},{3})},{=({x-y},{1})})}";
const DEGENERATE_2X2: &str = "{system({=({x+y},{2})},{=({2x+2y},{4})})}";
const INCONSISTENT_2X2: &str = "{system({=({x+y},{1})},{=({x+y},{2})})}";

fn expression(input: &str) -> Expr {
    to_expr(&parse_protocol(input).unwrap()).unwrap()
}

fn solve_ok(input: &str) -> Solution {
    let solution = solve(&expression(input), &Opts::default()).unwrap();
    assert!(verify(&solution).passed(), "{input}");
    assert_eq!(solution.confidence, Confidence::Proved, "{input}");
    solution
}

fn solve_forced(input: &str, method: MethodId) -> Solution {
    let solution = solve(&expression(input), &Opts::default().with_method(method)).unwrap();
    assert!(verify(&solution).passed(), "{input} {method:?}");
    solution
}

fn assignments(solution: &Solution) -> &BTreeMap<SymbolId, Expr> {
    match &solution.answer {
        Answer::SystemSolution { assignments, .. } => assignments,
        other => panic!("expected system solution, got {other:?}"),
    }
}

fn free_vars(solution: &Solution) -> &[SymbolId] {
    match &solution.answer {
        Answer::SystemSolution { free_vars, .. } => free_vars,
        other => panic!("expected system solution, got {other:?}"),
    }
}

fn value(solution: &Solution, name: &str) -> Expr {
    assignments(solution)
        .get(&SymbolId::new(name))
        .cloned()
        .unwrap_or_else(|| panic!("missing assignment for {name}"))
}

fn assert_values(solution: &Solution, expected: &[(&str, Expr)]) {
    for (name, value) in expected {
        assert_eq!(&self::value(solution, name), value, "{name}");
    }
}

fn assert_free(solution: &Solution, expected: &[&str]) {
    let actual = free_vars(solution)
        .iter()
        .map(SymbolId::as_str)
        .collect::<Vec<_>>();
    assert_eq!(actual, expected);
}

fn assert_no_solution(solution: &Solution) {
    assert_eq!(
        solution.answer,
        Answer::NoSolution {
            base_set: math_core::ast::BaseSet::Real
        }
    );
    assert_eq!(
        solution.steps.last().map(|step| &step.obligation),
        Some(&Obligation::NoSolutionProof)
    );
}

macro_rules! values_test {
    ($(($name:ident, $input:expr, [$(($var:literal, $val:expr)),+ $(,)?])),+ $(,)?) => {
        $(#[test] fn $name() { assert_values(&solve_ok($input), &[$(($var, $val)),+]); })+
    };
}

macro_rules! forced_method_test {
    ($(($name:ident, $input:expr, $method:expr)),+ $(,)?) => {
        $(#[test] fn $name() { assert_eq!(solve_forced($input, $method).method, $method); })+
    };
}

values_test!(
    (
        unique_2x2_values,
        UNIQUE_2X2,
        [("x", Expr::int(2)), ("y", Expr::int(1))]
    ),
    (
        fractions_2x2_values,
        "{system({=({2x+3y},{12})},{=({x-y},{1})})}",
        [("x", Expr::int(3)), ("y", Expr::int(2))]
    ),
    (
        rational_roots_2x2_values,
        "{system({=({2x+3y},{1})},{=({x-y},{2})})}",
        [("x", Expr::rat(7, 5)), ("y", Expr::rat(-3, 5))]
    ),
    (
        integer_roots_2x2_values,
        "{system({=({3x+2y},{1})},{=({2x-5y},{7})})}",
        [("x", Expr::int(1)), ("y", Expr::int(-1))]
    ),
);

forced_method_test!(
    (forced_gaussian_2x2, UNIQUE_2X2, MethodId::SystemGaussian),
    (
        forced_substitution_2x2,
        UNIQUE_2X2,
        MethodId::SystemSubstitution
    ),
    (
        forced_elimination_2x2,
        UNIQUE_2X2,
        MethodId::SystemElimination
    ),
    (forced_cramer_2x2, UNIQUE_2X2, MethodId::SystemCramer),
    (
        forced_matrix_inverse_2x2,
        UNIQUE_2X2,
        MethodId::SystemMatrixInverse
    ),
);

#[test]
fn unique_2x2_is_gaussian() {
    assert_eq!(solve_ok(UNIQUE_2X2).method, MethodId::SystemGaussian);
}

#[test]
fn unique_2x2_has_four_alternatives() {
    assert_eq!(solve_ok(UNIQUE_2X2).alternatives.len(), 4);
}

#[test]
fn unique_2x2_alternatives_agree() {
    let solution = solve_ok(UNIQUE_2X2);
    for alternative in &solution.alternatives {
        assert_eq!(alternative.answer, solution.answer);
    }
}

#[test]
fn unique_2x2_alternative_methods_are_distinct() {
    let solution = solve_ok(UNIQUE_2X2);
    let mut methods = solution
        .alternatives
        .iter()
        .map(|alternative| alternative.method)
        .collect::<Vec<_>>();
    methods.sort();
    methods.dedup();
    assert_eq!(methods.len(), 4);
}

#[test]
fn unique_2x2_emits_system_steps() {
    let solution = solve_ok(UNIQUE_2X2);
    assert!(solution.steps.iter().any(|step| matches!(
        step.obligation,
        Obligation::SystemEquivStep
            | Obligation::SystemSubstitution
            | Obligation::MatrixStep { .. }
    )));
}

#[test]
fn degenerate_2x2_has_one_free_variable() {
    assert_free(&solve_ok(DEGENERATE_2X2), &["y"]);
}

#[test]
fn degenerate_2x2_assignment_is_parametric() {
    assert_eq!(
        value(&solve_ok(DEGENERATE_2X2), "x"),
        Expr::add(vec![
            Expr::int(2),
            Expr::mul(vec![Expr::int(-1), Expr::sym("y")]),
        ])
    );
}

#[test]
fn degenerate_2x2_is_gaussian_only() {
    let solution = solve_ok(DEGENERATE_2X2);
    assert_eq!(solution.method, MethodId::SystemGaussian);
    assert!(solution.alternatives.is_empty());
}

#[test]
fn inconsistent_2x2_is_no_solution() {
    assert_no_solution(&solve_ok(INCONSISTENT_2X2));
}

#[test]
fn inconsistent_2x2_is_gaussian_only() {
    let solution = solve_ok(INCONSISTENT_2X2);
    assert_eq!(solution.method, MethodId::SystemGaussian);
    assert!(solution.alternatives.is_empty());
}

#[test]
fn forced_gaussian_degenerate() {
    let solution = solve_forced(DEGENERATE_2X2, MethodId::SystemGaussian);
    assert_free(&solution, &["y"]);
}

#[test]
fn forced_gaussian_inconsistent() {
    assert_no_solution(&solve_forced(INCONSISTENT_2X2, MethodId::SystemGaussian));
}

#[test]
fn fractional_2x2_solves_with_all_methods() {
    let input =
        "{system({=({frac({x},{2})+frac({y},{3})},{-3})},{=({frac({x},{3})-frac({y},{2})},{1})})}";
    let solution = solve_ok(input);
    assert_eq!(value(&solution, "x"), Expr::rat(-42, 13));
    assert_eq!(value(&solution, "y"), Expr::rat(-54, 13));
    assert_eq!(solution.alternatives.len(), 4);
}

#[test]
fn common_radical_factor_2x2_solves_with_all_methods() {
    let input = "system({=({frac({15*x},{root2({2})})+frac({7*y},{root2({2})})-frac({11},{root2({2})})},{0})},{=({frac({15*x},{root2({2})})-frac({3*y},{root2({2})})-frac({31},{root2({2})})},{0})})";
    let solution = solve_ok(input);
    assert_eq!(value(&solution, "x"), Expr::rat(5, 3));
    assert_eq!(value(&solution, "y"), Expr::int(-2));
    assert_eq!(solution.alternatives.len(), 4);
}
