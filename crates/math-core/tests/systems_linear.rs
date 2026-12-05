//! End-to-end coverage for numeric 2x2 and 3x3 linear systems (M2-13a).
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use std::collections::BTreeMap;

use math_core::ast::{
    Answer, Confidence, Expr, MethodId, Obligation, Opts, Solution, SymbolId, Unsupported,
};
use math_core::{parse_protocol, solve, to_expr, verify};

const UNIQUE_2X2: &str = "{system({=({x+y},{3})},{=({x-y},{1})})}";
const UNIQUE_3X3: &str = "{system({=({x+y+z},{6})},{=({x-y},{0})},{=({y-z},{0})})}";
const ZERO_PIVOT_3X3: &str = "{system({=({y+z},{5})},{=({x+z},{4})},{=({x+y},{3})})}";
const DEGENERATE_2X2: &str = "{system({=({x+y},{2})},{=({2x+2y},{4})})}";
const DEGENERATE_3X3: &str = "{system({=({x+y+z},{3})},{=({2x+2y+2z},{6})},{=({x-y},{1})})}";
const DEGENERATE_3X3_TWO_FREE: &str =
    "{system({=({x+y+z},{3})},{=({2x+2y+2z},{6})},{=({3x+3y+3z},{9})})}";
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

macro_rules! forced_values_test {
    ($(($name:ident, $input:expr, $method:expr, [$(($var:literal, $val:expr)),+ $(,)?])),+ $(,)?) => {
        $(#[test] fn $name() { assert_values(&solve_forced($input, $method), &[$(($var, $val)),+]); })+
    };
}

macro_rules! rejects {
    ($(($name:ident, $input:expr, $expected:expr)),+ $(,)?) => {
        $(#[test] fn $name() {
            assert_eq!(solve(&expression($input), &Opts::default()), Err($expected));
        })+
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
    (
        unique_3x3_values,
        UNIQUE_3X3,
        [
            ("x", Expr::int(2)),
            ("y", Expr::int(2)),
            ("z", Expr::int(2))
        ]
    ),
    (
        zero_pivot_3x3_values,
        ZERO_PIVOT_3X3,
        [
            ("x", Expr::int(1)),
            ("y", Expr::int(2)),
            ("z", Expr::int(3))
        ]
    ),
    (
        overdetermined_3x2_consistent_values,
        "{system({=({x+y},{3})},{=({x-y},{1})},{=({2x+y},{5})})}",
        [("x", Expr::int(2)), ("y", Expr::int(1))]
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

forced_values_test!(
    (
        forced_gaussian_3x3,
        UNIQUE_3X3,
        MethodId::SystemGaussian,
        [
            ("x", Expr::int(2)),
            ("y", Expr::int(2)),
            ("z", Expr::int(2))
        ]
    ),
    (
        forced_substitution_3x3,
        UNIQUE_3X3,
        MethodId::SystemSubstitution,
        [
            ("x", Expr::int(2)),
            ("y", Expr::int(2)),
            ("z", Expr::int(2))
        ]
    ),
    (
        forced_elimination_3x3,
        UNIQUE_3X3,
        MethodId::SystemElimination,
        [
            ("x", Expr::int(2)),
            ("y", Expr::int(2)),
            ("z", Expr::int(2))
        ]
    ),
    (
        forced_cramer_3x3,
        UNIQUE_3X3,
        MethodId::SystemCramer,
        [
            ("x", Expr::int(2)),
            ("y", Expr::int(2)),
            ("z", Expr::int(2))
        ]
    ),
    (
        forced_matrix_inverse_3x3,
        UNIQUE_3X3,
        MethodId::SystemMatrixInverse,
        [
            ("x", Expr::int(2)),
            ("y", Expr::int(2)),
            ("z", Expr::int(2))
        ]
    ),
);

#[test]
fn unique_2x2_is_gaussian() {
    assert_eq!(solve_ok(UNIQUE_2X2).method, MethodId::SystemGaussian);
}

#[test]
fn zero_pivot_3x3_is_gaussian() {
    assert_eq!(solve_ok(ZERO_PIVOT_3X3).method, MethodId::SystemGaussian);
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
    assert!(
        solution
            .steps
            .iter()
            .any(|step| step.obligation == Obligation::SystemEquivStep)
    );
}

#[test]
fn unique_3x3_is_gaussian_with_four_alternatives() {
    let solution = solve_ok(UNIQUE_3X3);
    assert_eq!(solution.method, MethodId::SystemGaussian);
    assert_eq!(solution.alternatives.len(), 4);
}

#[test]
fn unique_3x3_alternatives_agree() {
    let solution = solve_ok(UNIQUE_3X3);
    for alternative in &solution.alternatives {
        assert_eq!(alternative.answer, solution.answer);
    }
}

#[test]
fn zero_pivot_3x3_every_alternative_verifies() {
    let solution = solve_ok(ZERO_PIVOT_3X3);
    assert!(
        solution
            .alternatives
            .iter()
            .all(|alternative| alternative.confidence == Confidence::Proved)
    );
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
fn degenerate_3x3_one_free_variable() {
    let solution = solve_ok(DEGENERATE_3X3);
    assert_free(&solution, &["z"]);
    assert_eq!(assignments(&solution).len(), 2);
}

#[test]
fn degenerate_3x3_assignments_are_parametric() {
    let solution = solve_ok(DEGENERATE_3X3);
    assert_eq!(
        value(&solution, "x"),
        Expr::add(vec![
            Expr::int(2),
            Expr::mul(vec![Expr::rat(-1, 2), Expr::sym("z")]),
        ])
    );
}

#[test]
fn degenerate_3x3_two_free_variables() {
    let solution = solve_ok(DEGENERATE_3X3_TWO_FREE);
    assert_free(&solution, &["y", "z"]);
    assert_eq!(
        value(&solution, "x"),
        Expr::add(vec![
            Expr::int(3),
            Expr::mul(vec![Expr::int(-1), Expr::sym("y")]),
            Expr::mul(vec![Expr::int(-1), Expr::sym("z")]),
        ])
    );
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
fn inconsistent_3x3_is_no_solution() {
    assert_no_solution(&solve_ok(
        "{system({=({x+y+z},{1})},{=({x+y+z},{2})},{=({x-y},{0})})}",
    ));
}

#[test]
fn overdetermined_3x2_consistent_is_gaussian_only() {
    let solution = solve_ok("{system({=({x+y},{3})},{=({x-y},{1})},{=({2x+y},{5})})}");
    assert_eq!(solution.method, MethodId::SystemGaussian);
}

#[test]
fn overdetermined_3x2_inconsistent_is_no_solution() {
    assert_no_solution(&solve_ok(
        "{system({=({x+y},{3})},{=({x-y},{1})},{=({x+y},{4})})}",
    ));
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

rejects!(
    (
        nonlinear_system_is_out_of_scope,
        "{system({=({x^2+y^2},{5})},{=({x-y},{1})})}",
        Unsupported::OutOfScope("nonlinear_systems: M4")
    ),
    (
        cross_term_system_is_out_of_scope,
        "{system({=({x*y},{3})},{=({x-y},{1})})}",
        Unsupported::OutOfScope("nonlinear_systems: M4")
    ),
    (
        four_by_four_system_is_out_of_scope,
        "{system({=({a+b},{1})},{=({b+c},{1})},{=({c+d},{1})},{=({d+a},{1})})}",
        Unsupported::OutOfScope("systems_over_3x3: M4")
    ),
    (
        parametric_system_needs_unknowns,
        "{system({=({a*x+y},{1})},{=({x+a*y},{1})})}",
        Unsupported::NeedsAssumption {
            reason: "parametric_system_specify_unknowns",
            symbols: vec![SymbolId::new("a"), SymbolId::new("x"), SymbolId::new("y")],
        }
    ),
);

#[test]
fn declared_parametric_system_solves() {
    let opts = Opts::default().with_system_vars(vec![SymbolId::new("x"), SymbolId::new("y")]);
    let solution = solve(
        &expression("{system({=({a*x+y},{1})},{=({x+a*y},{1})})}"),
        &opts,
    )
    .unwrap();
    assert_eq!(solution.method, MethodId::SystemParametric);
    assert!(verify(&solution).passed());
}

rejects!(
    (
        invalid_system_non_equation_child,
        "{system({=({x+y},{3})},{x-y})}",
        Unsupported::OutOfScope("invalid_system")
    ),
    (
        invalid_system_single_equation,
        "{system({=({x+y},{3})})}",
        Unsupported::OutOfScope("invalid_system")
    ),
);

#[test]
fn explicit_system_vars_are_sorted() {
    let opts = Opts::default().with_system_vars(vec![SymbolId::new("y"), SymbolId::new("x")]);
    let solution = solve(&expression(UNIQUE_2X2), &opts).unwrap();
    assert!(verify(&solution).passed());
    assert_eq!(
        solution.target_vars,
        vec![SymbolId::new("x"), SymbolId::new("y")]
    );
}

#[test]
fn underdetermined_2x3_with_declared_unknowns() {
    let opts = Opts::default().with_system_vars(vec![
        SymbolId::new("x"),
        SymbolId::new("y"),
        SymbolId::new("z"),
    ]);
    let solution = solve(
        &expression("{system({=({x+y+z},{3})},{=({x-y},{1})})}"),
        &opts,
    )
    .unwrap();
    assert!(verify(&solution).passed());
    assert_free(&solution, &["z"]);
}

#[test]
fn alternative_answers_match_primary_answer() {
    let solution = solve_ok(UNIQUE_3X3);
    for alternative in &solution.alternatives {
        assert_eq!(
            assignments(&solution),
            match &alternative.answer {
                Answer::SystemSolution { assignments, .. } => assignments,
                other => panic!("expected system solution, got {other:?}"),
            }
        );
    }
}

#[test]
fn every_zero_pivot_alternative_emits_steps() {
    let solution = solve_ok(ZERO_PIVOT_3X3);
    assert!(!solution.steps.is_empty());
    for alternative in &solution.alternatives {
        assert!(!alternative.steps.is_empty(), "{:?}", alternative.method);
    }
}
