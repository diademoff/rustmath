//! End-to-end coverage for 3x3 and edge-case linear systems (M2-13a).
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::ast::{
    Answer, Confidence, Expr, MethodId, Obligation, Opts, Solution, SymbolId, Unsupported,
};
use math_core::{parse_protocol, solve, to_expr, verify};

const UNIQUE_3X3: &str = "{system({=({x+y+z},{6})},{=({x-y},{0})},{=({y-z},{0})})}";
const ZERO_PIVOT_3X3: &str = "{system({=({y+z},{5})},{=({x+z},{4})},{=({x+y},{3})})}";
const DEGENERATE_3X3: &str = "{system({=({x+y+z},{3})},{=({2x+2y+2z},{6})},{=({x-y},{1})})}";
const DEGENERATE_3X3_TWO_FREE: &str =
    "{system({=({x+y+z},{3})},{=({2x+2y+2z},{6})},{=({3x+3y+3z},{9})})}";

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

fn value(solution: &Solution, name: &str) -> Expr {
    match &solution.answer {
        Answer::SystemSolution { assignments, .. } => assignments
            .get(&SymbolId::new(name))
            .cloned()
            .unwrap_or_else(|| panic!("missing assignment for {name}")),
        other => panic!("expected system solution, got {other:?}"),
    }
}

fn assert_values(solution: &Solution, expected: &[(&str, Expr)]) {
    for (name, value) in expected {
        assert_eq!(&self::value(solution, name), value, "{name}");
    }
}

fn assert_free(solution: &Solution, expected: &[&str]) {
    let Answer::SystemSolution { free_vars, .. } = &solution.answer else {
        panic!("expected system solution");
    };
    let actual = free_vars.iter().map(SymbolId::as_str).collect::<Vec<_>>();
    assert_eq!(actual, expected);
}

fn assert_no_solution(solution: &Solution) {
    assert!(matches!(solution.answer, Answer::NoSolution { .. }));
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
fn zero_pivot_3x3_is_gaussian() {
    assert_eq!(solve_ok(ZERO_PIVOT_3X3).method, MethodId::SystemGaussian);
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
fn degenerate_3x3_one_free_variable() {
    let solution = solve_ok(DEGENERATE_3X3);
    assert_free(&solution, &["z"]);
    let Answer::SystemSolution { assignments, .. } = &solution.answer else {
        panic!("expected system solution");
    };
    assert_eq!(assignments.len(), 2);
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

rejects!(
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
fn nonlinear_system_is_solved_by_the_nonlinear_method() {
    let solution = solve_ok("{system({=({x^2+y^2},{5})},{=({x-y},{1})})}");
    assert_eq!(solution.method, MethodId::SystemNonlinear);
    assert!(matches!(
        solution.answer,
        Answer::SolutionTuples { ref tuples, .. } if tuples.len() == 2
    ));
}

#[test]
fn cross_term_system_is_solved_by_substitution() {
    let solution = solve_ok("{system({=({x*y},{3})},{=({x-y},{1})})}");
    assert_eq!(solution.method, MethodId::SystemNonlinear);
    assert!(matches!(
        solution.answer,
        Answer::SolutionTuples { ref tuples, .. } if tuples.len() == 2
    ));
}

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
    let solution = solve(
        &expression("{system({=({x+y},{3})},{=({x-y},{1})})}"),
        &opts,
    )
    .unwrap();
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
    let Answer::SystemSolution {
        assignments: primary,
        ..
    } = &solution.answer
    else {
        panic!("expected system solution");
    };
    for alternative in &solution.alternatives {
        assert_eq!(
            primary,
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
