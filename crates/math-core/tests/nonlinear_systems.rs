//! End-to-end and adversarial coverage for multi-solution nonlinear systems.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use std::collections::BTreeMap;

use math_core::ast::{
    Answer, Completeness, Confidence, Expr, MethodId, Opts, Solution, SymbolId, VerifyFailure,
};
use math_core::{parse_protocol, solve, to_expr, verify};

fn expression(input: &str) -> Expr {
    to_expr(&parse_protocol(input).unwrap()).unwrap()
}

fn solve_ok(input: &str) -> Solution {
    let solution = solve(&expression(input), &Opts::default()).unwrap();
    let report = verify(&solution);
    assert!(report.passed(), "{input}: {report:?}");
    assert_eq!(solution.confidence, Confidence::Proved, "{input}");
    assert_eq!(solution.method, MethodId::SystemNonlinear, "{input}");
    solution
}

fn tuples(solution: &Solution) -> &[BTreeMap<SymbolId, Expr>] {
    match &solution.answer {
        Answer::SolutionTuples { tuples, .. } => tuples,
        other => panic!("expected solution tuples, got {other:?}"),
    }
}

fn pair(tuple: &BTreeMap<SymbolId, Expr>, first: &str, second: &str) -> (Expr, Expr) {
    let read = |name: &str| {
        tuple
            .get(&SymbolId::new(name))
            .cloned()
            .unwrap_or_else(|| panic!("missing {name}"))
    };
    (read(first), read(second))
}

fn assert_pairs(solution: &Solution, expected: &[(i64, i64)]) {
    let actual = tuples(solution)
        .iter()
        .map(|tuple| {
            let (x, y) = pair(tuple, "x", "y");
            (x.to_string(), y.to_string())
        })
        .collect::<Vec<_>>();
    let expected = expected
        .iter()
        .map(|(x, y)| (x.to_string(), y.to_string()))
        .collect::<Vec<_>>();
    assert_eq!(actual, expected);
}

#[test]
fn circle_and_line_has_two_ordered_tuples() {
    let solution = solve_ok("{system({=({x^2+y^2},{25})},{=({x+y},{7})})}");
    assert_pairs(&solution, &[(3, 4), (4, 3)]);
}

#[test]
fn parabola_and_line_substitutes_the_linear_member() {
    let solution = solve_ok("{system({=({y},{x^2-1})},{=({y},{2x+2})})}");
    assert_pairs(&solution, &[(-1, 0), (3, 8)]);
}

#[test]
fn symmetric_sum_product_uses_vieta_and_orders_both_pairs() {
    let solution = solve_ok("{system({=({x+y},{5})},{=({x*y},{6})})}");
    assert_pairs(&solution, &[(2, 3), (3, 2)]);
}

#[test]
fn symmetric_circle_product_yields_four_sign_pairs() {
    let solution = solve_ok("{system({=({x^2+y^2},{25})},{=({x*y},{12})})}");
    assert_pairs(&solution, &[(-4, -3), (-3, -4), (3, 4), (4, 3)]);
}

#[test]
fn fractional_system_clears_denominators_with_guards() {
    let solution =
        solve_ok("{system({=({frac({1},{x})+frac({1},{y})},{frac({5},{6})})},{=({x+y},{5})})}");
    assert_pairs(&solution, &[(2, 3), (3, 2)]);
    assert!(solution.domain.constraints.iter().any(
        |guard| matches!(guard, math_core::ast::Constraint::NonZero(expr)
                if expr.free_symbols().contains(&SymbolId::new("y")))
    ));
}

#[test]
fn difference_of_squares_reduces_through_the_linear_member() {
    let solution = solve_ok("{system({=({x^2-y^2},{5})},{=({x-y},{1})})}");
    assert_pairs(&solution, &[(3, 2)]);
}

#[test]
fn identical_quadratic_parts_are_subtracted() {
    let solution = solve_ok("{system({=({x^2+y^2},{25})},{=({x^2+y^2+2x},{24})})}");
    let (x, _) = pair(&tuples(&solution)[0], "x", "y");
    assert_eq!(x.to_string(), "-1/2");
    assert_eq!(tuples(&solution).len(), 2);
}

#[test]
fn irrational_quadratic_surd_tuples_verify() {
    let solution = solve_ok("{system({=({x^2+y^2},{25})},{=({x+y},{3})})}");
    assert_eq!(tuples(&solution).len(), 2);
    assert!(tuples(&solution).iter().any(|tuple| {
        tuple
            .values()
            .any(|value| value.to_string().contains("sqrt"))
    }));
}

#[test]
fn circle_and_line_without_real_tuple_returns_no_solution() {
    let solution = solve_ok("{system({=({x^2+y^2},{4})},{=({x+y},{10})})}");
    assert!(matches!(
        solution.answer,
        Answer::NoSolution {
            base_set: math_core::ast::BaseSet::Real
        }
    ));
}

#[test]
fn three_by_three_linear_plus_quadratic_is_solved() {
    let solution = solve_ok("{system({=({x+y+z},{6})},{=({y-z},{0})},{=({x^2+y^2+z^2},{14})})}");
    assert_eq!(tuples(&solution).len(), 2);
    assert!(tuples(&solution).iter().all(|tuple| tuple.len() == 3));
}

#[test]
fn tuples_are_complete_and_bind_every_unknown() {
    let solution = solve_ok("{system({=({x+y},{5})},{=({x*y},{6})})}");
    let Answer::SolutionTuples { vars, tuples, .. } = &solution.answer else {
        panic!("expected tuples");
    };
    assert_eq!(vars, &vec![SymbolId::new("x"), SymbolId::new("y")]);
    assert!(
        tuples
            .iter()
            .all(|tuple| tuple.len() == vars.len() && vars.iter().all(|v| tuple.contains_key(v)))
    );
}

#[test]
fn verifier_rejects_a_corrupted_tuple() {
    let mut solution = solve_ok("{system({=({x^2+y^2},{25})},{=({x+y},{7})})}");
    let Answer::SolutionTuples {
        tuples,
        completeness,
        ..
    } = &mut solution.answer
    else {
        panic!("expected tuples");
    };
    let first = tuples.first_mut().expect("tuple");
    first.insert(SymbolId::new("y"), Expr::int(5));
    *completeness = Completeness::Complete;
    let report = verify(&solution);
    assert!(!report.passed());
    assert!(
        report
            .step_reports
            .iter()
            .any(|step| step.failure == Some(VerifyFailure::NonlinearTupleMismatch)),
        "{report:?}"
    );
}

#[test]
fn verifier_rejects_a_duplicate_tuple() {
    let mut solution = solve_ok("{system({=({x+y},{5})},{=({x*y},{6})})}");
    let Answer::SolutionTuples { tuples, .. } = &mut solution.answer else {
        panic!("expected tuples");
    };
    let duplicate = tuples[0].clone();
    tuples.push(duplicate);
    assert!(!verify(&solution).passed());
}

#[test]
fn verifier_rejects_forged_no_solution_on_solvable_quadratic_system() {
    let mut solution = solve_ok("{system({=({x^2+y^2},{25})},{=({x*y},{12})})}");
    solution.answer = Answer::NoSolution {
        base_set: math_core::ast::BaseSet::Real,
    };
    assert!(!verify(&solution).passed());
}

#[test]
fn disjoint_parabolas_prove_no_real_solution() {
    let solution = solve_ok("{system({=({y},{x^2+2*x+4})},{=({y},{-x^2-3*x})})}");
    assert_eq!(
        solution.answer,
        Answer::NoSolution {
            base_set: math_core::ast::BaseSet::Real,
        }
    );
    assert!(verify(&solution).passed());
}
