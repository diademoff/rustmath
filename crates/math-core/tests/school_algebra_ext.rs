//! School algebra extensions: inequality systems, literal formulas, long division.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::ast::{Answer, Expr, Interval, Opts, SymbolId};
use math_core::{parse_protocol, solve, to_expr_for_solve, verify};

fn expr(input: &str) -> Expr {
    to_expr_for_solve(&parse_protocol(input).unwrap()).unwrap()
}

fn solve_for(input: &str, var: &str) -> math_core::Solution {
    let solution = solve(
        &expr(input),
        &Opts::new().with_target_var(SymbolId::new(var)),
    )
    .unwrap_or_else(|error| panic!("{input}: {error:?}"));
    assert!(verify(&solution).passed(), "{input}");
    solution
}

fn solve_input(input: &str) -> math_core::Solution {
    let solution =
        solve(&expr(input), &Opts::new()).unwrap_or_else(|error| panic!("{input}: {error:?}"));
    assert!(verify(&solution).passed(), "{input}");
    solution
}

fn intervals(solution: &math_core::Solution) -> Vec<Interval> {
    match &solution.answer {
        Answer::IntervalSet { intervals, .. } => intervals.clone(),
        other => panic!("expected an interval set, got {other:?}"),
    }
}

#[test]
fn system_bounded_interval() {
    let solution = solve_input("{system({x<5},{x>1})}");
    let intervals = intervals(&solution);
    assert_eq!(intervals.len(), 1);
    assert_eq!(intervals[0].to_string(), "(1, 5)");
}

#[test]
fn system_half_line() {
    let solution = solve_input("{system({x>1},{x>2})}");
    assert_eq!(intervals(&solution)[0].to_string(), "(2, +inf)");
}

#[test]
fn system_single_point() {
    let solution = solve_input("{system({x>=3},{x<=3})}");
    assert_eq!(intervals(&solution)[0].to_string(), "[3, 3]");
}

#[test]
fn system_empty_intersection() {
    let solution = solve_input("{system({x<1},{x>2})}");
    assert!(matches!(solution.answer, Answer::NoSolution { .. }));
}

#[test]
fn system_quadratic_and_linear() {
    let solution = solve_input("{system({x^2<4},{x>0})}");
    assert_eq!(intervals(&solution)[0].to_string(), "(0, 2)");
}

#[test]
fn literal_circle_area_for_radius() {
    solve_for("{A=pi*r^2}", "r");
}

#[test]
fn literal_circumference_for_radius() {
    solve_for("{C=2*pi*r}", "r");
}

#[test]
fn literal_parallel_resistors_for_voltage() {
    solve_for("{1/f=1/u+1/v}", "v");
}

#[test]
fn literal_velocity_for_time() {
    solve_for("{v=u+a*t}", "t");
}

#[test]
fn literal_newton_for_acceleration() {
    solve_for("{F=m*a}", "a");
}

#[test]
fn literal_distance_for_acceleration() {
    solve_for("{s=u*t+1/2*a*t^2}", "a");
}

#[test]
fn literal_kinetic_energy_for_velocity() {
    solve_for("{E=1/2*m*v^2}", "v");
}

#[test]
fn literal_ideal_gas_for_temperature() {
    solve_for("{P*V=n*R*T}", "T");
}

#[test]
fn literal_line_for_x() {
    solve_for("{y=m*x+b}", "x");
}

#[test]
fn literal_trapezoid_for_base() {
    solve_for("{A=1/2*(a+b)*h}", "b");
}

#[test]
fn literal_falling_body_for_height() {
    solve_for("{v=root2({2*g*h})}", "h");
}

#[test]
fn polynomial_long_division_with_remainder() {
    let solution = solve_input("{frac({x^3+2*x^2+3*x+1},{x+1})}");
    assert!(matches!(solution.answer, Answer::Expr(_)));
}

#[test]
fn polynomial_long_division_exact() {
    let solution = solve_input("{polydiv({x^3-1},{x-1})}");
    match solution.answer {
        Answer::Expr(value) => {
            assert_eq!(value.to_string(), "x^2 + x + 1");
        }
        other => panic!("expected an expression, got {other:?}"),
    }
}
