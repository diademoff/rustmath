//! V25-01 implicit differentiation, gradient and standalone Taylor coverage.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::ast::{Answer, Confidence, Expr, FuncKind, MethodId, Opts, Solution};
use math_core::{canon, parse_protocol, solve, to_expr, verify};

fn expr(input: &str) -> Expr {
    to_expr(&parse_protocol(input).unwrap()).unwrap()
}

fn solved(input: &str) -> Solution {
    let solution = solve(&expr(input), &Opts::new()).unwrap();
    assert!(
        verify(&solution).passed(),
        "verification failed for {input}"
    );
    assert_eq!(solution.confidence, Confidence::Proved, "{input}");
    solution
}

fn assert_answer(input: &str, expected: &str) {
    let solution = solved(input);
    let Answer::Expr(actual) = &solution.answer else {
        panic!("{input}: unexpected answer {:?}", solution.answer);
    };
    assert_eq!(
        canon(actual).unwrap(),
        canon(&expr(expected)).unwrap(),
        "{input}: got {actual}"
    );
}

fn last_step_mutated(mut solution: Solution, wrong: Expr) -> Solution {
    let step = solution.steps.last_mut().expect("at least one step");
    step.after = wrong.clone();
    solution.answer = Answer::Expr(wrong);
    solution
}

#[test]
fn implicit_circle_has_negative_ratio_slope() {
    let solution = solved("{derivation_diff({x},{x^2+y^2=25})}");
    assert_eq!(solution.method, MethodId::DerivImplicit);
    assert_answer(
        "{derivation_diff({x},{x^2+y^2=25})}",
        "{frac({-2*x},{2*y})}",
    );
}

#[test]
fn implicit_folium_slope_uses_both_sides() {
    let solution = solved("{derivation_diff({x},{x^3+y^3=6*x*y})}");
    assert_eq!(solution.method, MethodId::DerivImplicit);
    assert_answer(
        "{derivation_diff({x},{x^3+y^3=6*x*y})}",
        "{-(3*x^2-6*y)/(3*y^2-6*x)}",
    );
}

#[test]
fn implicit_quadratic_mixed_term() {
    let solution = solved("{derivation_diff({x},{x*y+y^2=4})}");
    assert_eq!(solution.method, MethodId::DerivImplicit);
    assert_answer("{derivation_diff({x},{x*y+y^2=4})}", "{-y/(x+2*y)}");
}

#[test]
fn implicit_transcendental_relation() {
    let solution = solved("{derivation_diff({x},{sin({x*y})=x+y})}");
    assert!(verify(&solution).passed());
}

#[test]
fn implicit_exponential_relation() {
    let solution = solved("{derivation_diff({x},{\\e^y+x*y=1})}");
    assert!(verify(&solution).passed());
}

#[test]
fn gradient_is_a_column_vector() {
    let solution = solved("{grad({x^2+y^2},{x},{y})}");
    assert_eq!(solution.method, MethodId::DerivStandard);
    let Answer::Expr(Expr::Matrix(rows)) = &solution.answer else {
        panic!("unexpected answer {:?}", solution.answer);
    };
    assert_eq!(rows.len(), 2);
    let expected = [expr("{2x}"), expr("{2y}")];
    for (row, value) in rows.iter().zip(expected) {
        assert_eq!(row.len(), 1);
        assert_eq!(canon(&row[0]).unwrap(), canon(&value).unwrap());
    }
}

#[test]
fn gradient_supports_three_variables() {
    let solution = solved("{grad({x*y*z},{x},{y},{z})}");
    let Answer::Expr(Expr::Matrix(rows)) = &solution.answer else {
        panic!("unexpected answer {:?}", solution.answer);
    };
    assert_eq!(rows.len(), 3);
}

#[test]
fn maclaurin_expansion_uses_zero_center() {
    assert_answer(
        "{maclaurin({sin({x})},{x},{5})}",
        "{x-frac({x^3},{6})+frac({x^5},{120})}",
    );
}

#[test]
fn taylor_exp_centered_at_zero() {
    assert_answer(
        "{taylor({\\e^x},{x},{0},{4})}",
        "{1+x+frac({x^2},{2})+frac({x^3},{6})+frac({x^4},{24})}",
    );
}

#[test]
fn taylor_ln_centered_at_zero() {
    assert_answer(
        "{taylor({ln({1+2*x})},{x},{0},{3})}",
        "{2*x-2*x^2+frac({8*x^3},{3})}",
    );
}

#[test]
fn taylor_cos_centered_at_one() {
    let solution = solved("{taylor({cos({2*x})},{x},{1},{2})}");
    let Answer::Expr(actual) = &solution.answer else {
        panic!("unexpected answer {:?}", solution.answer);
    };
    let shift = expr("{x-1}");
    let expected = Expr::add(vec![
        Expr::func(FuncKind::Cos, vec![Expr::int(2)]),
        Expr::mul(vec![
            Expr::int(-2),
            Expr::func(FuncKind::Sin, vec![Expr::int(2)]),
            shift.clone(),
        ]),
        Expr::mul(vec![
            Expr::int(-2),
            Expr::func(FuncKind::Cos, vec![Expr::int(2)]),
            Expr::pow(shift, Expr::int(2)),
        ]),
    ]);
    assert_eq!(
        canon(actual).unwrap(),
        canon(&expected).unwrap(),
        "got {actual}"
    );
}

#[test]
fn taylor_sin_centered_at_one() {
    let solution = solved("{taylor({sin({2*x})},{x},{1},{3})}");
    assert!(verify(&solution).passed());
}

#[test]
fn taylor_exp_centered_at_one() {
    let solution = solved("{taylor({exp({2*x})},{x},{1},{3})}");
    assert!(verify(&solution).passed());
}

#[test]
fn taylor_ln_centered_at_one() {
    let solution = solved("{taylor({ln({1+x})},{x},{1},{3})}");
    assert!(verify(&solution).passed());
}

#[test]
fn taylor_tan_expands() {
    assert_answer(
        "{taylor({tan({x})},{x},{0},{5})}",
        "{x+frac({x^3},{3})+frac({2*x^5},{15})}",
    );
}

#[test]
fn taylor_rejects_excessive_order() {
    assert!(solve(&expr("{taylor({sin({x})},{x},{0},{9})}"), &Opts::new()).is_err());
}

#[test]
fn implicit_mutation_is_rejected() {
    let solution = solved("{derivation_diff({x},{x^2+y^2=25})}");
    let mutated = last_step_mutated(solution, expr("{x/y}"));
    assert!(!verify(&mutated).passed());
}

#[test]
fn gradient_mutation_is_rejected() {
    let solution = solved("{grad({x^2+y^2},{x},{y})}");
    let mutated = last_step_mutated(solution, expr("{mat({mat_row({2x})},{mat_row({3y})})}"));
    assert!(!verify(&mutated).passed());
}

#[test]
fn taylor_mutation_is_rejected() {
    let solution = solved("{taylor({sin({x})},{x},{0},{5})}");
    let mutated = last_step_mutated(solution, expr("{x+frac({x^3},{6})}"));
    assert!(!verify(&mutated).passed());
}

#[test]
fn taylor_forged_center_is_rejected() {
    let solution = solved("{taylor({sin({x})},{x},{0},{3})}");
    let mut mutated = solution;
    mutated.steps.last_mut().expect("step").before = expr("{taylor({sin({x})},{x},{1},{3})}");
    assert!(!verify(&mutated).passed());
}

#[test]
fn taylor_non_polynomial_forgery_is_rejected() {
    let solution = solved("{taylor({sin({x})},{x},{0},{3})}");
    let mutated = last_step_mutated(solution, expr("{sin({x})}"));
    assert!(!verify(&mutated).passed());
}
