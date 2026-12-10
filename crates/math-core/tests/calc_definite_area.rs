//! End-to-end coverage for definite, improper, iterated and area integrals.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::ast::{Answer, DivergenceKind, Expr, Opts, Unsupported};
use math_core::{parse_protocol, solve, to_expr, verify};

fn expr(input: &str) -> Expr {
    to_expr(&parse_protocol(input).unwrap()).unwrap()
}

fn canonical(input: &str) -> Expr {
    math_core::canon(&expr(input)).unwrap()
}

fn solution(input: &str) -> math_core::Solution {
    verified(solve(&expr(input), &Opts::new()))
}

fn area(input: &str) -> math_core::Solution {
    verified(solve(&expr(input), &Opts::new().with_area_mode(true)))
}

fn verified(result: Result<math_core::Solution, Unsupported>) -> math_core::Solution {
    let solution = result.unwrap();
    let report = verify(&solution);
    assert!(report.passed(), "{report:?}");
    solution
}

fn value(solution: math_core::Solution) -> Expr {
    match solution.answer {
        Answer::Expr(value) => value,
        other => panic!("expected an expression, got {other:?}"),
    }
}

fn assert_answer(input: &str, expected: &str) {
    assert_eq!(value(solution(input)), canonical(expected), "{input}");
}

fn assert_area(input: &str, expected: &str) {
    assert_eq!(value(area(input)), canonical(expected), "{input}");
}

fn assert_diverges(input: &str, expected: DivergenceKind) {
    match solution(input).answer {
        Answer::Diverges { kind } => assert_eq!(kind, expected, "{input}"),
        other => panic!("{input}: expected divergence, got {other:?}"),
    }
}

fn assert_rejected(input: &str, expected: &str) {
    match solve(&expr(input), &Opts::new()) {
        Err(Unsupported::OutOfScope(reason)) => assert_eq!(reason, expected, "{input}"),
        other => panic!("{input}: expected a rejection, got {other:?}"),
    }
}

macro_rules! solves {
    ($(($name:ident, $input:literal)),* $(,)?) => {
        $(#[test] fn $name() { let _ = solution($input); })*
    };
}

macro_rules! areas {
    ($(($name:ident, $input:literal)),* $(,)?) => {
        $(#[test] fn $name() { let _ = area($input); })*
    };
}

solves! {
    (definite_linear, "{integral_def({0},{1},{x})}"),
    (definite_square, "{integral_def({0},{2},{x^2})}"),
    (definite_sine, "{integral_def({0},{pi},{sin({x})})}"),
    (definite_reciprocal, "{integral_def({1},{2},{frac({1},{x})})}"),
    (definite_exponential, r"{integral_def({0},{1},{\e^x})}"),
    (definite_arctangent, "{integral_def({0},{1},{frac({1},{1+x^2})})}"),
    (definite_odd_cube, "{integral_def({-1},{1},{x^3})}"),
    (definite_reversed, "{integral_def({2},{0},{x^2})}"),
    (definite_constant, "{integral_def({0},{1},{5})}"),
    (definite_linear_combination, "{integral_def({0},{1},{2x+1})}"),
    (definite_cosine_period, "{integral_def({0},{pi},{cos({x})})}"),
    (definite_inverse_square, "{integral_def({1},{2},{frac({1},{x^2})})}"),
    (definite_cube, "{integral_def({0},{2},{x^3})}"),
    (definite_half_sine, "{integral_def({0},{frac({pi},{2})},{sin({x})})}"),
    (eval_bar_square, "{integralrightdash({x^2},{0},{1})}"),
    (eval_bar_linear, "{integralrightdash({x},{0},{2})}"),
    (eval_bar_symmetric, "{integralrightdash({x^2},{-1},{1})}"),
    (eval_bar_sine, "{integralrightdash({sin({x})},{0},{pi})}"),
    (eval_bar_reciprocal, "{integralrightdash({frac({1},{x})},{1},{2})}"),
    (eval_bar_constant, "{integralrightdash({5},{0},{1})}"),
    (proper_inverse_square_infinite, "{integral_def({1},{inf},{frac({1},{x^2})})}"),
    (proper_exponential_decay, r"{integral_def({0},{inf},{\e^(-x)})}"),
    (proper_root_endpoint, "{integral_def({0},{1},{frac({1},{root2({x})})})}"),
    (proper_symmetric_bell, "{integral_def({-inf},{inf},{frac({1},{1+x^2})})}"),
    (proper_logarithm_endpoint, "{integral_def({0},{1},{ln({x})})}"),
    (proper_bell_half, "{integral_def({0},{inf},{frac({1},{1+x^2})})}"),
    (proper_exponential_fast, r"{integral_def({0},{inf},{\e^(-2x)})}"),
    (improper_root_power, "{integral_def({1},{inf},{frac({1},{1+x^2})})}"),
    (iterated_rectangular, "{integral_def({0},{1},{integral_def({0},{2},{x*y^2})})}"),
    (iterated_muli, "{integral_def({0},{1},{integral_def({0},{2},{muli({x},{y^2})})})}"),
    (iterated_sum, "{integral_def({0},{1},{integral_def({0},{2},{x+y})})}"),
    (iterated_product, "{integral_def({0},{2},{integral_def({0},{1},{x*y})})}"),
}

areas! {
    (area_cube_odd, "{integral_def({-1},{1},{x^3})}"),
    (area_sine_period, "{integral_def({0},{2*pi},{sin({x})})}"),
    (area_square, "{integral_def({0},{2},{x^2})}"),
    (area_parabola, "{integral_def({-2},{2},{x^2-1})}"),
    (area_cosine_half, "{integral_def({0},{pi},{cos({x})})}"),
    (area_linear, "{integral_def({0},{1},{x})}"),
    (area_sine_half, "{integral_def({0},{pi},{sin({x})})}"),
    (area_shifted_parabola, "{integral_def({0},{2},{x^2-1})}"),
    (area_double_sine, "{integral_def({0},{pi},{sin({2x})})}"),
    (area_double_cosine, "{integral_def({0},{pi},{cos({2x})})}"),
    (area_half_sine, "{integral_def({0},{frac({pi},{2})},{sin({x})})}"),
}

#[test]
fn definite_values_are_exact() {
    assert_answer("{integral_def({0},{1},{x})}", "{frac({1},{2})}");
    assert_answer("{integral_def({0},{2},{x^2})}", "{frac({8},{3})}");
    assert_answer("{integral_def({0},{pi},{sin({x})})}", "{2}");
    assert_answer("{integral_def({1},{2},{frac({1},{x})})}", "{ln({2})}");
    assert_answer(r"{integral_def({0},{1},{\e^x})}", r"{\e-1}");
    assert_answer(
        "{integral_def({0},{1},{frac({1},{1+x^2})})}",
        "{frac({pi},{4})}",
    );
}

#[test]
fn definite_symmetry_and_reversal() {
    assert_answer("{integral_def({-1},{1},{x^3})}", "{0}");
    assert_answer("{integral_def({2},{0},{x^2})}", "{frac({-8},{3})}");
}

#[test]
fn eval_bar_values_are_exact() {
    assert_answer("{integralrightdash({x^2},{0},{1})}", "{1}");
    assert_answer("{integralrightdash({x},{0},{2})}", "{2}");
    assert_answer(
        "{integralrightdash({frac({1},{x})},{1},{2})}",
        "{frac({-1},{2})}",
    );
}

#[test]
fn improper_values_are_exact() {
    assert_answer("{integral_def({1},{inf},{frac({1},{x^2})})}", "{1}");
    assert_answer(r"{integral_def({0},{inf},{\e^(-x)})}", "{1}");
    assert_answer("{integral_def({0},{1},{frac({1},{root2({x})})})}", "{2}");
    assert_answer("{integral_def({-inf},{inf},{frac({1},{1+x^2})})}", "{pi}");
    assert_answer("{integral_def({0},{1},{ln({x})})}", "{-1}");
    assert_answer(r"{integral_def({0},{inf},{\e^(-2x)})}", "{frac({1},{2})}");
}

#[test]
fn divergent_integrals_are_classified() {
    assert_diverges(
        "{integral_def({1},{inf},{frac({1},{x})})}",
        DivergenceKind::PosInfinity,
    );
    assert_diverges(
        "{integral_def({0},{1},{frac({1},{x})})}",
        DivergenceKind::PosInfinity,
    );
    assert_diverges(
        "{integral_def({1},{inf},{frac({1},{root2({x})})})}",
        DivergenceKind::PosInfinity,
    );
    assert_diverges(
        "{integral_def({0},{1},{frac({1},{x^2})})}",
        DivergenceKind::PosInfinity,
    );
    assert_diverges("{integral_def({0},{inf},{1})}", DivergenceKind::PosInfinity);
}

#[test]
fn interior_poles_are_rejected() {
    assert_rejected(
        "{integral_def({-1},{1},{frac({1},{x^2})})}",
        "interior_singularity",
    );
    assert_rejected(
        "{integral_def({-1},{1},{frac({1},{x})})}",
        "interior_singularity",
    );
    assert_rejected(
        "{integral_def({0},{2},{frac({1},{x-1})})}",
        "interior_singularity",
    );
    assert_rejected(
        "{integral_def({-2},{2},{frac({1},{x^2-1})})}",
        "interior_singularity",
    );
}

#[test]
fn iterated_values_are_exact() {
    assert_answer(
        "{integral_def({0},{1},{integral_def({0},{2},{x*y^2})})}",
        "{frac({4},{3})}",
    );
    assert_answer(
        "{integral_def({0},{1},{integral_def({0},{2},{x+y})})}",
        "{3}",
    );
    assert_answer(
        "{integral_def({0},{2},{integral_def({0},{1},{x*y})})}",
        "{1}",
    );
}

#[test]
fn iterated_variable_bounds_are_out_of_scope() {
    assert_rejected(
        "{integral_def({0},{1},{integral_def({0},{x},{x*y})})}",
        "iterated_variable_bounds: M4",
    );
}

#[test]
fn area_values_are_exact() {
    assert_area("{integral_def({-1},{1},{x^3})}", "{frac({1},{2})}");
    assert_area("{integral_def({0},{2*pi},{sin({x})})}", "{4}");
    assert_area("{integral_def({0},{2},{x^2})}", "{frac({8},{3})}");
    assert_area("{integral_def({-2},{2},{x^2-1})}", "{4}");
    assert_area("{integral_def({0},{pi},{cos({x})})}", "{2}");
    assert_area("{integral_def({0},{pi},{sin({x})})}", "{2}");
    assert_area("{integral_def({0},{2},{x^2-1})}", "{2}");
}

#[test]
fn area_non_integral_is_rejected() {
    match solve(&expr("{x^2}"), &Opts::new().with_area_mode(true)) {
        Err(Unsupported::OutOfScope(reason)) => {
            assert_eq!(reason, "area_requires_definite_integral");
        }
        other => panic!("expected area rejection, got {other:?}"),
    }
}

#[test]
fn area_transcendental_zeros_are_out_of_scope() {
    match solve(
        &expr(r"{integral_def({0},{1},{\e^x})}"),
        &Opts::new().with_area_mode(true),
    ) {
        Err(Unsupported::OutOfScope(reason)) => assert_eq!(reason, "area_zeros_not_isolated"),
        other => panic!("expected zero-isolation rejection, got {other:?}"),
    }
}

#[test]
fn c1_iterated_explicit_and_ambiguous_single_variable() {
    let x2_inner = Expr::integral(
        Expr::pow(Expr::sym("x"), Expr::int(2)),
        Some(math_core::ast::SymbolId::new("y")),
        Some((Expr::int(0), Expr::int(2))),
    );
    let x2_outer = Expr::integral(
        x2_inner,
        Some(math_core::ast::SymbolId::new("x")),
        Some((Expr::int(0), Expr::int(1))),
    );
    assert_eq!(
        value(verified(solve(&x2_outer, &Opts::new()))),
        canonical("{frac({2},{3})}")
    );
    assert!(matches!(
        solve(
            &expr("{integral_def({0},{1},{integral_def({0},{2},{x^2})})}"),
            &Opts::new()
        ),
        Err(Unsupported::NeedsAssumption { .. })
    ));
}

#[test]
fn c3_eval_bar_is_direct_without_integration_roundtrip() {
    let sol = solution("{integralrightdash({frac({1},{x})},{-1},{1})}");
    assert_eq!(sol.answer, Answer::Expr(Expr::int(2)));
    assert_eq!(sol.steps[0].rule.as_str(), "eval_bar_solve");
    assert_answer(r"{integralrightdash({\e^(x^2)},{0},{1})}", r"{\e-1}");
}

#[test]
fn m1_m3_tan_pole_and_symbolic_parameter_are_rejected() {
    assert_rejected(
        "{integral_def({0},{pi},{tan({x})})}",
        "interior_singularity",
    );
    let param_int = Expr::integral(
        Expr::pow(
            Expr::add(vec![
                Expr::sym("x"),
                Expr::mul(vec![Expr::int(-1), Expr::sym("a")]),
            ]),
            Expr::int(-1),
        ),
        Some(math_core::ast::SymbolId::new("x")),
        Some((Expr::int(0), Expr::int(1))),
    );
    assert!(matches!(
        solve(&param_int, &Opts::new()),
        Err(Unsupported::OutOfScope(
            "parameterized_integrand_pole_undecidable"
        ))
    ));
}

#[test]
fn m5_neg_infinity_and_dne_divergence_are_honest() {
    assert_diverges(
        "{integral_def({0},{1},{frac({-1},{x})})}",
        DivergenceKind::NegInfinity,
    );
    let sol = solution("{integral_def({-inf},{inf},{x})}");
    assert_eq!(
        sol.answer,
        Answer::Diverges {
            kind: DivergenceKind::DoesNotExist
        }
    );
    assert!(sol.steps.iter().all(|step| step.after != Expr::int(0)));
}

#[test]
fn m6_m7_non_monic_repeated_irrational_and_neg_slope_area() {
    assert_area("{integral_def({-2},{2},{2x^2-2})}", "{8}");
    assert_area("{integral_def({0},{2},{(x-1)^2})}", "{frac({2},{3})}");
    let _ = area("{integral_def({-2},{2},{x^2-2})}");
    assert_area("{integral_def({0},{2*pi},{sin({-x})})}", "{4}");
    assert_area("{integral_def({0},{2*pi},{2*sin({x})})}", "{8}");
}

#[test]
fn improper_trig_definite_integral_does_not_overflow() {
    // Must cleanly return OutOfScope rather than overflowing i64 on infinite bounds.
    let res = solve(
        &expr("{integral_def({-\\infty},{\\infty},{frac({1},{sin({x})})},{x})}"),
        &Opts::new(),
    );
    assert!(res.is_err());
}

#[test]
fn endpoint_radical_weierstrass_and_product_definite_integrals_prove() {
    assert_answer(
        "{integral_def({0},{1},{root2({1-x^2})},{x})}",
        "{frac({\\pi},{4})}",
    );
    assert_answer(
        "{integral_def({0},{1},{x^3*\\e^(x^2)},{x})}",
        "{frac({1},{2})}",
    );
    assert_answer(
        "{integral_def({0},{1},{frac({1},{root2({x*(1-x)})})},{x})}",
        "{\\pi}",
    );
    assert_answer(
        "{integral_def({0},{frac({\\pi},{2})},{frac({1},{sin({x})+1})},{x})}",
        "{1}",
    );
    assert_answer(
        "{integral_def({0},{1},{frac({root2({x})},{(x+1)})},{x})}",
        "{2-frac({\\pi},{2})}",
    );
    assert_answer(
        "{integral_def({-frac({\\pi},{2})},{frac({\\pi},{2})},{cos({20*x})*sin({25*x})},{x})}",
        "{0}",
    );
    assert_answer(
        "{integral_def({-2*\\pi},{2*\\pi},{(-sin({2019*x})+cos({3*x}))*(sin({2*x})+cos({3*x}))},{x})}",
        "{2*\\pi}",
    );
    assert_answer(
        "{integral_def({0},{\\pi},{cos({x})*cos({3*x})*cos({5*x})},{x})}",
        "{0}",
    );
    assert_answer(
        "{integral_def({0},{1},{-frac({x},{2})+frac({root2({-3*x^2+4})},{2})},{x})}",
        "{frac({\\pi*root2({3})},{9})}",
    );
    let sol_358 = solution("{integral_def({0},{2*\\pi},{(sinh({x})+cosh({x}))^11},{x})}");
    assert_eq!(sol_358.confidence, math_core::ast::Confidence::Proved);
    let _sol_536 =
        solution("{integral_def({0},{2},{100*root2({8*x-4*x^2+16})-100*root2({-2*x-x^2+9})},{x})}");
    // Discontinuous Weierstrass primitive across x = pi must not return a false FTC value.
    let res = solve(
        &expr("{integral_def({0},{frac({5*\\pi},{2})},{frac({1},{cos({x})+2})},{x})}"),
        &Opts::new(),
    );
    assert!(matches!(res, Err(Unsupported::OutOfScope(_))));
}

#[test]
fn piecewise_abs_and_shifted_trig_definite_integrals_prove() {
    assert_answer("{integral_def({0},{2},{abs({x-1})},{x})}", "{1}");
    assert_answer("{integral_def({-2},{2},{abs({-2*x+x^2})},{x})}", "{8}");
    assert_answer(
        "{integral_def({-2},{1},{abs({x^2-2})},{x})}",
        "{frac({1},{3})+frac({8*root2({2})},{3})}",
    );
    assert_answer(
        "{integral_def({0},{1},{abs({x-1})},{x})}",
        "{frac({1},{2})}",
    );
    assert_answer("{integral_def({0},{2},{(-abs({-x+1})+2)},{x})}", "{3}");
    assert_answer("{integral_def({0},{4},{abs({x-2})},{x})}", "{4}");
    assert_answer("{integral_def({-1},{2},{abs({x})},{x})}", "{frac({5},{2})}");
    assert_answer("{integral_def({2},{0},{abs({x-1})},{x})}", "{-1}");
    assert_answer(
        "{integral_def({0},{frac({\\pi},{2})},{root2({2})*sin({x+frac({\\pi},{4})})},{x})}",
        "{2}",
    );
    assert_answer(
        "{integral_def({0},{\\pi},{16*(cos({x}))^8},{x})}",
        "{frac({35*\\pi},{8})}",
    );
    let sol = solution("{integral_def({0},{2},{abs({x-1})},{x})}");
    assert_eq!(sol.confidence, math_core::ast::Confidence::Proved);
    let mut forged = sol.clone();
    forged.answer = Answer::Expr(Expr::int(2));
    if let Some(last) = forged.steps.last_mut() {
        last.after = Expr::int(2);
    }
    assert!(!math_core::verify::verify(&forged).passed());
}
