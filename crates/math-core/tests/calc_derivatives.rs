//! M3-06 end-to-end coverage for trig evaluation and symbolic differentiation.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::ast::{
    Answer, Confidence, Constraint, Expr, MathConst, MethodId, Opts, Unsupported,
};
use math_core::verify::fixtures::verify_trig_equiv;
use math_core::{canon, parse_protocol, solve, to_expr, verify};

fn expr(input: &str) -> Expr {
    to_expr(&parse_protocol(input).unwrap()).unwrap()
}

fn equivalent(actual: &Expr, expected: &Expr) -> bool {
    if verify_trig_equiv(actual, expected) {
        return true;
    }
    match (canon(actual), canon(expected)) {
        (Ok(left), Ok(right)) => left == right || verify_trig_equiv(&left, &right),
        _ => false,
    }
}

fn assert_answer(input: &str, expected: Expr) {
    let solution = solve(&expr(input), &Opts::new()).unwrap();
    assert!(
        verify(&solution).passed(),
        "verification failed for {input}"
    );
    assert_eq!(solution.confidence, Confidence::Proved, "{input}");
    match &solution.answer {
        Answer::Expr(actual) => assert!(
            equivalent(actual, &expected),
            "{input}: expected {expected}, got {actual}"
        ),
        other => panic!("{input}: unexpected answer {other:?}"),
    }
}

fn case(input: &str, expected: &str) {
    assert_answer(input, expr(expected));
}

fn assert_order(input: &str, order: u8, expected: &str) {
    let solution = solve(&expr(input), &Opts::new().with_deriv_order(order)).unwrap();
    assert!(
        verify(&solution).passed(),
        "verification failed for {input}"
    );
    assert_eq!(solution.confidence, Confidence::Proved, "{input}");
    match &solution.answer {
        Answer::Expr(actual) => assert!(
            equivalent(actual, &expr(expected)),
            "{input}: expected {expected}, got {actual}"
        ),
        other => panic!("{input}: unexpected answer {other:?}"),
    }
}

macro_rules! deriv_cases {
    ($(($name:ident, $input:literal, $expected:literal)),* $(,)?) => {
        $(#[test] fn $name() { case($input, $expected); })*
    };
}

deriv_cases! {
    (d_x2, "{derivation_diff({x},{x^2})}", "{2x}"),
    (d_linear_combination, "{derivation_diff({x},{3x^2+2x})}", "{6x+2}"),
    (d_sin, "{derivation_diff({x},{sin({x})})}", "{cos({x})}"),
    (d_sin_two_x, "{derivation_diff({x},{sin({2x})})}", "{2*cos({2x})}"),
    (d_reciprocal, "{derivation_diff({x},{frac({1},{x})})}", "{frac({-1},{x^2})}"),
    (d_sqrt, "{derivation_diff({x},{root2({x})})}", "{frac({1},{2*root2({x})})}"),
    (d_x3, "{derivation_diff({x},{x^3})}", "{3x^2}"),
    (d_product, "{derivation_diff({x},{x*sin({x})})}", "{sin({x})+x*cos({x})}"),
    (d_ln, "{derivation_diff({x},{ln({x})})}", "{frac({1},{x})}"),
    (d_cos, "{derivation_diff({x},{cos({x})})}", "{-sin({x})}"),
    (d_prime, "{prime({x^2})}", "{2x}"),
    (d_second_prime, "{derivation2_prime({x^3})}", "{6x}"),
    (d_derivation_diff, "{derivation_diff({x},{x^2})}", "{2x}"),
    (d_abs, "{derivation_diff({x},{abs({x})})}", "{sign({x})}"),
    (d_tan, "{derivation_diff({x},{tan({x})})}", "{frac({1},{cos({x})^2})}"),
    (d_atan, "{derivation_diff({x},{atan({x})})}", "{frac({1},{1+x^2})}"),
    (d_asin, "{derivation_diff({x},{asin({x})})}", "{frac({1},{root2({1-x^2})})}"),
    (d_power_power, "{derivation_diff({x},{x^x})}", "{x^x*(ln({x})+1)}"),
    (d_quotient, "{derivation_diff({x},{frac({x},{x+1})})}", "{frac({1},{(x+1)^2})}"),
    (d_ln_chain, "{derivation_diff({x},{ln({x^2+1})})}", "{frac({2x},{x^2+1})}"),
    (d_sinh_chain, "{derivation_diff({x},{sinh({3x})})}", "{3*cosh({3x})}"),
    (d_cosh_square, "{derivation_diff({x},{cosh({x})^2})}", "{2*cosh({x})*sinh({x})}"),
    (d_cos_chain, "{derivation_diff({x},{cos({x^2})})}", "{-2x*sin({x^2})}"),
    (d_sec, "{derivation_diff({x},{sec({x})})}", "{sec({x})*tan({x})}"),
    (d_csc, "{derivation_diff({x},{csc({x})})}", "{-csc({x})*cot({x})}"),
    (d_cot, "{derivation_diff({x},{cot({x})})}", "{frac({-1},{sin({x})^2})}"),
    (d_acos, "{derivation_diff({x},{acos({x})})}", "{frac({-1},{root2({1-x^2})})}"),
    (d_acot, "{derivation_diff({x},{acot({x})})}", "{frac({-1},{1+x^2})}"),
    (d_asec, "{derivation_diff({x},{asec({x})})}", "{frac({1},{abs({x})*root2({x^2-1})})}"),
    (d_acsc, "{derivation_diff({x},{acsc({x})})}", "{frac({-1},{abs({x})*root2({x^2-1})})}"),
    (d_sinh, "{derivation_diff({x},{sinh({x})})}", "{cosh({x})}"),
    (d_cosh, "{derivation_diff({x},{cosh({x})})}", "{sinh({x})}"),
    (d_tanh, "{derivation_diff({x},{tanh({x})})}", "{frac({1},{cosh({x})^2})}"),
    (d_coth, "{derivation_diff({x},{coth({x})})}", "{frac({-1},{sinh({x})^2})}"),
    (d_sech, "{derivation_diff({x},{sech({x})})}", "{-sech({x})*tanh({x})}"),
    (d_csch, "{derivation_diff({x},{csch({x})})}", "{-csch({x})*coth({x})}"),
    (d_asinh, "{derivation_diff({x},{asinh({x})})}", "{frac({1},{root2({x^2+1})})}"),
    (d_acosh, "{derivation_diff({x},{acosh({x})})}", "{frac({1},{root2({x^2-1})})}"),
    (d_atanh, "{derivation_diff({x},{atanh({x})})}", "{frac({1},{1-x^2})}"),
    (d_acoth, "{derivation_diff({x},{acoth({x})})}", "{frac({1},{1-x^2})}"),
    (d_asech, "{derivation_diff({x},{asech({x})})}", "{frac({-1},{x*root2({1-x^2})})}"),
    (d_acsch, "{derivation_diff({x},{acsch({x})})}", "{frac({-1},{abs({x})*root2({x^2+1})})}"),
    (d_sign, "{derivation_diff({x},{sign({x})})}", "{0}"),
    (d_triple_product, "{derivation_diff({x},{x^2*sin({x})})}", "{2x*sin({x})+x^2*cos({x})}"),
    (d_quotient_chain, "{derivation_diff({x},{frac({x^2+1},{x-1})})}", "{frac({x^2-2x-1},{(x-1)^2})}"),
    (d_constant, "{derivation_diff({x},{5})}", "{0}"),
    (d_pi, "{derivation_diff({x},{pi})}", "{0}"),
    (d_foreign_variable, "{derivation_diff({y},{x})}", "{0}"),
    (d_log10, "{derivation_diff({x},{log10({x})})}", "{frac({1},{x*ln({10})})}"),
    (d_log_base, "{derivation_diff({x},{log({x},{b})})}", "{frac({1},{x*ln({b})})}"),
    (d_exp_base, "{derivation_diff({x},{a^x})}", "{a^x*ln({a})}"),
    (d_e_power, "{derivation_diff({x},{\\e^x})}", "{\\e^x}"),
}

macro_rules! order_cases {
    ($(($name:ident, $input:literal, $order:literal, $expected:literal)),* $(,)?) => {
        $(#[test] fn $name() { assert_order($input, $order, $expected); })*
    };
}

order_cases! {
    (order_zero, "{x^2}", 0, "{x^2}"),
    (order_two_cubic, "{x^3}", 2, "{6x}"),
    (order_three_quartic, "{x^4}", 3, "{24x}"),
    (order_four_quintic, "{x^5}", 4, "{120x}"),
    (order_six_sextic, "{x^6}", 6, "{720}"),
    (order_two_sine, "{sin({x})}", 2, "{-sin({x})}"),
    (order_three_sine, "{sin({x})}", 3, "{-cos({x})}"),
}

macro_rules! trig_cases {
    ($(($name:ident, $input:literal, $expected:literal)),* $(,)?) => {
        $(#[test] fn $name() { case($input, $expected); })*
    };
}

trig_cases! {
    (trig_sin_30, "{sin({deg({30})})}", "{frac({1},{2})}"),
    (trig_cos_60, "{cos({deg({60})})}", "{frac({1},{2})}"),
    (trig_tan_45, "{tan({deg({45})})}", "{1}"),
    (trig_cos_45, "{cos({deg({45})})}", "{frac({root2({2})},{2})}"),
    (trig_tan_60, "{tan({deg({60})})}", "{root2({3})}"),
    (trig_sum, "{sin({frac({pi},{6})})+cos({frac({pi},{3})})}", "{1}"),
    (trig_pi, "{sin({pi})+cos({0})}", "{1}"),
    (trig_hyperbolic, "{sinh({0})+cosh({0})}", "{1}"),
}

#[test]
fn derivative_exp_chain() {
    let expected = Expr::mul(vec![
        Expr::int(2),
        Expr::sym("x"),
        Expr::pow(
            Expr::constant(MathConst::E),
            Expr::pow(Expr::sym("x"), Expr::int(2)),
        ),
    ]);
    assert_answer("{derivation_diff({x},{\\e^(x^2)})}", expected);
}

#[test]
fn explicit_higher_order_protocol() {
    case("{nderivation_diff({x},{3},{x^4})}", "{24x}");
}

#[test]
fn explicit_higher_order_budget_is_rejected() {
    assert_eq!(
        solve(&expr("{nderivation_diff({x},{7},{x^2})}"), &Opts::new()).unwrap_err(),
        Unsupported::OutOfScope("deriv_order_budget")
    );
}

#[test]
fn absolute_value_adds_nonzero_guard() {
    let solution = solve(&expr("{derivation_diff({x},{abs({x})})}"), &Opts::new()).unwrap();
    assert!(solution.domain.constraints.iter().any(|constraint| {
        matches!(constraint, Constraint::NonZero(value) if *value == Expr::sym("x"))
    }));
}

#[test]
fn derivative_nth_root() {
    let expected = Expr::mul(vec![
        Expr::rat(1, 3),
        Expr::pow(Expr::sym("x"), Expr::rat(-2, 3)),
    ]);
    let solution = solve(
        &expr("{derivation_diff({x},{root({3},{x})})}"),
        &Opts::new(),
    )
    .unwrap();
    assert!(verify(&solution).passed());
    match &solution.answer {
        Answer::Expr(actual) => assert_eq!(
            canon(actual).unwrap(),
            canon(&expected).unwrap(),
            "{actual}"
        ),
        other => panic!("unexpected answer {other:?}"),
    }
}

#[test]
fn trig_solution_uses_trig_standard() {
    let solution = solve(&expr("{sin({deg({30})})}"), &Opts::new()).unwrap();
    assert_eq!(solution.method, MethodId::TrigStandard);
    assert!(verify(&solution).passed());
}

#[test]
fn derivative_solution_uses_deriv_standard() {
    let solution = solve(&expr("{derivation_diff({x},{x^2})}"), &Opts::new()).unwrap();
    assert_eq!(solution.method, MethodId::DerivStandard);
    assert!(verify(&solution).passed());
}

#[test]
fn higher_derivative_solution_uses_higher_order() {
    let solution = solve(&expr("{derivation2_prime({x^3})}"), &Opts::new()).unwrap();
    assert_eq!(solution.method, MethodId::DerivHigherOrder);
    assert!(verify(&solution).passed());
}

#[test]
fn derivative_order_seven_is_rejected() {
    assert_eq!(
        solve(&expr("{x^2}"), &Opts::new().with_deriv_order(7)).unwrap_err(),
        Unsupported::OutOfScope("deriv_order_budget")
    );
}

#[test]
fn multiple_variables_need_an_assumption() {
    match solve(&expr("{prime({x+y})}"), &Opts::new()).unwrap_err() {
        Unsupported::NeedsAssumption { reason, symbols } => {
            assert_eq!(reason, "multiple_variables_specify_target");
            assert_eq!(symbols.len(), 2);
        }
        other => panic!("unexpected error: {other:?}"),
    }
}

macro_rules! singular_cases {
    ($(($name:ident, $input:literal)),* $(,)?) => {
        $(
            #[test]
            fn $name() {
                assert_eq!(
                    solve(&expr($input), &Opts::new()).unwrap_err(),
                    Unsupported::OutOfScope("trig_singular_point")
                );
            }
        )*
    };
}

singular_cases! {
    (trig_tan_pole, "{tan({frac({pi},{2})})}"),
    (trig_cot_pole, "{cot({0})}"),
    (trig_sec_pole, "{sec({frac({pi},{2})})}"),
    (trig_csc_pole, "{csc({0})}"),
    (trig_coth_pole, "{coth({0})}"),
    (trig_csch_pole, "{csch({0})}"),
}

#[test]
fn c1_symbolic_and_off_grid_trig_do_not_emit_noop_proved() {
    for input in ["{sin({x})}", "{sin({1})}", "{sinh({x})}"] {
        assert_eq!(
            solve(&expr(input), &Opts::new()).unwrap_err(),
            Unsupported::OutOfScope("trig_not_exact"),
            "{input}"
        );
    }
}

#[test]
fn c2_polynomial_derivatives_are_directly_canonical_without_post_canon() {
    let sol = solve(&expr("{prime({x^3})}"), &Opts::new()).unwrap();
    assert_eq!(sol.answer, Answer::Expr(canon(&expr("{3x^2}")).unwrap()));
    let sol2 = solve(&expr("{derivation2_prime({x^3})}"), &Opts::new()).unwrap();
    assert_eq!(sol2.answer, Answer::Expr(canon(&expr("{6x}")).unwrap()));
}

#[test]
fn m1_composite_derivative_fires_product_quotient_chain_rule() {
    let sol = solve(&expr("{derivation_diff({x},{x*sin({x})})}"), &Opts::new()).unwrap();
    assert_eq!(sol.steps[0].rule.as_str(), "deriv_product_quotient_chain");
    let basic = solve(&expr("{derivation_diff({x},{x^2})}"), &Opts::new()).unwrap();
    assert_eq!(basic.steps[0].rule.as_str(), "deriv_basic");
}

#[test]
fn m4_conflicting_deriv_order_is_rejected() {
    assert_eq!(
        solve(&expr("{prime({x^2})}"), &Opts::new().with_deriv_order(3)).unwrap_err(),
        Unsupported::OutOfScope("conflicting_deriv_order")
    );
}
