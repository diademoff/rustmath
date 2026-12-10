//! End-to-end coverage for verified indefinite integration.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::ast::{Answer, Confidence, Expr, MethodId, Opts, SymbolId, Unsupported};
use math_core::{parse_protocol, solve, to_expr, verify};

fn expr(input: &str) -> Expr {
    to_expr(&parse_protocol(input).unwrap()).unwrap()
}

fn solution(input: &str) -> math_core::Solution {
    let problem = expr(input);
    let solution = solve(&problem, &Opts::new()).unwrap();
    let report = verify(&solution);
    assert!(report.passed(), "{input}: {report:?}");
    solution
}

fn antiderivative(input: &str) -> Expr {
    let solution = solution(input);
    match &solution.answer {
        Answer::Antiderivative {
            expr,
            var,
            constant,
        } => {
            assert_ne!(var, constant, "{input}");
            assert!(!expr.free_symbols().contains(constant), "{input}");
            expr.clone()
        }
        other => panic!("{input}: expected an antiderivative, got {other:?}"),
    }
}

fn rejects(input: &str) {
    assert_out_of_scope(input, "non_elementary_integral");
}

fn assert_out_of_scope(input: &str, expected: &str) {
    match solve(&expr(input), &Opts::new()) {
        Err(Unsupported::OutOfScope(reason)) => {
            assert_eq!(reason, expected, "{input}")
        }
        other => panic!("{input}: expected a clean rejection, got {other:?}"),
    }
}

macro_rules! integrates {
    ($(($name:ident, $input:literal)),* $(,)?) => {
        $(#[test] fn $name() { let _ = antiderivative($input); })*
    };
}

integrates! {
    (constant, "{integral({5})}"),
    (linear_combination, "{integral({3x^2+2x})}"),
    (square, "{integral({x^2})}"),
    (fifth_power, "{integral({x^5})}"),
    (reciprocal, "{integral({frac({1},{x})})}"),
    (inverse_square, "{integral({frac({1},{x^2})})}"),
    (sine, "{integral({sin({x})})}"),
    (cosine, "{integral({cos({x})})}"),
    (exponential, "{integral({\\e^x})}"),
    (general_base, "{integral({2^x})}"),
    (sec_squared, "{integral({sec({x})^2})}"),
    (reciprocal_cos_squared, "{integral({frac({1},{cos({x})^2})})}"),
    (csc_squared, "{integral({csc({x})^2})}"),
    (reciprocal_sin_squared, "{integral({frac({1},{sin({x})^2})})}"),
    (tangent, "{integral({tan({x})})}"),
    (cotangent, "{integral({cot({x})})}"),
    (hyperbolic_sine, "{integral({sinh({x})})}"),
    (hyperbolic_cosine, "{integral({cosh({x})})}"),
    (arctangent_form, "{integral({frac({1},{x^2+4})})}"),
    (arcsine_form, "{integral({frac({1},{root2({1-x^2})})})}"),
    (asinh_form, "{integral({frac({1},{root2({x^2+1})})})}"),
    (polynomial_sum, "{integral({x^3-4x+7})}"),
    (linear_sine, "{integral({sin({2x})})}"),
    (linear_cosine, "{integral({cos({3x})})}"),
    (linear_exponential, "{integral({\\e^(3x+1)})}"),
    (linear_reciprocal, "{integral({frac({1},{2x+1})})}"),
    (linear_root, "{integral({root2({2x+1})})}"),
    (linear_sine_shift, "{integral({sin({5x+2})})}"),
    (linear_negative, "{integral({\\e^(-x)})}"),
    (linear_shift_reciprocal, "{integral({frac({1},{x-3})})}"),
    (linear_power, "{integral({(3x+1)^4})}"),
    (substitution_exp_square, "{integral({x*\\e^(x^2)})}"),
    (substitution_sine_cosine, "{integral({sin({x})*cos({x})})}"),
    (substitution_rational, "{integral({frac({2x},{x^2+1})})}"),
    (substitution_log, "{integral({frac({ln({x})},{x})})}"),
    (substitution_angle, "{integral({frac({cos({x})},{1+sin({x})})})}"),
    (substitution_cube, "{integral({x^2*\\e^(x^3)})}"),
    (substitution_half, "{integral({frac({x},{x^2+1})})}"),
    (substitution_sine_square, "{integral({sin({x})^2*cos({x})})}"),
    (substitution_derivative_sum, "{integral({frac({2x+1},{x^2+x})})}"),
    (parts_x_exp, "{integral({x*\\e^x})}"),
    (parts_x_squared_exp, "{integral({x^2*\\e^x})}"),
    (parts_x_sine, "{integral({x*sin({x})})}"),
    (parts_x_cosine, "{integral({x*cos({x})})}"),
    (parts_log, "{integral({ln({x})})}"),
    (parts_x_log, "{integral({x*ln({x})})}"),
    (parts_arctangent, "{integral({atan({x})})}"),
    (parts_arcsine, "{integral({asin({x})})}"),
    (parts_cyclic_sine, "{integral({\\e^x*sin({x})})}"),
    (parts_cyclic_cosine, "{integral({\\e^(2x)*cos({3x})})}"),
    (parts_cyclic_decay, "{integral({\\e^(-x)*sin({2x})})}"),
    (parts_x_squared_log, "{integral({x^2*ln({x})})}"),
    (trig_sine_squared, "{integral({sin({x})^2})}"),
    (trig_cosine_squared, "{integral({cos({x})^2})}"),
    (trig_sine_cubed, "{integral({sin({x})^3})}"),
    (trig_cosine_cubed, "{integral({cos({x})^3})}"),
    (trig_product, "{integral({sin({2x})*cos({3x})})}"),
    (trig_product_equal, "{integral({sin({3x})*cos({3x})})}"),
    (trig_cosine_scaled_squared, "{integral({cos({2x})^2})}"),
    (fractions_distinct, "{integral({frac({1},{x^2-1})})}"),
    (fractions_two_linear, "{integral({frac({2x+3},{x^2+x-2})})}"),
    (fractions_repeated, "{integral({frac({1},{x^2*(x+1)})})}"),
    (fractions_quadratic, "{integral({frac({1},{x*(x^2+1)})})}"),
    (fractions_complete_square, "{integral({frac({x+2},{x^2+4x+5})})}"),
    (fractions_linear, "{integral({frac({1},{x+2})})}"),
    (fractions_improper, "{integral({frac({x^3+1},{x})})}"),
    (fractions_quadratic_over_linear, "{integral({frac({x^2},{x+1})})}"),
    (fractions_irreducible, "{integral({frac({1},{x^2+4x+13})})}"),
    (fractions_quadratic_numerator, "{integral({frac({x+1},{x^2+1})})}"),
    (fractions_three_linear, "{integral({frac({1},{x^3-x})})}"),
    (fractions_repeated_linear, "{integral({frac({1},{(x-1)^2})})}"),
}

#[test]
fn constant_skips_used_symbol() {
    let solution = solution("{integral({C*x},{x})}");
    match &solution.answer {
        Answer::Antiderivative { expr, constant, .. } => {
            assert_eq!(constant, &SymbolId::new("C1"));
            assert!(expr.free_symbols().contains(&SymbolId::new("C")));
            assert!(!expr.free_symbols().contains(constant));
        }
        other => panic!("unexpected answer {other:?}"),
    }
}

#[test]
fn constant_skips_several_symbols() {
    let body = Expr::mul(vec![Expr::sym("C"), Expr::sym("C1"), Expr::sym("x")]);
    let problem = Expr::integral(body, Some(SymbolId::new("x")), None);
    let solution = solve(&problem, &Opts::new()).unwrap();
    assert!(verify(&solution).passed());
    match &solution.answer {
        Answer::Antiderivative { constant, .. } => {
            assert_eq!(constant, &SymbolId::new("C2"));
        }
        other => panic!("unexpected answer {other:?}"),
    }
}

#[test]
fn reports_named_method() {
    let solution = solution("{integral({x*\\e^x})}");
    assert!(matches!(
        solution.method,
        MethodId::IntegralByParts | MethodId::IntegralSubstitution
    ));
}

#[test]
fn rejects_exponential_square() {
    rejects("{integral({\\e^(x^2)})}");
}

#[test]
fn rejects_sine_over_x() {
    rejects("{integral({frac({sin({x})},{x})})}");
}

#[test]
fn rejects_reciprocal_log() {
    rejects("{integral({frac({1},{ln({x})})})}");
}

#[test]
fn rejects_cubic_denominator() {
    assert_out_of_scope(
        "{integral({frac({1},{x^3+x+1})})}",
        "irreducible_denominator_degree_gt_2",
    );
}

#[test]
fn solves_repeated_quadratic() {
    let _ = antiderivative("{integral({frac({1},{(x^2+1)^2})})}");
}

#[test]
fn c1_integral_with_deriv_order_is_rejected() {
    let opts = Opts::new().with_deriv_order(2);
    assert!(matches!(
        solve(&expr("{integral({x^2})}"), &opts),
        Err(Unsupported::OutOfScope("conflicting_deriv_order"))
    ));
}

#[test]
fn c2_non_monic_partial_fraction_denominators_are_proved() {
    for input in [
        "{integral({frac({1},{2x^2+8})})}",
        "{integral({frac({1},{2x+6})})}",
    ] {
        let sol = solution(input);
        assert_eq!(sol.confidence, Confidence::Proved, "{input}");
    }
}

#[test]
fn m3_real_irrational_quadratic_denominator_integrates() {
    let sol = solution("{integral({frac({1},{x^2-2})})}");
    assert!(verify(&sol).passed());
}

#[test]
fn m8_linear_argument_sec_and_csc_squared_integrate() {
    for input in [
        "{integral({sec({2x})^2})}",
        "{integral({frac({1},{cos({3x+1})^2})})}",
        "{integral({csc({2x})^2})}",
    ] {
        let sol = solution(input);
        assert_eq!(sol.confidence, Confidence::Proved, "{input}");
    }
}

#[test]
fn n1_zero_integral_wrt_c_avoids_constant_collision() {
    let problem = Expr::integral(Expr::int(0), Some(SymbolId::new("C")), None);
    let sol = solve(&problem, &Opts::new()).unwrap();
    assert!(verify(&sol).passed());
    match sol.answer {
        Answer::Antiderivative { var, constant, .. } => {
            assert_eq!(var, SymbolId::new("C"));
            assert_eq!(constant, SymbolId::new("C1"));
        }
        other => panic!("unexpected answer {other:?}"),
    }
}

#[test]
fn scaled_trig_power_mixed_sum_and_neg_half_power_are_verified() {
    let trig_sol = solution("{integral({3*sin({x})^2})}");
    assert!(verify(&trig_sol).passed());
    for input in [
        "{integral({x*\\e^x+sin({x})})}",
        "{integral({(3x+1)^(-frac({1},{2}))})}",
        "{integral({x^2})}",
        "{integral({x*\\e^(x^2)})}",
        "{integral({x*\\e^x})}",
        "{integral({frac({1},{x^2-1})})}",
    ] {
        let sol = solution(input);
        assert_eq!(sol.confidence, Confidence::Proved, "{input}");
    }
}

#[test]
fn multivariable_integral_without_target_needs_assumption() {
    assert!(matches!(
        solve(&expr("{integral({a*x})}"), &Opts::new()),
        Err(Unsupported::NeedsAssumption { .. })
    ));
}

#[test]
fn usub_radical_integrals_are_proved_symbolically() {
    for input in [
        "{integral({x*root2({x^2+5})},{x})}",
        "{integral({x*root({3},{x^2+1})},{x})}",
        "{integral({x^2*root2({x^3+2})},{x})}",
    ] {
        let sol = solution(input);
        assert_eq!(sol.method, MethodId::IntegralSubstitution, "{input}");
        assert_eq!(sol.confidence, Confidence::Proved, "{input}");
    }
}

#[test]
fn parts_with_trig_power_double_and_triple_angles_are_proved() {
    for input in [
        "{integral({x*(sin({x}))^2},{x})}",
        "{integral({x*(sin({x}))^3},{x})}",
        "{integral({x^2*(sin({x}))^2},{x})}",
    ] {
        let sol = solution(input);
        assert_eq!(sol.method, MethodId::IntegralByParts, "{input}");
        assert_eq!(sol.confidence, Confidence::Proved, "{input}");
    }
}

#[test]
fn high_degree_linear_power_integrals_prove_without_expanding() {
    for input in [
        "{integral({x*(1-x)^99},{x})}",
        "{integral({x*(1-x)^2014},{x})}",
        "{integral({x*(1-x)^2020},{x})}",
    ] {
        let sol = solution(input);
        assert_eq!(sol.confidence, Confidence::Proved, "{input}");
    }
}

#[test]
fn radical_parts_usub_guards_and_nested_log_integrals_prove() {
    for input in [
        "{integral({frac({x},{(x^2+4)^(frac({5},{2}))})},{x})}",
        "{integral({frac({cos({x})},{((sin({x}))^2+sin({x}))})},{x})}",
        "{integral({root2({x})*ln({x})},{x})}",
        "{integral({(sec({x}))^2*(tan({x}))^4},{x})}",
        "{integral({\\e^(-1)*\\e^(-x)},{x})}",
        "{integral({frac({x^2},{root2({-x^2+4*x})})},{x})}",
        "{integral({frac({1},{root2({-3*x^2-5*x-2})})},{x})}",
        "{integral({frac({ln({ln({x})+1})},{x})},{x})}",
        "{integral({frac({x*atan({x})},{root2({x^2+1})})},{x})}",
        "{integral({frac({(x^2+1)*atan({x})},{x^5})},{x})}",
        "{integral({frac({acoth({x})},{(1-x^2)})},{x})}",
    ] {
        let sol = solution(input);
        assert_eq!(sol.confidence, Confidence::Proved, "{input}");
    }
}

#[test]
fn degree_4_to_6_partial_fractions_expanded_and_higher_parts_prove() {
    for input in [
        "{integral({frac({1},{x*(x+1)^2*(x-1)})},{x})}",
        "{integral({frac({1},{x^4*(x^2+1)})},{x})}",
        "{integral({frac({1},{x^4+x^2+1})},{x})}",
        "{integral({x^2*(2*x^2+x)^2},{x})}",
        "{integral({root2({x})*(x^2+1)},{x})}",
        "{integral({frac({x^2+1},{root2({x})})},{x})}",
        "{integral({(x+\\e^x)^2},{x})}",
        "{integral({x^3*cos({x})},{x})}",
        "{integral({x^3*sin({x})},{x})}",
        "{integral({(x^6-x^5+x^4-x^3+1)*\\e^x},{x})}",
        "{integral({sec({x})*tan({x})},{x})}",
        "{integral({csc({2*x})*cot({2*x})},{x})}",
        "{integral({sec({x})},{x})}",
        "{integral({csc({x})},{x})}",
        "{integral({tanh({x})},{x})}",
        "{integral({coth({x})},{x})}",
        "{integral({(sech({x}))^2},{x})}",
        "{integral({(sin({x}))^4},{x})}",
        "{integral({(cos({x}))^4},{x})}",
        "{integral({(sin({x}))^5},{x})}",
        "{integral({(cos({x}))^5},{x})}",
        "{integral({(tan({x}))^2},{x})}",
        "{integral({(tan({2*x})+1)^2},{x})}",
        "{integral({sin({5*x})*sin({3*x})},{x})}",
        "{integral({cos({4*x})*cos({2*x})},{x})}",
        "{integral({(sinh({x}))^2},{x})}",
    ] {
        let sol = solution(input);
        assert_eq!(sol.confidence, Confidence::Proved, "{input}");
    }
}

#[test]
fn extended_usub_proportional_power_factored_and_mixed_sums_prove() {
    for input in [
        "{integral({frac({(x+1)},{(x^2+2*x+2)^3})},{x})}",
        "{integral({x^3*\\e^(x^2)},{x})}",
        "{integral({x^5*cos({x^3})},{x})}",
        "{integral({x*root2({x+1})},{x})}",
        "{integral({frac({1},{x*(1-ln({x}))})},{x})}",
        "{integral({frac({1},{x*ln({x})+2*x})},{x})}",
        "{integral({frac({\\e^(x+1)},{(\\e^x+1)})},{x})}",
        "{integral({frac({(1+frac({1},{x}))},{(x+ln({x}))^(frac({3},{2}))})+frac({1},{x})},{x})}",
        "{integral({frac({(sin({x})+cos({x}))},{root({3},{sin({x})-cos({x})})})},{x})}",
        "{integral({frac({1},{\\e^x+1})},{x})}",
        "{integral({frac({root2({x})},{(x+1)})},{x})}",
        "{integral({frac({1},{root2({x})*(2*x-1)})},{x})}",
        "{integral({frac({1},{(x-2)*root2({x+2})})},{x})}",
        "{integral({frac({x},{(x^2+1)*(x^2+2)*(x^2+3)*(x^2+4)})},{x})}",
        "{integral({(-3*x^(frac({3},{5}))+x^(frac({3},{2})))^2*(-frac({x^(frac({2},{3}))},{3})+4*x^(frac({3},{2})))},{x})}",
        "{integral({(cos({2*x}))^4*(sin({2*x}))^2},{x})}",
        "{integral({cos({x})*cos({3*x})*cos({5*x})},{x})}",
        "{integral({(-sin({2019*x})+cos({3*x}))*sin({2*x})+cos({3*x})},{x})}",
        "{integral({(cos({2026*x}))^2*cos({1013*x})},{x})}",
        "{integral({x^2*cos({7*x^3})*\\e^(4*x^3)},{x})}",
        "{integral({frac({1},{x*root2({4-9*(ln({x}))^2})})},{x})}",
        "{integral({frac({1},{x*(ln({7*x}))^2+x*ln({7*x})+x})},{x})}",
        "{integral({frac({1},{x*(sin({ln({x})})+1)})},{x})}",
        "{integral({(cos({6*x}))^3*sin({x})},{x})}",
        "{integral({x^2*cos({4*x^3})*cos({5*x^3})},{x})}",
        "{integral({(3*x+2)^6*((3*x+2)^14+(3*x+2)^7+1)^2},{x})}",
        "{integral({root2({1-(tan({x}))^2})*(sec({x}))^2},{x})}",
        "{integral({root2({(tanh({x}))^2+1})*(sech({x}))^2},{x})}",
        "{integral({frac({(3*x^2+-2*x^3+x^4)},{x^2})},{x})}",
        "{integral({frac({1},{(sin({3}))^2*x})},{x})}",
        "{integral({frac({(sin({x}))^3},{(cos({x}))^5})},{x})}",
        "{integral({frac({(sin({x})-cos({x}))},{(sin({x})+cos({x}))^5})},{x})}",
        "{integral({frac({(3*x+3*x^2+2*x^3+2)},{(x+x^2+1)*(x^2+1)})},{x})}",
        "{integral({frac({(6*x+4*x^2+3*x^3)},{(x^2+2)*(2*x+x^2+2)})},{x})}",
        "{integral({frac({(12*x+7*x^2+3*x^3+6)},{(x+x^2+3)*(2*x+x^2+3)})},{x})}",
        "{integral({frac({(3*x+4*x^2+4)},{(x^2+1)*(x+x^2+1)})},{x})}",
    ] {
        let sol = solution(input);
        assert_eq!(sol.confidence, Confidence::Proved, "{input}");
    }
}

#[test]
fn trig_power_ostrogradsky_chebyshev_weierstrass_and_repeated_quad_prove() {
    for input in [
        "{integral({frac({1},{(sin({x}))^7*cos({x})})},{x})}",
        "{integral({(sin({x}))^4*(cos({x}))^6},{x})}",
        "{integral({frac({3*(cos({2*x}))^4},{sin({2*x})})},{x})}",
        "{integral({frac({6},{(sin({3*x}))^6})},{x})}",
        "{integral({3*(cot({-7*x}))^6},{x})}",
        "{integral({2*(tan({-10*x}))^4},{x})}",
        "{integral({8*(cot({-4*x}))^5*(csc({4*x}))^4},{x})}",
        "{integral({frac({1},{(cos({5*x}))^3})},{x})}",
        "{integral({frac({1},{(sin({x}))^5})},{x})}",
        "{integral({frac({x^3},{root2({x+x^2+1})})},{x})}",
        "{integral({frac({(x+2)},{root2({25*x^2+10*x+6})})},{x})}",
        "{integral({frac({root2({x^2+25})},{5*x})},{x})}",
        "{integral({-frac({2*(x^2+4)^(frac({1},{2}))},{x^4})},{x})}",
        "{integral({frac({(x^2+1)^(frac({1},{2}))},{x^6})},{x})}",
        "{integral({frac({3},{(sin({2*x})+3+cos({2*x}))})},{x})}",
        "{integral({frac({(3*x+4)},{(x+x^2+7)^2})},{x})}",
        "{integral({frac({21*x^2},{(7*x^3+2)*ln({-frac({7*x^3},{2})-1})})},{x})}",
    ] {
        let sol = solution(input);
        assert_eq!(sol.confidence, Confidence::Proved, "{input}");
    }
}

#[test]
fn trig_pole_usub_integrals_emit_domain_guards_and_prove() {
    for input in [
        "{integral({frac({1},{tan({x})})},{x})}",
        "{integral({csc({x})^3},{x})}",
        "{integral({sec({x})^5},{x})}",
        "{integral({csc({x})*sec({x})},{x})}",
        "{integral({cot({x})^2*csc({x})^3},{x})}",
        "{integral({sec({\\e^x-1})^3*\\e^x},{x})}",
        "{integral({frac({csc({root2({x})})^3},{root2({x})})},{x})}",
    ] {
        let sol = solution(input);
        assert_eq!(sol.confidence, Confidence::Proved, "{input}");
    }
}
