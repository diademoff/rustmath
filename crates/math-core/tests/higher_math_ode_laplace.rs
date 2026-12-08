//! V2.6 extended ODE and Laplace transform acceptance tests.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::{solve, to_expr, verify};

fn problem(protocol: &str) -> math_core::ast::Solution {
    let node = math_core::parse_protocol(protocol).expect("parse protocol");
    let expr = to_expr(&node).expect("convert protocol");
    let solution = solve(&expr, &math_core::ast::Opts::new()).expect("solve");
    assert!(
        verify(&solution).passed(),
        "verification failed for {protocol}: {:?}",
        verify(&solution)
    );
    solution
}

#[test]
fn cauchy_euler_distinct_roots() {
    let solution =
        problem("{x^2*nderivation_diff({x},{2},{y})-2*x*derivation_diff({x},{y})+2*y=0}");
    assert_eq!(solution.method, math_core::MethodId::OdeSecondOrder);
}

#[test]
fn cauchy_euler_repeated_root() {
    problem("{x^2*nderivation_diff({x},{2},{y})-3*x*derivation_diff({x},{y})+4*y=0}");
}

#[test]
fn cauchy_euler_complex_roots() {
    problem("{x^2*nderivation_diff({x},{2},{y})+x*derivation_diff({x},{y})+y=0}");
}

#[test]
fn third_order_constant_coefficients() {
    problem(
        "{nderivation_diff({x},{3},{y})-6*nderivation_diff({x},{2},{y})+11*derivation_diff({x},{y})-6*y=0}",
    );
}

#[test]
fn system_distinct_real_eigenvalues() {
    let solution = problem(
        "system({=({derivation_diff({t},{x})},{x+y})},{=({derivation_diff({t},{y})},{4*x+y})})",
    );
    assert_eq!(solution.method, math_core::MethodId::OdeSystem);
}

#[test]
fn system_repeated_eigenvalue() {
    problem("system({=({derivation_diff({t},{x})},{x+y})},{=({derivation_diff({t},{y})},{y})})");
}

#[test]
fn system_complex_eigenvalues() {
    problem("system({=({derivation_diff({t},{x})},{y})},{=({derivation_diff({t},{y})},{-x})})");
}

#[test]
fn laplace_shifted_sine() {
    let solution = problem("{laplace({\\e^(2*t)*sin({t})},{t},{s})}");
    assert_eq!(solution.method, math_core::MethodId::LaplaceTransform);
}

#[test]
fn laplace_inverse_partial_fractions() {
    let solution = problem("{ilaplace({(s+3)/((s+1)*(s+2))},{s},{t})}");
    assert_eq!(solution.method, math_core::MethodId::InverseLaplace);
}

#[test]
fn laplace_inverse_completing_square() {
    problem("{ilaplace({(s+1)/(s^2+2*s+5)},{s},{t})}");
}

#[test]
fn fourth_order_constant_coefficients() {
    problem("{nderivation_diff({x},{4},{y})-5*nderivation_diff({x},{2},{y})+4*y=0}");
}

#[test]
fn cauchy_euler_initial_value() {
    problem(
        "system({=({x^2*nderivation_diff({x},{2},{y})+x*derivation_diff({x},{y})-y},{0})},{=({function({y},{1})},{2})},{=({eval_expr({y},{1},{1})},{0})})",
    );
}

#[test]
fn variation_of_parameters_repeated_root() {
    problem(r"{nderivation_diff({x},{2},{y})-2*derivation_diff({x},{y})+y=\e^x/x}");
}

#[test]
fn system_with_initial_conditions() {
    let solution = problem(
        "system({=({derivation_diff({t},{x})},{x+y})},{=({derivation_diff({t},{y})},{4*x+y})},{=({function({x},{0})},{1})},{=({function({y},{0})},{0})})",
    );
    assert_eq!(solution.method, math_core::MethodId::OdeSystem);
}

#[test]
fn laplace_power_table() {
    problem("{laplace({t^2},{t},{s})}");
}

#[test]
fn laplace_cosine_table() {
    problem("{laplace({cos({3*t})},{t},{s})}");
}

#[test]
fn laplace_shifted_power() {
    problem("{laplace({\\e^(2*t)*t^2},{t},{s})}");
}

#[test]
fn laplace_inverse_exponential_table() {
    problem("{ilaplace({1/(s-2)},{s},{t})}");
}

#[test]
fn laplace_inverse_repeated_linear_factor() {
    problem("{ilaplace({1/s^2},{s},{t})}");
    problem("{ilaplace({1/(s-2)^2},{s},{t})}");
}

#[test]
fn laplace_power_times_trigonometric() {
    problem("{laplace({t*sin({t})},{t},{s})}");
}

#[test]
fn variation_of_parameters_secant() {
    problem(r"{nderivation_diff({x},{2},{y})+y=sec({x})}");
}

#[test]
fn variation_of_parameters_tangent() {
    problem(r"{nderivation_diff({x},{2},{y})+y=tan({x})}");
}

#[test]
fn variation_of_parameters_reciprocal() {
    problem(r"{nderivation_diff({x},{2},{y})=1/x}");
}

#[test]
fn laplace_hyperbolic_tables() {
    problem("{laplace({sinh({2*t})},{t},{s})}");
    problem("{laplace({cosh({2*t})},{t},{s})}");
}
