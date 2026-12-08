//! V25-02 trigonometric, Weierstrass and radical integration coverage.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::ast::{Answer, Expr, MethodId, Opts, Solution, Unsupported};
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
    solution
}

fn assert_answer(input: &str, expected: &str) {
    let solution = solved(input);
    let actual = match &solution.answer {
        Answer::Expr(actual) | Answer::Antiderivative { expr: actual, .. } => actual,
        other => panic!("{input}: unexpected answer {other:?}"),
    };
    assert_eq!(
        canon(actual).unwrap(),
        canon(&expr(expected)).unwrap(),
        "{input}: got {actual:?}"
    );
}

#[test]
fn sqrt_difference_of_squares_verifies() {
    let solution = solved("{integral({root2({9-x^2})},{x})}");
    assert_eq!(solution.method, MethodId::IntegralSubstitution);
}

#[test]
fn inverse_sqrt_sum_of_squares_verifies() {
    assert_answer(
        "{integral({frac({1},{root2({x^2+9})})},{x})}",
        "{ln({x+root2({x^2+9})})}",
    );
}

#[test]
fn squared_sum_of_squares_verifies() {
    let solution = solved("{integral({frac({1},{(x^2+9)^2})},{x})}");
    assert_eq!(solution.method, MethodId::IntegralSubstitution);
}

#[test]
fn sqrt_sum_of_squares_verifies() {
    solved("{integral({root2({x^2+9})},{x})}");
}

#[test]
fn inverse_sqrt_difference_of_squares_verifies() {
    assert_answer(
        "{integral({frac({1},{root2({x^2-9})})},{x})}",
        "{ln({abs({x+root2({x^2-9})})})}",
    );
}

#[test]
fn sqrt_difference_of_squares_with_a_square_coefficient_verifies() {
    solved("{integral({root2({4*x^2-9})},{x})}");
}

#[test]
fn squared_numerator_over_sqrt_verifies() {
    solved("{integral({frac({x^2},{root2({9-x^2})})},{x})}");
}

#[test]
fn completed_square_linear_shift_verifies() {
    solved("{integral({root2({9-(x-2)^2})},{x})}");
    solved("{integral({frac({1},{root2({9-(x-2)^2})})},{x})}");
}

#[test]
fn weierstrass_with_cosine_verifies() {
    solved("{integral({frac({1},{2+cos({x})})},{x})}");
}

#[test]
fn weierstrass_with_sine_and_offset_verifies() {
    solved("{integral({frac({1},{2+3*sin({x})})},{x})}");
    solved("{integral({frac({1},{sin({x})+cos({x})+3})},{x})}");
}

#[test]
fn rationalizing_root_one_over_one_plus_sqrt_verifies() {
    assert_answer(
        "{integral({frac({1},{1+root2({x})})},{x})}",
        "{2*root2({x})-2*ln({abs({1+root2({x})})})}",
    );
}

#[test]
fn rationalizing_root_sqrt_over_linear_verifies() {
    assert_answer(
        "{integral({frac({root2({x})},{1+x})},{x})}",
        "{2*root2({x})-2*atan({root2({x})})}",
    );
}

#[test]
fn rationalizing_root_reciprocal_product_verifies() {
    solved("{integral({frac({1},{x*root2({x+1})})},{x})}");
}

#[test]
fn triple_iterated_integral_verifies() {
    assert_answer(
        "{integral_def({0},{1},{integral_def({0},{1},{integral_def({0},{1},{x*y*z},{x})},{y})},{z})}",
        "{frac({1},{8})}",
    );
}

#[test]
fn mixed_infinite_bounds_improper_integral_verifies() {
    assert_answer(
        "{integral_def({-inf},{inf},{frac({1},{4+x^2})})}",
        "{frac({pi},{2})}",
    );
}

#[test]
fn interior_poles_stay_fail_closed() {
    // An unconditional FTC would return the bogus value -2 for this divergent integral.
    for input in [
        "{integral_def({-1},{1},{frac({1},{x^2})})}",
        "{integral_def({-1},{1},{frac({1},{x})})}",
    ] {
        let result = solve(&expr(input), &Opts::new());
        assert!(
            matches!(result, Err(Unsupported::OutOfScope("interior_singularity"))),
            "{input}: {result:?}"
        );
    }
}

#[test]
fn forged_trig_antiderivative_is_rejected() {
    let mut solution = solved("{integral({root2({9-x^2})},{x})}");
    let wrong = expr("{frac({x^2},{2})}");
    let step = solution.steps.last_mut().expect("at least one step");
    step.after = wrong.clone();
    solution.answer = Answer::Expr(wrong);
    assert!(!verify(&solution).passed());
}
