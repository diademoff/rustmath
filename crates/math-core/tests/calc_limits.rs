//! M3-07 end-to-end coverage for exact single-variable limits.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::ast::{Answer, Confidence, DivergenceKind, Expr, MathConst, Opts};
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
    match &solution.answer {
        Answer::Expr(actual) => assert!(
            equivalent(actual, &expected),
            "{input}: expected {expected}, got {actual}"
        ),
        other => panic!("{input}: unexpected answer {other:?}"),
    }
}

fn assert_diverges(input: &str, kind: DivergenceKind) {
    let solution = solve(&expr(input), &Opts::new()).unwrap();
    assert!(
        verify(&solution).passed(),
        "verification failed for {input}"
    );
    assert_eq!(solution.answer, Answer::Diverges { kind }, "{input}");
}

fn e_power(order: i64) -> Expr {
    Expr::pow(Expr::constant(MathConst::E), Expr::int(order))
}

fn pi_over_two() -> Expr {
    Expr::mul(vec![Expr::rat(1, 2), Expr::constant(MathConst::Pi)])
}

macro_rules! cases {
    ($(($name:ident, $input:literal, $expected:expr)),* $(,)?) => {
        $(#[test] fn $name() { assert_answer($input, $expected); })*
    };
}

macro_rules! diverges {
    ($(($name:ident, $input:literal, $kind:ident)),* $(,)?) => {
        $(#[test] fn $name() { assert_diverges($input, DivergenceKind::$kind); })*
    };
}

cases! {
    (x_squared_at_two, "{lim({2},{x^2})}", Expr::int(4)),
    (constant_at_three, "{lim({3},{7})}", Expr::int(7)),
    (linear_at_zero, "{lim({0},{x+1})}", Expr::int(1)),
    (linear_right_at_zero, "{lim_right({0},{x+1})}", Expr::int(1)),
    (linear_left_at_zero, "{lim_left({0},{x+1})}", Expr::int(1)),
    (linear_fixture, "{lim({3},{2x+1})}", Expr::int(7)),
    (quadratic_plus_one, "{lim({1},{x^2+1})}", Expr::int(2)),
    (quadratic_at_two, "{lim({2},{3x^2-2x})}", Expr::int(8)),
    (removable_square, "{lim({1},{frac({x^2-1},{x-1})})}", Expr::int(2)),
    (removable_four, "{lim({2},{frac({x^2-4},{x-2})})}", Expr::int(4)),
    (removable_square_shift, "{lim({-1},{frac({x^2+2x+1},{x+1})})}", Expr::int(0)),
    (removable_cube, "{lim({1},{frac({x^3-1},{x-1})})}", Expr::int(3)),
    (removable_nine, "{lim({3},{frac({x^2-9},{x-3})})}", Expr::int(6)),
    (removable_eight, "{lim({2},{frac({x^3-8},{x-2})})}", Expr::int(12)),
    (sin_over_x, "{lim({0},{frac({sin({x})},{x})})}", Expr::int(1)),
    (tan_over_x, "{lim({0},{frac({tan({x})},{x})})}", Expr::int(1)),
    (one_minus_cos, "{lim({0},{frac({1-cos({x})},{x^2})})}", Expr::rat(1, 2)),
    (exp_minus_one, "{lim({0},{frac({\\e^x-1},{x})})}", Expr::int(1)),
    (ln_one_plus_x, "{lim({0},{frac({ln({1+x})},{x})})}", Expr::int(1)),
    (radical_conjugate, "{lim({0},{frac({root2({x+1})-1},{x})})}", Expr::rat(1, 2)),
    (radical_at_four, "{lim({4},{frac({root2({x})-2},{x-4})})}", Expr::rat(1, 4)),
    (tan_minus_sin, "{lim({0},{frac({tan({x})-sin({x})},{x^3})})}", Expr::rat(1, 2)),
    (exp_second_order, "{lim({0},{frac({\\e^x-1-x},{x^2})})}", Expr::rat(1, 2)),
    (x_minus_sin, "{lim({0},{frac({x-sin({x})},{x^3})})}", Expr::rat(1, 6)),
    (sin_two_x, "{lim({0},{frac({sin({2x})},{x})})}", Expr::int(2)),
    (sin_three_x_scaled, "{lim({0},{frac({sin({3x})},{2x})})}", Expr::rat(3, 2)),
    (exp_two_x, "{lim({0},{frac({\\e^(2x)-1},{x})})}", Expr::int(2)),
    (cos_ratio, "{lim({0},{frac({1-cos({x})},{x*sin({x})})})}", Expr::rat(1, 2)),
    (exp_third_order, "{lim({0},{frac({\\e^x-1-x-frac({x^2},{2})},{x^3})})}", Expr::rat(1, 6)),
    (ln_minus_x, "{lim({0},{frac({ln({1+x})-x},{x^2})})}", Expr::rat(-1, 2)),
    (ratio_at_infinity, "{lim({inf},{frac({2x+1},{x-3})})}", Expr::int(2)),
    (reciprocal_at_infinity, "{lim({inf},{frac({1},{x})})}", Expr::int(0)),
    (quadratic_ratio, "{lim({inf},{frac({x^2+1},{3x^2-x})})}", Expr::rat(1, 3)),
    (lower_degree_ratio, "{lim({inf},{frac({x+1},{x^2+1})})}", Expr::int(0)),
    (quadratic_ratio_two, "{lim({inf},{frac({2x^2+3},{x^2})})}", Expr::int(2)),
    (cubic_ratio_negative, "{lim({-inf},{frac({3x^3-x},{x^3+2})})}", Expr::int(3)),
    (exp_decay, "{lim({-inf},{\\e^x})}", Expr::int(0)),
    (exp_negative, "{lim({inf},{\\e^(-x)})}", Expr::int(0)),
    (x_times_decay, "{lim({inf},{x*\\e^(-x)})}", Expr::int(0)),
    (log_over_x, "{lim({inf},{frac({ln({x})},{x})})}", Expr::int(0)),
    (fifth_over_cube, "{lim({inf},{frac({5},{x^3})})}", Expr::int(0)),
    (atan_positive, "{lim({inf},{atan({x})})}", pi_over_two()),
    (atan_negative, "{lim({-inf},{atan({x})})}", Expr::mul(vec![Expr::int(-1), pi_over_two()])),
    (exp_growth, "{lim({inf},{frac({x^2},{\\e^x})})}", Expr::int(0)),
    (cubic_exp_growth, "{lim({inf},{frac({x^3},{\\e^x})})}", Expr::int(0)),
    (one_plus_inv, "{lim({inf},{(1+frac({1},{x}))^x})}", Expr::constant(MathConst::E)),
    (one_plus_two_inv, "{lim({inf},{(1+frac({2},{x}))^(3x)})}", e_power(6)),
    (one_plus_inv_squared, "{lim({inf},{(1+frac({1},{x}))^(2x)})}", e_power(2)),
    (one_minus_inv, "{lim({inf},{(1-frac({1},{x}))^x})}", e_power(-1)),
    (one_plus_three_inv, "{lim({inf},{(1+frac({3},{x}))^frac({x},{3})})}", Expr::constant(MathConst::E)),
}

diverges! {
    (x_squared_infinity, "{lim({inf},{x^2})}", PosInfinity),
    (cube_negative_infinity, "{lim({-inf},{x^3})}", NegInfinity),
    (linear_negative_infinity, "{lim({-inf},{x})}", NegInfinity),
    (square_negative_infinity, "{lim({-inf},{x^2})}", PosInfinity),
    (right_pole, "{lim_right({0},{frac({1},{x})})}", PosInfinity),
    (left_pole, "{lim_left({0},{frac({1},{x})})}", NegInfinity),
    (two_sided_pole, "{lim({0},{frac({1},{x})})}", DoesNotExist),
    (square_pole, "{lim({0},{frac({1},{x^2})})}", PosInfinity),
    (square_pole_right, "{lim_right({0},{frac({1},{x^2})})}", PosInfinity),
    (square_pole_left, "{lim_left({0},{frac({1},{x^2})})}", PosInfinity),
    (negative_pole, "{lim_right({0},{frac({-1},{x})})}", NegInfinity),
    (shifted_pole_right, "{lim_right({1},{frac({1},{x-1})})}", PosInfinity),
    (shifted_pole_left, "{lim_left({1},{frac({1},{x-1})})}", NegInfinity),
    (scaled_square_pole, "{lim({0},{frac({2},{x^2})})}", PosInfinity),
    (log_at_zero_right, "{lim_right({0},{ln({x})})}", NegInfinity),
    (log_shifted_right, "{lim_right({x},{1},{ln({x-1})})}", NegInfinity),
    (log_shifted_left_neg, "{lim_left({x},{2},{ln({2-x})})}", NegInfinity),
    (log_at_infinity, "{lim({inf},{ln({x})})}", PosInfinity),
    (exp_at_infinity, "{lim({inf},{\\e^x})}", PosInfinity),
    (sine_at_infinity, "{lim({inf},{sin({x})})}", DoesNotExist),
    (cosine_at_infinity, "{lim({inf},{cos({x})})}", DoesNotExist),
}

#[test]
fn finite_limits_are_proved() {
    let solution = solve(&expr("{lim({0},{frac({sin({x})},{x})})}"), &Opts::new()).unwrap();
    assert_eq!(solution.confidence, Confidence::Proved);
}

#[test]
fn numeric_limit_is_reported_honestly() {
    let solution = solve(&expr("{lim({inf},{(1+frac({1},{x}))^x})}"), &Opts::new()).unwrap();
    assert_eq!(solution.confidence, Confidence::Numeric);
    assert!(verify(&solution).passed());
}

#[test]
fn logarithm_left_of_zero_is_out_of_scope() {
    assert!(solve(&expr("{lim_left({0},{ln({x})})}"), &Opts::new()).is_err());
    assert!(solve(&expr("{lim_left({x},{1},{ln({x-1})})}"), &Opts::new()).is_err());
}

#[test]
fn c1_dne_step_after_is_never_zero() {
    for input in ["{lim({0},{frac({1},{x})})}", "{lim({inf},{sin({x})})}"] {
        let solution = solve(&expr(input), &Opts::new()).unwrap();
        assert_eq!(
            solution.answer,
            Answer::Diverges {
                kind: DivergenceKind::DoesNotExist
            }
        );
        assert!(verify(&solution).passed());
        assert!(
            solution.steps.iter().all(|step| step.after != Expr::int(0)),
            "{input} leaked synthetic zero into step.after"
        );
    }
}

#[test]
fn c3_high_order_truncation_does_not_fabricate_zero() {
    // 7th-order Taylor remainder divided by x^7 is -1/5040, never 0 from truncation.
    let high_order = "{lim({0},{frac({sin({x})-x+frac({x^3},{6})-frac({x^5},{120})},{x^7})})}";
    if let Ok(solution) = solve(&expr(high_order), &Opts::new()) {
        assert_ne!(solution.answer, Answer::Expr(Expr::int(0)));
        assert!(verify(&solution).passed());
    }
}

#[test]
fn m5_leading_cancellation_and_continuous_transcendental_limits() {
    assert_answer("{lim({inf},{(x+1)-x})}", Expr::int(1));
    assert_answer("{lim({1},{\\e^x})}", Expr::Const(MathConst::E));
    assert_answer("{lim({inf},{atan({frac({1},{x})})})}", Expr::int(0));
    assert_answer("{lim({inf},{sin({frac({1},{x})})})}", Expr::int(0));
}

#[test]
fn constant_exp_product_is_not_divergent() {
    let solution = solve(&expr("{lim({inf},{\\e^(2*3)})}"), &Opts::new()).unwrap();
    assert!(verify(&solution).passed());
    assert_eq!(
        solution.answer,
        Answer::Expr(canon(&expr("{\\e^6}")).unwrap())
    );
}

#[test]
fn neg_infinity_negative_slope_exp_diverges_positively() {
    let solution = solve(&expr("{lim({-inf},{\\e^(-x)})}"), &Opts::new()).unwrap();
    assert_eq!(
        solution.answer,
        Answer::Diverges {
            kind: DivergenceKind::PosInfinity
        }
    );
    assert!(verify(&solution).passed());
}

#[test]
fn shifted_rational_ratio_euler_limits_solve_and_verify() {
    assert_answer(
        "{lim({inf},{(frac({x+2},{x+3}))^(3*x)})}",
        canon(&expr("{\\e^(-3)}")).unwrap(),
    );
    assert_answer("{lim({inf},{(frac({x+2},{x+2}))^(4*x)})}", Expr::int(1));
    assert_answer(
        "{lim({inf},{(frac({2*x+5},{2*x-1}))^(x)})}",
        canon(&expr("{\\e^3}")).unwrap(),
    );
}

#[test]
fn scaled_radical_conjugate_and_general_exp_lhopital_limits_are_proved() {
    let rad = solve(&expr("{lim({inf},{x*(root2({x^2+5})-x)})}"), &Opts::new()).unwrap();
    assert_eq!(rad.confidence, Confidence::Proved);
    assert_eq!(rad.answer, Answer::Expr(Expr::rat(5, 2)));
    assert!(verify(&rad).passed());

    let exp = solve(&expr("{lim({0},{frac({3^x-1},{2*x})})}"), &Opts::new()).unwrap();
    assert_eq!(exp.confidence, Confidence::Proved);
    assert_eq!(
        exp.answer,
        Answer::Expr(canon(&expr("{frac({ln({3})},{2})}")).unwrap())
    );
    assert!(verify(&exp).passed());
}

#[test]
fn laurent_cot_finite_one_to_inf_and_infinity_limits_are_proved() {
    let cot = solve(
        &expr("{lim({x},{0},{frac({1},{x^2})-(cot({x}))^2})}"),
        &Opts::new(),
    )
    .unwrap();
    assert_eq!(cot.confidence, Confidence::Proved);
    assert_eq!(cot.answer, Answer::Expr(Expr::rat(2, 3)));
    assert!(verify(&cot).passed());

    let pow = solve(
        &expr("{lim({x},{0},{(frac({sin({2*x})},{2*x}))^(frac({1},{4*x^2}))})}"),
        &Opts::new(),
    )
    .unwrap();
    assert_eq!(pow.confidence, Confidence::Proved);
    assert_eq!(
        pow.answer,
        Answer::Expr(canon(&expr("{\\e^(-frac({1},{6}))}")).unwrap())
    );
    assert!(verify(&pow).passed());

    let inf = solve(
        &expr("{lim_left({x},{\\infty},{x-x^2*ln({frac({1},{x})+1})})}"),
        &Opts::new(),
    )
    .unwrap();
    assert_eq!(inf.confidence, Confidence::Proved);
    assert_eq!(inf.answer, Answer::Expr(Expr::rat(1, 2)));
    assert!(verify(&inf).passed());
}
