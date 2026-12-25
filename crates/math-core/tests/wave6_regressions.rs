//! Wave 6 regression tests for iterated-integral SubProof domains,
//! high-frequency trigonometric equations, and exponential separable ODEs.
#![forbid(unsafe_code)]
#![allow(clippy::expect_used)]

use math_core::ast::{Answer, Confidence, Opts};
use math_core::{parse_protocol, solve_with_report, to_expr_for_solve};

fn solve_proved(proto: &str) -> Answer {
    let node = parse_protocol(proto).expect("parse protocol");
    let expr = to_expr_for_solve(&node).expect("to_expr_for_solve");
    let (sol, rep) = solve_with_report(&expr, &Opts::default()).expect("expected solution");
    assert!(rep.passed(), "verify failed for {proto}: {rep:?}");
    assert_eq!(sol.confidence, Confidence::Proved, "{proto}");
    sol.answer
}

#[test]
fn iterated_integrals_preserve_subproof_domain_contract() {
    for proto in [
        "{integral_def({1},{2},{integral_def({0},{y},{x root2({y^2-x^2})},{x})},{y})}",
        "{integral_def({0},{1},{integral_def({x^2},{x},{root2({frac({y},{x})})},{y})},{x})}",
        "{integral_def({0},{1},{integral_def({y^2},{y},{frac({sin({y})},{y})},{x})},{y})}",
        "{integral_def({0},{2},{integral_def({x},{x*root2({3})},{frac({x},{x^2+y^2})},{y})},{x})}",
        "{integral_def({0},{a},{integral_def({0},{root2({a*x})},{integral_def({a-x},{2*(a-x)},{1},{z})},{y})},{x})}",
        "{integral_def({0},{root2({3})},{integral_def({0},{root2({3-x^2})},{integral_def({frac({x^2+y^2},{3})},{root2({1-x^2-y^2})},{1},{z})},{y})},{x})}",
        "{integral_def({-a},{a},{integral_def({-root2({a^2-x^2})},{root2({a^2-x^2})},{integral_def({frac({h*(x^2+y^2)},{a^2})},{h},{root2({x^2+y^2})},{z})},{y})},{x})}",
    ] {
        let ans = solve_proved(proto);
        assert!(matches!(ans, Answer::Expr(_)), "{proto} -> {ans:?}");
    }
}

#[test]
fn high_frequency_trig_sum_and_exp_separable_ode_prove() {
    let trig = solve_proved("{cos({2x})+cos({6x})+2 (sin({x}))^2=1}");
    assert!(matches!(trig, Answer::PeriodicSet { .. }), "{trig:?}");

    let ode = solve_proved("{derivation_prime({y})=\\e^(x+y)}");
    assert!(matches!(ode, Answer::Ode(_)), "{ode:?}");
}

#[test]
fn leaked_floor_ceiling_and_ellipsis_macros_are_rejected() {
    for proto in [
        "{lim({x},{-\\infty},{frac({lfloor 1},{x}) rfloor})}",
        "{lim({x},{+\\infty},{frac({lfloor 1},{x}) rfloor})}",
        "{lfloor root2({5}) rfloor}",
        "{lceil root2({7}) rceil}",
        "{0.010010001 ldots}",
    ] {
        let node = parse_protocol(proto).expect("parse protocol");
        let expr = to_expr_for_solve(&node).expect("to_expr_for_solve");
        let res = solve_with_report(&expr, &Opts::default());
        assert!(
            matches!(
                res,
                Err(math_core::Unsupported::OutOfScope("unsupported_operator"))
            ),
            "expected OutOfScope for leaked macro {proto}, got {res:?} (free_symbols={:?})",
            expr.free_symbols()
        );
    }
}
