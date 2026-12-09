//! End-to-end school number theory, percentages and nested radicals.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::ast::{Answer, Confidence, Expr, Opts};
use math_core::{canon, parse_protocol, solve, to_expr, verify};

fn expr(input: &str) -> Expr {
    to_expr(&parse_protocol(input).unwrap()).unwrap()
}

fn canonical(input: &str) -> Expr {
    canon(&expr(input)).unwrap()
}

/// Solves, requiring a proved and independently verified result.
fn proved(input: &str) -> Answer {
    let solution = solve(&expr(input), &Opts::default()).unwrap();
    assert!(verify(&solution).passed(), "{input}");
    assert_eq!(solution.confidence, Confidence::Proved, "{input}");
    solution.answer
}

fn answer_expr(answer: &Answer) -> &Expr {
    match answer {
        Answer::Expr(expr) => expr,
        other => panic!("expected an expression answer, got {other:?}"),
    }
}

fn assert_answer(input: &str, expected: &str) {
    let answer = proved(input);
    let actual = canon(answer_expr(&answer)).unwrap();
    let expected = canonical(expected);
    assert_eq!(actual, expected, "{input} => {actual} != {expected}");
}

#[test]
fn percentages_convert_to_fractions() {
    assert_answer("{percent({50})}", "{frac({1},{2})}");
    assert_answer("{percent({25})}", "{frac({1},{4})}");
    assert_answer("{percent({200})}", "{2}");
    let eq = proved("{percent({20})*x+(-3)=-2}");
    assert!(
        matches!(eq, Answer::RootSet { ref roots, .. } if roots.len() == 1 && roots[0].expr == Expr::int(5))
    );
    let eq2 = proved("{percent({25})*x+(-4)=4}");
    assert!(
        matches!(eq2, Answer::RootSet { ref roots, .. } if roots.len() == 1 && roots[0].expr == Expr::int(32))
    );
}

#[test]
fn euclidean_gcd_is_stepwise() {
    assert_answer("{gcd({48},{18})}", "{6}");
    assert_answer("{gcd({1071},{462})}", "{21}");
    assert_answer("{gcd({0},{15})}", "{15}");
}

#[test]
fn lcm_uses_the_gcd() {
    assert_answer("{lcm({4},{6})}", "{12}");
    assert_answer("{lcm({21},{6})}", "{42}");
}

#[test]
fn mod_stays_non_negative() {
    assert_answer("{mod({17},{5})}", "{2}");
    assert_answer("{mod({-7},{3})}", "{2}");
    assert_answer("{mod({20},{5})}", "{0}");
}

#[test]
fn prime_factorization_is_prime_powered() {
    assert_answer("{prime_factor({72})}", "{2^3*3^2}");
    assert_answer("{prime_factor({360})}", "{2^3*3^2*5}");
    assert_answer("{prime_factor({97})}", "{97}");
}

#[test]
fn nested_radicals_denest() {
    assert_answer("{root2({3+2*root2({2})})}", "{root2({2})+1}");
    assert_answer("{root2({7-4*root2({3})})}", "{2-root2({3})}");
}

#[test]
fn binomial_surd_denominators_rationalize() {
    assert_answer("{frac({1},{root2({2})+1})}", "{root2({2})-1}");
    assert_answer("{frac({2},{root2({8})-root2({2})})}", "{root2({2})}");
}

#[test]
fn symbolic_number_theory_is_out_of_scope() {
    for input in ["{prime_factor({t^2-49})}", "{gcd({x},{6})}"] {
        let err = solve(&expr(input), &Opts::default()).unwrap_err();
        assert!(
            matches!(err, math_core::ast::Unsupported::OutOfScope(_)),
            "{input} returned {err:?}"
        );
    }
}
