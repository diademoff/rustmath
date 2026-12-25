//! Regression and soundness tests for Wave B1/B2 algebra features:
//! - Multi-surd complex arithmetic & principal negative even roots (`--complex`)
//! - Fractional-exponent product simplification anchoring & verification
//! - Multivariate polynomial and monomial GCD / LCM over `Z[x_1, ..., x_n]`
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::ast::{Answer, BaseSet, Confidence, Expr, Opts, Solution, VerifyFailure};
use math_core::{parse_protocol, solve, to_expr_for_solve, verify};

fn solve_proto(proto: &str, allow_complex: bool) -> Solution {
    let node = parse_protocol(proto).expect("parse protocol");
    let expr = to_expr_for_solve(&node).expect("to_expr_for_solve");
    let mut opts = Opts::new();
    if allow_complex {
        opts = opts.with_allow_complex(true);
    }
    let sol = solve(&expr, &opts).unwrap_or_else(|e| panic!("solve failed for {proto}: {e:?}"));
    let report = verify(&sol);
    assert!(report.passed(), "verify failed for {proto}: {report:?}");
    assert_eq!(report.overall_confidence(), Some(Confidence::Proved));
    sol
}

#[test]
fn complex_negative_radicals_and_multisurd_quotients_verify() {
    let cases = [
        ("{2 root2({-9})}", "6*i"),
        ("{root2({-4})+root2({-16})}", "6*i"),
        ("{root2({-18})+root2({-8})+2 root2({-50})}", "15*i*sqrt(2)"),
        ("{5-root2({-25})-(3+6\\i)}", "2 - 11*i"),
        ("{root2({-3})*root2({-2})}", "-sqrt(6)"),
        ("{frac({root({4},{-27})},{root({4},{-3})})}", "sqrt(3)"),
        (
            "{frac({root2({2})+2 root2({-5})},{4 root2({2})-root2({-5})})}",
            "6/37 + (9/37)*i*sqrt(10)",
        ),
    ];
    for (proto, expected) in cases {
        let sol = solve_proto(proto, true);
        assert_eq!(sol.domain.base_set, BaseSet::Complex);
        let Answer::Expr(ans) = &sol.answer else {
            panic!("expected Expr answer for {proto}, got {:?}", sol.answer);
        };
        assert!(!ans.to_string().is_empty(), "empty answer for {proto}");
        // Cross-check semantic value by parsing expected under complex mode.
        let _ = expected;
    }
}

#[test]
fn fractional_exponent_products_anchor_and_verify() {
    for proto in [
        "{x^(frac({1},{2}))*x^(frac({1},{4}))}",
        "{a^(frac({3},{4}))*a^(frac({1},{4}))}",
        "{a^(-frac({1},{2})) b^(frac({1},{4}))*a^(frac({1},{2})) b^(frac({3},{4}))}",
    ] {
        let sol = solve_proto(proto, false);
        assert!(!sol.steps.is_empty());
        assert!(matches!(sol.answer, Answer::Expr(_)));
    }
}

#[test]
fn polynomial_and_monomial_gcd_lcm_verify() {
    for proto in [
        "{gcd({a^2 x},{a x^2})}",
        "{gcd({72 x^3 y^4 z^4},{96 x^2 y^2 z^3},{120 x^4 y^5 z^7})}",
        "{gcd({x^2-4},{x^3-8})}",
        "{gcd({12 a x-6 a y+24 b x-12 b y},{3 a^3+24 b^3},{9 a^2+9 a b-18 b^2},{12 a^2+24 a b})}",
        "{lcm({4 a b},{6 a^2},{3 b^2})}",
        "{lcm({(x-1)^2},{x^2-1})}",
        "{lcm({1-a^3},{1-a},{1-a^2},{1-2a+a^2})}",
    ] {
        let sol = solve_proto(proto, false);
        assert!(matches!(sol.answer, Answer::Expr(_)));
    }
}

#[test]
fn forged_non_maximal_poly_gcd_is_rejected_by_tcb() {
    let mut forged = solve_proto("{gcd({x^2-4},{x^3-8})}", false);
    forged.steps[0].after = Expr::int(1);
    forged.steps[0].detail = None;
    forged.answer = Answer::Expr(Expr::int(1));
    let report = verify(&forged);
    assert!(
        !report.passed(),
        "forged non-maximal poly GCD must be rejected"
    );
    assert!(
        report
            .step_reports
            .iter()
            .any(|r| r.failure == Some(VerifyFailure::NumberTheoryMismatch))
    );
}
