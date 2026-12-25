//! Regression and soundness tests for Wave B3 symbolic-exponent & fractional-exponent algebra.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::ast::{Answer, Confidence, Expr, MethodId, Opts, Solution};
use math_core::{parse_protocol, solve, to_expr_for_solve, verify};

fn solve_proto(proto: &str, method: Option<MethodId>) -> Solution {
    let node = parse_protocol(proto).expect("parse protocol");
    let expr = to_expr_for_solve(&node).expect("to_expr_for_solve");
    let mut opts = Opts::new();
    if let Some(m) = method {
        opts = opts.with_method(m);
    }
    let sol = solve(&expr, &opts).unwrap_or_else(|e| panic!("solve failed for {proto}: {e:?}"));
    let report = verify(&sol);
    assert!(report.passed(), "verify failed for {proto}: {report:?}");
    assert_eq!(report.overall_confidence(), Some(Confidence::Proved));
    sol
}

#[test]
fn symbolic_exponent_like_terms_products_and_quotients_verify() {
    for proto in [
        "{4a^x+5a^x}",
        "{5a^x-6a^(x+1)+8a^(x+2)+a^(x+1)+5a^(x+1)-5a^x}",
        "{(a^m b^n)(-a^2)(-2a b)(-3a^2 x)}",
        "{(a^m+a^n)^2}",
        "{frac({x^(2n)-y^(2n)},{x^n+y^n})}",
        "{frac({a^(x+2)-2a^x+8a^(x-1)-3a^(x-2)},{3a^(x-2)-2a^(x-1)+a^x})}",
        "{frac({a^(m+x)+a^m b^x+a^x b^m+b^(m+x)},{a^x+b^x})}",
        "{frac({a^x-a b^(n-1)-a^(x-1) b+b^n},{a-b})}",
        "{(a^2 b^5 c)^m}",
        "{frac({3m^(-4) n^(-frac({1},{2}))},{8m^(-3) n^(-4)})}",
        "{a^(-4) b^(-frac({1},{2}))}",
    ] {
        let sol = solve_proto(proto, None);
        assert!(matches!(sol.answer, Answer::Expr(_)), "for {proto}");
    }
}

#[test]
fn symbolic_exponent_difference_of_squares_factoring_verifies() {
    for proto in [
        "{a^(2n)-b^(2n)}",
        "{4x^(2n)-frac({1},{9})}",
        "{16x^(6m)-frac({y^(2n)},{49})}",
    ] {
        let sol = solve_proto(proto, Some(MethodId::PolyFactoring));
        assert!(
            matches!(sol.answer, Answer::Expr(Expr::Mul(_))),
            "expected product for {proto}: {:?}",
            sol.answer
        );
    }
}

#[test]
fn forged_symbolic_exponent_step_is_rejected_by_tcb() {
    let mut forged = solve_proto("{4a^x+5a^x}", None);
    forged.steps[0].after = Expr::mul(vec![
        Expr::int(8),
        Expr::pow(Expr::sym("a"), Expr::sym("x")),
    ]);
    forged.steps[0].detail = None;
    forged.answer = Answer::Expr(forged.steps[0].after.clone());
    let report = verify(&forged);
    assert!(
        !report.passed(),
        "forged symbolic-exponent coefficient must be rejected"
    );
}
