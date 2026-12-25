#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::{
    Answer, Bound, Endpoint, Expr, Interval, Opts, SymbolId, parse_protocol, solve,
    solve_with_report, to_expr_for_solve, verify,
};

fn parse_expr(proto: &str) -> Expr {
    let node = parse_protocol(proto).unwrap_or_else(|e| panic!("parse {proto}: {e:?}"));
    to_expr_for_solve(&node).unwrap_or_else(|e| panic!("to_expr {proto}: {e:?}"))
}

fn solve_proto(proto: &str) -> math_core::Solution {
    let expr = parse_expr(proto);
    solve(&expr, &Opts::new()).unwrap_or_else(|e| panic!("solve {proto}: {e:?}"))
}

#[test]
fn exact_nth_root_rational_power_folding() {
    let s1 = solve_proto("{27^(frac({1},{3}))}");
    assert_eq!(s1.answer, Answer::Expr(Expr::int(3)));
    assert!(verify(&s1).passed());

    let s2 = solve_proto("{64^(frac({2},{3}))}");
    assert_eq!(s2.answer, Answer::Expr(Expr::int(16)));
    assert!(verify(&s2).passed());

    let s3 = solve_proto("{(frac({1},{27}))^(-frac({2},{3}))}");
    assert_eq!(s3.answer, Answer::Expr(Expr::int(9)));
    assert!(verify(&s3).passed());

    let s4 = solve_proto("{integral_def({8},{27},{frac({1},{root({3},{x^2})})},{x})}");
    assert_eq!(s4.answer, Answer::Expr(Expr::int(3)));
    assert!(verify(&s4).passed());
}

#[test]
fn quad_surd_coefficient_quadratics() {
    let s1 = solve_proto("{x^2-3*root2({2})*x+4=0}");
    assert!(verify(&s1).passed());
    let Answer::RootSet { roots, .. } = &s1.answer else {
        panic!("expected RootSet, got {:?}", s1.answer);
    };
    assert_eq!(roots.len(), 2);

    let s2 = solve_proto("{x^2+2*(1+root2({8}))*x+8*root2({2})=0}");
    assert!(verify(&s2).passed());
    let Answer::RootSet { roots: r2, .. } = &s2.answer else {
        panic!("expected RootSet, got {:?}", s2.answer);
    };
    assert_eq!(r2.len(), 2);

    let s3 = solve_proto("{x^2+root2({2})*x+5=0}");
    assert!(verify(&s3).passed());
    assert!(matches!(s3.answer, Answer::NoSolution { .. }));
}

#[test]
fn param_ray_and_three_row_systems() {
    let e1 = parse_expr("{system({x<3},{x>a})}");
    let s1 = solve(&e1, &Opts::new().with_target_var(SymbolId::new("a"))).unwrap();
    assert!(verify(&s1).passed());

    let e2 = parse_expr("{system({x>3},{x>a},{x>5})}");
    let s2 = solve(&e2, &Opts::new().with_target_var(SymbolId::new("x"))).unwrap();
    assert!(verify(&s2).passed());
    assert!(matches!(s2.answer, Answer::Conditional { .. }));
}

#[test]
fn union_ineq_solve_and_forgery_rejection() {
    let s1 = solve_proto("{function({union_ineq},{x<3},{x>2})}");
    assert!(verify(&s1).passed());
    let Answer::IntervalSet { intervals, .. } = &s1.answer else {
        panic!("expected IntervalSet, got {:?}", s1.answer);
    };
    assert_eq!(intervals.len(), 1);
    assert!(matches!(intervals[0].lower().endpoint(), Endpoint::NegInf));
    assert!(matches!(intervals[0].upper().endpoint(), Endpoint::PosInf));

    let s2 = solve_proto("{function({union_ineq},{x<=1},{x>5})}");
    assert!(verify(&s2).passed());
    let Answer::IntervalSet {
        intervals: ivs2, ..
    } = &s2.answer
    else {
        panic!("expected IntervalSet, got {:?}", s2.answer);
    };
    assert_eq!(ivs2.len(), 2);

    // Forgery rejection: claiming (1, 5) for x <= 1 OR x > 5 must fail verification.
    let mut forged = s2;
    forged.answer = Answer::IntervalSet {
        var: SymbolId::new("x"),
        intervals: vec![
            Interval::new(Bound::open(Expr::int(1)), Bound::open(Expr::int(5))).unwrap(),
        ],
    };
    assert!(!verify(&forged).passed());
}

#[test]
fn higher_deriv_eval_at_and_no_unverified_echo() {
    let dem = parse_expr(
        "{function({eval_at},{nderivation_diff({x},{4},{frac({x^2+x+1},{x^2-x+1})})},{x},{0})}",
    );
    let (sol, rep) = solve_with_report(&dem, &Opts::new()).unwrap();
    assert!(rep.passed());
    assert_eq!(sol.answer, Answer::Expr(Expr::int(-48)));
    assert!(sol.steps.len() >= 5);

    let sk1 = parse_expr(
        "{function({eval_at},{nderivation_diff({x},{2},{sin({frac({x},{3})})+x ln({x^2})})},{x},{3})}",
    );
    let (_, rep1) = solve_with_report(&sk1, &Opts::new()).unwrap();
    assert!(rep1.passed());

    let sk2 = parse_expr(
        "{function({eval_at},{nderivation_diff({x},{2},{sin({frac({x},{3})})+x ln({x^2})})},{x},{frac({\\pi},{2})})}",
    );
    let (_, rep2) = solve_with_report(&sk2, &Opts::new()).unwrap();
    assert!(rep2.passed());

    let ellipsis = parse_expr(
        "{4-frac({8},{3})+frac({16},{9})-frac({32},{27})+cdots+4 (-frac({2},{3}))^(n-1)+cdots}",
    );
    assert!(matches!(
        solve(&ellipsis, &Opts::new()),
        Err(math_core::Unsupported::NeedsAssumption { .. })
    ));

    let sym_exp = parse_expr(
        "{(frac({a^(2n-1)*b^(3n+2)},{c^(3-n)}))^4*(frac({a^(1-n) b^(2-2n)},{c^(3n+1)}))^3*(frac({1},{b^(2n-1)}))^3*(frac({c^(n+3)},{a^(n-1)}))^5}",
    );
    assert!(matches!(
        solve(&sym_exp, &Opts::new()),
        Err(math_core::Unsupported::NeedsAssumption { .. })
    ));
}
