//! Regression and adversarial TCB tests for v4.3.0 Wave T2:
//! - Factored rational variable-base log/exp & even-power log inequalities
//! - Single-atom log substitution & even-power symmetry soundness
//! - Generalized outer-log unwrap & log-quotient/sqrt sign rationalization
//! - Competition log equations (variable-base lift, sqrt-base cancel, cross-exp-log, log-atom)
//! - Piecewise-linear/quadratic/nested/rational abs equations returning intervals
//! - Extended exponential inequalities & equations (rational, homogeneous, conjugate, factorable)
//! - Extended radical inequalities & equations (pair-const, factorable, 4th-root, cube-root)

#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::{
    Answer, Bound, Expr, Interval, Opts, Solution, SymbolId, parse_protocol, solve_with_report,
    to_expr, verify,
};

fn solve_proto(proto: &str, var: &str) -> Solution {
    let raw = parse_protocol(proto).expect("parse protocol");
    let expr = to_expr(&raw).expect("to_expr");
    let opts = Opts::default().with_target_var(SymbolId::new(var));
    let (sol, report) = solve_with_report(&expr, &opts).expect("solve_with_report");
    assert!(
        report.passed(),
        "verification failed for {proto}: {report:?}"
    );
    sol
}

#[test]
fn wave_t2_log_inequalities_verify() {
    // Variable-base rational & nested log inequalities.
    let s1 = solve_proto("{log({log({root2({6-x})},{x})},{frac({x},{6})})>0}", "x");
    assert!(matches!(s1.answer, Answer::IntervalSet { .. }));

    let s2 = solve_proto("{abs({x-3})^(2*x^2-7*x)>1}", "x");
    match &s2.answer {
        Answer::IntervalSet { intervals, .. } => assert_eq!(intervals.len(), 4),
        other => panic!("expected 4 intervals, got {other:?}"),
    }

    // Even-power single-atom log inequality must preserve negative x branch.
    let s3 = solve_proto("{root2({7-log({x^2},{2})})+log({x^4},{2})>4}", "x");
    match &s3.answer {
        Answer::IntervalSet { intervals, .. } => assert_eq!(intervals.len(), 2),
        other => panic!("expected symmetric 2 intervals, got {other:?}"),
    }

    // Surd base outer-log unwrap cancelling 4*sqrt(3).
    let s4 = solve_proto(
        "{log({x^2+4*x+11-4*root2({3})},{root2({6})-root2({2})})<2}",
        "x",
    );
    assert!(matches!(s4.answer, Answer::IntervalSet { .. }));

    // Log quotient against non-zero constant & nested outer-log unwrap.
    let s5 = solve_proto(
        "{frac({log({1-frac({3},{2})*x},{3})},{log({2*x},{9})})>=1}",
        "x",
    );
    assert!(matches!(s5.answer, Answer::IntervalSet { .. }));
    let s6 = solve_proto("{log({log({x-2},{3})},{0.5})>=1}", "x");
    assert!(matches!(s6.answer, Answer::IntervalSet { .. }));

    // GCD-cancelled linear log diff + quadratic in log_3(x).
    let s7 = solve_proto(
        "{log({2*x^2-x},{3})-1<=log({6*x-3},{3})-(log({x},{3}))^2}",
        "x",
    );
    assert!(matches!(s7.answer, Answer::IntervalSet { .. }));
}

#[test]
fn wave_t2_log_and_exp_equations_verify() {
    // Variable-base log lift & sqrt-base cancellation.
    let l1 = solve_proto("{log({2*x^2-8*x+6},{2*x+2})=2}", "x");
    match &l1.answer {
        Answer::RootSet { roots, .. } => assert_eq!(roots.len(), 1),
        other => panic!("expected 1 valid root, got {other:?}"),
    }
    let l2 = solve_proto("{x^(log({2*x},{root2({x})}))=4}", "x");
    assert!(matches!(l2.answer, Answer::NoSolution { .. }));

    // Log atom with shifted exponential argument & radical log equation.
    let l3 = solve_proto("{log({3^x-1},{3})*log({3^(x+1)-3},{3})=6}", "x");
    match &l3.answer {
        Answer::RootSet { roots, .. } => assert_eq!(roots.len(), 2),
        other => panic!("expected 2 log roots, got {other:?}"),
    }
    let l4 = solve_proto("{root2({1+log({x},{2})})+root2({4*log({x},{4})-2})=4}", "x");
    match &l4.answer {
        Answer::RootSet { roots, .. } => assert_eq!(roots.len(), 1),
        other => panic!("expected root 8, got {other:?}"),
    }

    // Homogeneous multi-base, conjugate radical base, and factorable mixed exp equations.
    let e1 = solve_proto("{3*4^x-7*10^x+2*25^x=0}", "x");
    match &e1.answer {
        Answer::RootSet { roots, .. } => assert_eq!(roots.len(), 2),
        other => panic!("expected 2 roots, got {other:?}"),
    }
    let e2 = solve_proto(
        "{(root2({2-root2({3})}))^x+(root2({2+root2({3})}))^x=4}",
        "x",
    );
    match &e2.answer {
        Answer::RootSet { roots, .. } => assert_eq!(roots.len(), 2),
        other => panic!("expected roots ±2, got {other:?}"),
    }
    let e3 = solve_proto("{x^2*3^(x-2)+3^(root2({x})+2)=3^x+x^2*3^(root2({x}))}", "x");
    match &e3.answer {
        Answer::RootSet { roots, .. } => assert_eq!(roots.len(), 2),
        other => panic!("expected roots 3, 4, got {other:?}"),
    }
}

#[test]
fn wave_t2_abs_exp_and_radical_ineqs_verify() {
    // Abs equations returning interval sets (quadratic, nested, rational, split-cases).
    let a1 = solve_proto("{abs({x^2-4})+abs({9-x^2})=5}", "x");
    match &a1.answer {
        Answer::IntervalSet { intervals, .. } => assert_eq!(intervals.len(), 2),
        other => panic!("expected 2 intervals, got {other:?}"),
    }
    let a2 = solve_proto("{abs({abs({2*x-1})-5})+x=abs({6-x})}", "x");
    assert!(matches!(a2.answer, Answer::IntervalSet { .. }));
    let a3 = solve_proto("{abs({2*x-15})=22-abs({2*x+7})}", "x");
    assert!(matches!(a3.answer, Answer::IntervalSet { .. }));

    // Extended exponential inequalities (symbolic log endpoint, mixed bases, factorable).
    let x1 = solve_proto("{frac({1},{2^x-1})>frac({1},{1-2^(x-1)})}", "x");
    assert!(matches!(x1.answer, Answer::IntervalSet { .. }));
    let x2 = solve_proto("{frac({3^(x-1)},{2^x-1})<0}", "x");
    assert!(matches!(x2.answer, Answer::IntervalSet { .. }));
    let x3 = solve_proto("{2^(x+3)-x^3*2^x<=16-2*x^3}", "x");
    assert!(matches!(x3.answer, Answer::IntervalSet { .. }));

    // Extended radical inequalities & fourth-root equation.
    let r1 = solve_proto("{root2({1-3*x})-root2({5+x})>1}", "x");
    assert!(matches!(r1.answer, Answer::IntervalSet { .. }));
    let r2 = solve_proto("{8+6*abs({3-root2({x+5})})>x}", "x");
    assert!(matches!(r2.answer, Answer::IntervalSet { .. }));
    let r3 = solve_proto("{root({4},{17+x})+root({4},{17-x})=2}", "x");
    assert!(matches!(r3.answer, Answer::NoSolution { .. }));
}

#[test]
fn wave_t2_adversarial_tcb_rejections() {
    // 1. Dropping the negative branch of sqrt(7 - log_2(x^2)) + log_2(x^4) > 4 must fail TCB.
    let mut bad_even = solve_proto("{root2({7-log({x^2},{2})})+log({x^4},{2})>4}", "x");
    if let Answer::IntervalSet { intervals, .. } = &mut bad_even.answer {
        intervals.remove(0);
    }
    assert!(!verify(&bad_even).passed());

    // 2. Forging a bogus root on 3*4^x - 7*10^x + 2*25^x = 0 must fail TCB.
    let mut bad_exp = solve_proto("{3*4^x-7*10^x+2*25^x=0}", "x");
    bad_exp.answer = Answer::NoSolution {
        base_set: math_core::BaseSet::Real,
    };
    assert!(!verify(&bad_exp).passed());

    // 3. Tampering abs equation interval [1/2, 3] to [0, 4] must fail TCB.
    let mut bad_abs = solve_proto("{abs({abs({2*x-1})-5})+x=abs({6-x})}", "x");
    bad_abs.answer = Answer::IntervalSet {
        var: SymbolId::new("x"),
        intervals: vec![
            Interval::new(Bound::closed(Expr::int(0)), Bound::closed(Expr::int(4))).unwrap(),
        ],
    };
    assert!(!verify(&bad_abs).passed());

    // 4. Tampering outer-log interval (-3, -1) to (-4, 0) must fail TCB.
    let mut bad_olog = solve_proto(
        "{log({x^2+4*x+11-4*root2({3})},{root2({6})-root2({2})})<2}",
        "x",
    );
    bad_olog.answer = Answer::IntervalSet {
        var: SymbolId::new("x"),
        intervals: vec![
            Interval::new(Bound::open(Expr::int(-4)), Bound::open(Expr::int(0))).unwrap(),
        ],
    };
    assert!(!verify(&bad_olog).passed());
}
