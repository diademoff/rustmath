//! Regression and adversarial TCB tests for v4.3.0 Wave T5-A3 (`param_v43_trans`):
//! - Part A parametric exponential, logarithmic, trigonometric, and inverse-trig case splits
//!   (including zero-coefficient point branches and coalesced critical-point cells)
//! - Part B parametric transcendental quantifiers and extremum-threshold queries
//! - Adversarial TCB rejections (forged branch answers, forged partition, forged query intervals)

#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::{
    Answer, Bound, Expr, Interval, Opts, Solution, SymbolId, parse_protocol, solve_with_report,
    to_expr, verify,
};

fn solve_proto_var(proto: &str, var: &str) -> Solution {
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

fn solve_proto(proto: &str) -> Solution {
    let raw = parse_protocol(proto).expect("parse protocol");
    let expr = to_expr(&raw).expect("to_expr");
    let (sol, report) = solve_with_report(&expr, &Opts::default()).expect("solve_with_report");
    assert!(
        report.passed(),
        "verification failed for {proto}: {report:?}"
    );
    sol
}

#[test]
fn wave_t5_a3_exp_log_trig_case_splits_verify() {
    // Linear exponential inequality with coalesced a <= 0 branch: a * 2^x <= a^2.
    let s1 = solve_proto_var("{a*2^x<=a^2}", "x");
    assert!(matches!(s1.answer, Answer::Conditional { ref branches } if branches.len() == 2));

    // Quadratic exponential inequality spanning interior crit a = 0 in (-6, 2): 4^x - a*2^x - a + 3 <= 0.
    let s2 = solve_proto_var("{4^x-a*2^x-a+3<=0}", "x");
    assert!(matches!(s2.answer, Answer::Conditional { ref branches } if branches.len() >= 4));

    // Change-of-base log equation with 0-param no-solution branch at a = 1/9.
    let s3 = solve_proto_var("{log({x},{3})+3*log({x},{a})+log({x},{9})=5}", "x");
    assert!(matches!(s3.answer, Answer::Conditional { ref branches } if branches.len() == 2));

    // Quadratic trigonometric equation with zero-coefficient branches at a = 0 and a = -1.
    let s4 = solve_proto_var("{2*cos({2*x})+2*a*sin({x})+a-1=0}", "x");
    assert!(matches!(s4.answer, Answer::Conditional { ref branches } if branches.len() >= 5));

    // Rational exponential equation with pole cancellation at b = 16.
    let s5 = solve_proto_var(
        "{frac({3^x+5},{3^x-3})+frac({3^x-7},{3^x+1})=frac({2*b},{9^x-2*3^x-3})}",
        "x",
    );
    assert!(matches!(s5.answer, Answer::Conditional { ref branches } if branches.len() >= 5));
}

#[test]
fn wave_t5_a3_trans_quantifiers_and_opt_thresholds_verify() {
    // forall x in R: |3*sin^2(x) + 2a*sin(x)*cos(x) + cos^2(x) + a| <= 3 ==> a in [-12/5, 0].
    let q1 = solve_proto(
        "{function({forall_rel},{function({set_in},{x},{function({set_R},{0})})},{abs({3*(sin({x}))^2+2*a*sin({x})*cos({x})+(cos({x}))^2+a})<=3})}",
    );
    assert!(matches!(q1.answer, Answer::IntervalSet { .. }));

    // forall x in R: 1 + log_5(x^2 + 1) >= log_5(a*x^2 + 4x + a) ==> a in (2, 3].
    let q2 = solve_proto(
        "{function({forall_rel},{function({set_in},{x},{function({set_R},{0})})},{1+log({x^2+1},{5})>=log({a*x^2+4*x+a},{5})})}",
    );
    assert!(matches!(q2.answer, Answer::IntervalSet { .. }));

    // min_{x in [-2, 0]}(4^x - 2^(3+x)*a + 7a^2) < 0 ==> a in (1/28, 1).
    let q3 = solve_proto(
        "{function({opt_min},{function({set_in},{x},{function({interval_cc},{-2},{0})})},{4^x-2^(3+x)*a+7*a^2})<0}",
    );
    assert!(matches!(q3.answer, Answer::IntervalSet { .. }));
}

#[test]
fn wave_t5_a3_adversarial_tcb_rejections() {
    // 1. Forged exponential case-split branch interval must be REJECTED.
    let mut forged_exp = solve_proto_var("{a*2^x<=a^2}", "x");
    if let Answer::Conditional { ref mut branches } = forged_exp.answer {
        for b in branches.iter_mut() {
            if let Answer::IntervalSet {
                ref mut intervals, ..
            } = *b.answer
                && intervals[0] != Interval::all_reals()
            {
                intervals[0] =
                    Interval::new(Bound::neg_inf(), Bound::closed(Expr::int(0))).unwrap();
            }
        }
    }
    assert!(
        !verify(&forged_exp).passed(),
        "TCB must reject forged exponential branch endpoint"
    );

    // 2. Dropping a branch from a conditional partition must be REJECTED.
    let mut dropped_branch = solve_proto_var("{a^2*2^x>a}", "x");
    if let Answer::Conditional { ref mut branches } = dropped_branch.answer {
        branches.pop();
    }
    assert!(
        !verify(&dropped_branch).passed(),
        "TCB must reject incomplete parametric transcendental partition"
    );

    // 3. Forged quantifier interval must be REJECTED.
    let mut forged_q = solve_proto(
        "{function({forall_rel},{function({set_in},{x},{function({set_R},{0})})},{1+log({x^2+1},{5})>=log({a*x^2+4*x+a},{5})})}",
    );
    forged_q.answer = Answer::IntervalSet {
        var: SymbolId::new("a"),
        intervals: vec![
            Interval::new(Bound::open(Expr::int(1)), Bound::closed(Expr::int(3))).unwrap(),
        ],
    };
    assert!(
        !verify(&forged_q).passed(),
        "TCB must reject shifted transcendental quantifier interval"
    );

    // 4. Forged log-equation zero-param branch answer (claiming Identity at a = 1/9) must be REJECTED.
    let mut forged_log = solve_proto_var("{log({x},{3})+3*log({x},{a})+log({x},{9})=5}", "x");
    if let Answer::Conditional { ref mut branches } = forged_log.answer {
        for b in branches.iter_mut() {
            if matches!(*b.answer, Answer::NoSolution { .. }) {
                *b.answer = Answer::Identity(b.domain.clone());
            }
        }
    }
    assert!(
        !verify(&forged_log).passed(),
        "TCB must reject forged identity on change-of-base no-solution branch"
    );
}
