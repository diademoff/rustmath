//! Regression and adversarial TCB tests for v4.3.0 Wave T3-W4:
//! - Periodic trigonometric inequalities (rational single-atom, convex high-even-power,
//!   variable-base trig-log, radical/abs unit-circle cell decomposition)
//! - Inverse-trig & bounded-box mixed trig/sqrt inequalities
//! - Certified boundedness no-solution & unique-vertex extrema-lock inequalities
//! - Adversarial TCB rejections (flipped endpoint closure, forged no-solution, missing interval)

#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::{
    Answer, BaseSet, Expr, Opts, Solution, SymbolId, parse_protocol, solve_with_report, to_expr,
    verify,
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
fn wave_t3_w4_trig_and_inv_trig_inequalities_verify() {
    // High-even-power convex tan inequality (Layer A Proved).
    let s1 = solve_proto("{4*(1-tan({x}))^2004+(1+tan({x}))^2006>=2^2006}", "x");
    assert!(matches!(s1.answer, Answer::PeriodicIntervalSet { .. }));

    // Unique-vertex lock & certified boundedness contradiction (Layer A Proved).
    let s2 = solve_proto("{(cos({x+1}))^2*log({9-2*x-x^2},{10})>=1}", "x");
    assert!(matches!(s2.answer, Answer::IntervalSet { .. }));
    let s3 = solve_proto(
        "{root({3},{13+3^(3^(1-cos({x})))})<=root2({5*\\e^(-2*x^2)-1})}",
        "x",
    );
    assert!(matches!(
        s3.answer,
        Answer::NoSolution {
            base_set: BaseSet::Real
        }
    ));

    // Exact sqrt(cos(pi/2)) endpoint closure checks:
    // sqrt(sin(x)) + sqrt(cos(x)) > 1 must be strictly OPEN at both 0 and pi/2.
    let s4 = solve_proto("{root2({sin({x})})+root2({cos({x})})>1}", "x");
    match &s4.answer {
        Answer::PeriodicIntervalSet { intervals, .. } => {
            assert_eq!(intervals.len(), 1);
            assert!(!intervals[0].lower_closed, "x=0 gives 1>1 (false)");
            assert!(!intervals[0].upper_closed, "x=pi/2 gives 1>1 (false)");
        }
        other => panic!("expected PeriodicIntervalSet, got {other:?}"),
    }

    // sqrt(sin(x)) > sqrt(-cos(x)) must be CLOSED at pi/2 (1 > 0) and OPEN at 3*pi/4.
    let s5 = solve_proto("{root2({sin({x})})>root2({-cos({x})})}", "x");
    match &s5.answer {
        Answer::PeriodicIntervalSet { intervals, .. } => {
            assert_eq!(intervals.len(), 1);
            assert!(intervals[0].lower_closed, "x=pi/2 gives 1>0 (true)");
            assert!(!intervals[0].upper_closed, "x=3*pi/4 gives equal (false)");
        }
        other => panic!("expected PeriodicIntervalSet, got {other:?}"),
    }

    // Factored inv-trig + log inequality & bounded-box mixed trig-sqrt inequality.
    let s6 = solve_proto(
        "{(asin({x})-frac({\\pi},{6}))*log({x^2+frac({9},{25})},{10})>0}",
        "x",
    );
    assert!(matches!(s6.answer, Answer::IntervalSet { .. }));
    let s7 = solve_proto(
        "{root2({4*x-x^2-3})*(root2({2})*cos({x})-root2({1+cos({2*x})}))>=0}",
        "x",
    );
    assert!(matches!(s7.answer, Answer::IntervalSet { .. }));
}

#[test]
fn wave_t3_w4_adversarial_tcb_rejections() {
    // 1. Flipping strict endpoint pi/2 to closed on sqrt(sin(x))+sqrt(cos(x)) > 1 must be REJECTED.
    let mut forged_ep = solve_proto("{root2({sin({x})})+root2({cos({x})})>1}", "x");
    if let Answer::PeriodicIntervalSet {
        ref mut intervals, ..
    } = forged_ep.answer
    {
        intervals[0].upper_closed = true;
    }
    assert!(
        !verify(&forged_ep).passed(),
        "TCB must reject wrong endpoint closure at x = pi/2"
    );

    // 2. Dropping an interval from a periodic trig inequality must be REJECTED.
    let mut forged_drop = solve_proto("{4*(1-tan({x}))^2004+(1+tan({x}))^2006>=2^2006}", "x");
    if let Answer::PeriodicIntervalSet {
        ref mut intervals, ..
    } = forged_drop.answer
    {
        intervals.pop();
    }
    assert!(
        !verify(&forged_drop).passed(),
        "TCB must reject incomplete PeriodicIntervalSet"
    );

    // 3. Forged NoSolution on a satisfiable inequality must be REJECTED.
    let mut forged_ns = solve_proto(
        "{root({3},{13+3^(3^(1-cos({x})))})<=root2({5*\\e^(-2*x^2)-1})}",
        "x",
    );
    let sat = to_expr(&parse_protocol("{sin({x})>=0}").unwrap()).unwrap();
    forged_ns.problem = sat.clone();
    forged_ns.steps[0].before = sat.clone();
    forged_ns.steps[0].after = sat;
    assert!(
        !verify(&forged_ns).passed(),
        "TCB must reject forged NoSolution on satisfiable trig inequality"
    );

    // 4. Forged IntervalSet replacing [-1, -1] with [-1, 1] on unique-vertex lock must be REJECTED.
    let mut forged_lock = solve_proto("{(cos({x+1}))^2*log({9-2*x-x^2},{10})>=1}", "x");
    if let Answer::IntervalSet {
        ref mut intervals, ..
    } = forged_lock.answer
    {
        intervals[0] = math_core::Interval::new(
            math_core::Bound::closed(Expr::int(-1)),
            math_core::Bound::closed(Expr::int(1)),
        )
        .unwrap();
    }
    assert!(
        !verify(&forged_lock).passed(),
        "TCB must reject widened IntervalSet on unique-vertex lock"
    );
}
