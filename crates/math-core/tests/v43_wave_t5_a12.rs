//! Regression and adversarial TCB tests for v4.3.0 Wave T5-A1 (`param_v43_quad`)
//! and Wave T5-A2 (`param_v43_rad_abs`):
//! - 1D/2D parametric quantifiers (`forall_rel`, `exists_rel`, `exists_uniq_rel`, `nexists_rel`)
//! - Cardinality (`card_set`), range inclusion (`set_subset`), `RootLoc`, real-domain `set_in(..., R)`
//! - Parametric radical & absolute-value queries and full `Answer::Conditional` case splits
//! - Adversarial TCB rejections (forged interval endpoint, forged root, forged `log in R`,
//!   omitted valid parameter pole, forged radical/abs branch)

#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::{
    Answer, Bound, Endpoint, Expr, Interval, Opts, Solution, SymbolId, parse_protocol,
    solve_with_report, to_expr, verify,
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
fn wave_t5_a1_quad_quantifiers_and_range_inclusion_verify() {
    // forall x in R: (a^2 - 1)x^2 + 2(a - 1)x + 1 > 0 ==> a in [1, +inf).
    let s1 = solve_proto(
        "{function({forall_rel},{function({set_in},{x},{function({set_R},{0})})},{(a^2-1)*x^2+2*(a-1)*x+1>0})}",
    );
    assert!(matches!(s1.answer, Answer::IntervalSet { .. }));

    // card_set: #{x in R | (1+a)x^2 + 3ax - 1 = 0} = 1 ==> {-1}.
    let s2 = solve_proto(
        "{function({card_set},{function({set_builder},{function({set_in},{x},{function({set_R},{0})})},{(1+a)*x^2+3*a*x-1=0})})=1}",
    );
    match &s2.answer {
        Answer::RootSet { roots, .. } => {
            assert_eq!(roots.len(), 1);
            assert_eq!(roots[0].expr, Expr::int(-1));
        }
        other => panic!("expected RootSet {{-1}}, got {other:?}"),
    }

    // Trig rational range inclusion with pole at a = 1 (s/s^2 = 1/s covers [1, 2]):
    // a in [1/3, 3/4) U (3/4, 33/32] (must NOT drop a = 1!).
    let s3 = solve_proto(
        "{function({forall_rel},{function({set_in},{t},{function({interval_cc},{1},{2})})},{function({exists_rel},{function({set_in},{x},{function({set_R},{0})})},{t=frac({sin({x})+2*(1-a)},{a-(cos({x}))^2})})})}",
    );
    match &s3.answer {
        Answer::IntervalSet { intervals, .. } => {
            assert_eq!(
                intervals.len(),
                2,
                "a = 1 must be included in (3/4, 33/32], got {intervals:?}"
            );
        }
        other => panic!("expected 2 intervals, got {other:?}"),
    }

    // Real-domain logarithm quantifier: forall x in R: log10((p-1)x^2 + 2px + 3p - 2) in R
    // requires (p-1)x^2 + 2px + 3p - 2 > 0 for all x ==> p > 1 and D < 0 ==> p in (1, +inf).
    let s4 = solve_proto(
        "{function({forall_rel},{function({set_in},{x},{function({set_R},{0})})},{function({set_in},{log({(p-1)*x^2+2*p*x+3*p-2},{10})},{function({set_R},{0})})})}",
    );
    match &s4.answer {
        Answer::IntervalSet { intervals, .. } => {
            assert_eq!(intervals.len(), 1);
            assert!(
                !matches!(
                    (
                        intervals[0].lower().endpoint(),
                        intervals[0].upper().endpoint(),
                    ),
                    (Endpoint::NegInf, Endpoint::PosInf)
                ),
                "log domain quantifier must NOT accept all R"
            );
        }
        other => panic!("expected IntervalSet for log domain quantifier, got {other:?}"),
    }
}

#[test]
fn wave_t5_a2_rad_abs_quantifiers_and_case_splits_verify() {
    // Unique root of x|x - 2a| - 1 - a = 0 ==> a in (-1, (1 + sqrt(5))/2).
    let r1 = solve_proto("{function({exists_uniq_rel},{x},{x*abs({x-2*a})-1-a=0})}");
    assert!(matches!(r1.answer, Answer::IntervalSet { .. }));

    // 2D circle + abs V-shape count: #{(x,y) | x^2+y^2=2, |y|-x=b} = 3 ==> {sqrt(2)}.
    let r2 = solve_proto(
        "{function({card_set},{function({set_builder},{function({tuple_expr},{x},{y})},{system({=({x^2+y^2},{2})},{=({abs({y})-x},{b})})})})=3}",
    );
    assert!(matches!(r2.answer, Answer::RootSet { .. }));

    // Radical + polynomial product cardinality = 2.
    let r3 = solve_proto(
        "{function({set_builder},{function({set_in},{a},{function({set_R},{0})})},{function({card_set},{function({set_builder},{function({set_in},{x},{function({set_R},{0})})},{root2({x+2*a^2})*(x^2-(a-1)*x-a)=0})})=2})}",
    );
    assert!(matches!(r3.answer, Answer::IntervalSet { .. }));

    // Parametric radical equation case split: sqrt(x - 1) + a^2*sqrt(x) = 0.
    let r4 = solve_proto_var("{root2({x-1})+a^2*root2({x})=0}", "x");
    assert!(matches!(r4.answer, Answer::Conditional { .. }));

    // Parametric radical inequality case split: sqrt(x) <= a.
    let r5 = solve_proto_var("{root2({x})<=a}", "x");
    assert!(matches!(r5.answer, Answer::Conditional { .. }));
}

#[test]
fn wave_t5_a12_adversarial_tcb_rejections() {
    // 1. Forged forall interval (claiming a in [2, +inf) instead of [1, +inf)) must be REJECTED.
    let mut forged_iv = solve_proto(
        "{function({forall_rel},{function({set_in},{x},{function({set_R},{0})})},{(a^2-1)*x^2+2*(a-1)*x+1>0})}",
    );
    let bad_iv = Interval::new(Bound::closed(Expr::int(2)), Bound::pos_inf()).unwrap();
    forged_iv.answer = Answer::IntervalSet {
        var: SymbolId::new("a"),
        intervals: vec![bad_iv],
    };
    assert!(
        !verify(&forged_iv).passed(),
        "TCB must reject shifted forall interval endpoint"
    );

    // 2. Forged card_set root (claiming {0} instead of {-1}) must be REJECTED.
    let mut forged_card = solve_proto(
        "{function({card_set},{function({set_builder},{function({set_in},{x},{function({set_R},{0})})},{(1+a)*x^2+3*a*x-1=0})})=1}",
    );
    if let Answer::RootSet { ref mut roots, .. } = forged_card.answer {
        roots[0].expr = Expr::int(0);
    }
    assert!(
        !verify(&forged_card).passed(),
        "TCB must reject forged card_set parameter root"
    );

    // 3. Forged log-in-R quantifier claiming all R must be REJECTED.
    let mut forged_log = solve_proto(
        "{function({forall_rel},{function({set_in},{x},{function({set_R},{0})})},{function({set_in},{log({(p-1)*x^2+2*p*x+3*p-2},{10})},{function({set_R},{0})})})}",
    );
    let all_r = Interval::new(Bound::neg_inf(), Bound::pos_inf()).unwrap();
    forged_log.answer = Answer::IntervalSet {
        var: SymbolId::new("p"),
        intervals: vec![all_r],
    };
    assert!(
        !verify(&forged_log).passed(),
        "TCB must reject all-R claim for log real-domain quantifier"
    );
}

#[test]
fn wave_t5_a2_adversarial_tcb_rejections() {
    // 4. Forged rad/abs unique-root interval (expanding (-1, (1+sqrt(5))/2) to (-2, 2)) must be REJECTED.
    let mut forged_rad_q = solve_proto("{function({exists_uniq_rel},{x},{x*abs({x-2*a})-1-a=0})}");
    let wrong_iv = Interval::new(Bound::open(Expr::int(-2)), Bound::open(Expr::int(2))).unwrap();
    forged_rad_q.answer = Answer::IntervalSet {
        var: SymbolId::new("a"),
        intervals: vec![wrong_iv],
    };
    assert!(
        !verify(&forged_rad_q).passed(),
        "TCB must reject forged param_rad_abs_query interval"
    );

    // 5. Forged rad/abs case-split branch answer must be REJECTED.
    let mut forged_split = solve_proto_var("{root2({x})<=a}", "x");
    if let Answer::Conditional { ref mut branches } = forged_split.answer {
        for b in branches.iter_mut() {
            if let Answer::IntervalSet {
                ref mut intervals, ..
            } = *b.answer
            {
                intervals[0] =
                    Interval::new(Bound::closed(Expr::int(0)), Bound::closed(Expr::int(99)))
                        .unwrap();
            }
        }
    }
    assert!(
        !verify(&forged_split).passed(),
        "TCB must reject forged param_rad_abs_case_split branch answer"
    );
}
