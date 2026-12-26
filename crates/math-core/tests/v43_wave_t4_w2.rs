//! Regression and adversarial TCB tests for v4.3.0 Wave T4-W2:
//! - `eval_where` algebraic homogeneous, linear-ratio RREF, Vieta symmetric, log change-of-base,
//!   trig quadrant/multiple-angle/half-angle + `compare_real`
//! - Embedded `derivation_diff` expansion in equations & tangent systems

#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::{
    Answer, Expr, Opts, Solution, SymbolId, parse_protocol, solve_with_report, to_expr, verify,
};

fn solve_proto(proto: &str, var: Option<&str>) -> Solution {
    let raw = parse_protocol(proto).expect("parse protocol");
    let expr = to_expr(&raw).expect("to_expr");
    let opts = match var {
        Some(v) => Opts::default().with_target_var(SymbolId::new(v)),
        None => Opts::default(),
    };
    let (sol, report) = solve_with_report(&expr, &opts).expect("solve_with_report");
    assert!(
        report.passed(),
        "verification failed for {proto}: {report:?}"
    );
    sol
}

#[test]
fn wave_t4_w2_eval_where_algebraic_log_and_trig_verify() {
    // 5-variable underdetermined linear ratio system via exact RREF identity.
    let s1 = solve_proto(
        "{function({eval_where},{frac({S},{4*x-3*y+3*z-11*w-8*t})},{system({=({frac({S},{x-y+2*z+3*w+t})},{1})},{=({frac({S},{x+y+z-w-2*t})},{frac({1},{2})})},{=({frac({S},{-x+2*y-z+2*w+t})},{frac({1},{3})})})})}",
        None,
    );
    assert_eq!(s1.answer, Answer::Expr(Expr::rat(-1, 6)));

    // Homogeneous quadratic ratio with positivity guards.
    let s2 = solve_proto(
        "{function({eval_where},{frac({x+y},{x-y})},{system({>({x},{0})},{>({y},{0})},{=({x^2+x*y-6*y^2},{0})})})}",
        None,
    );
    assert_eq!(s2.answer, Answer::Expr(Expr::int(3)));

    // Vieta symmetric expression with negative-root abs resolution.
    let s3 = solve_proto(
        "{function({eval_where},{frac({1},{a^3})-frac({abs({b})},{b^4})},{system({=({a+b},{-12})},{=({a*b},{2})})})}",
        None,
    );
    assert_eq!(s3.answer, Answer::Expr(Expr::int(-207)));

    // Log change-of-base with quadratic surd value.
    let s4 = solve_proto(
        "{function({eval_where},{log({a^2*b},{b})},{log({b},{a})=7})}",
        None,
    );
    assert_eq!(s4.answer, Answer::Expr(Expr::rat(9, 7)));

    // Trig quadrant + sin(4*alpha) > 0 guard -> tan(2*alpha) = 24/7.
    let s5 = solve_proto(
        "{function({eval_where},{tan({2*α})},{system({=({sin({α})},{frac({4},{5})})},{>({sin({4*α})},{0})})})}",
        None,
    );
    assert_eq!(s5.answer, Answer::Expr(Expr::rat(24, 7)));

    // Trig quadrant half-angle + compare_real inside tuple_expr.
    let s6 = solve_proto(
        "{function({eval_where},{function({tuple_expr},{cos({frac({α},{2})})},{function({compare_real},{abs({cos({frac({α},{2})})})},{frac({2},{7})})})},{system({=({tan({α})},{frac({3},{4})})},{<({\\pi},{α<2*\\pi})})})}",
        None,
    );
    assert!(matches!(s6.answer, Answer::Expr(_)));
}

#[test]
fn wave_t4_w2_embedded_deriv_and_tangent_systems_verify() {
    // Embedded derivative equation yielding periodic parameter solutions.
    let d1 = solve_proto(
        "{function({eval_where},{derivation_diff({x},{cos({7*x})+7*cos({x})})},{x=a})=0}",
        Some("a"),
    );
    assert!(matches!(d1.answer, Answer::PeriodicSet { .. }));

    // Tangent-line system with inline eval_where(derivation_diff(...)).
    let d2 = solve_proto(
        "{system({=({x},{0})},{=({y},{4-1^2+function({eval_where},{derivation_diff({x},{4-x^2})},{x=1})*(x-1)})})}",
        None,
    );
    assert!(matches!(
        d2.answer,
        Answer::SystemSolution { .. } | Answer::SolutionTuples { .. }
    ));
}

#[test]
fn wave_t4_w2_adversarial_tcb_rejections() {
    // 1. Forged RREF ratio evaluation claiming wrong rational value (-1/5 instead of -1/6).
    let mut forged_ratio = solve_proto(
        "{function({eval_where},{frac({S},{4*x-3*y+3*z-11*w-8*t})},{system({=({frac({S},{x-y+2*z+3*w+t})},{1})},{=({frac({S},{x+y+z-w-2*t})},{frac({1},{2})})},{=({frac({S},{-x+2*y-z+2*w+t})},{frac({1},{3})})})})}",
        None,
    );
    forged_ratio.answer = Answer::Expr(Expr::rat(-1, 5));
    if let Some(last) = forged_ratio.steps.last_mut() {
        last.after = Expr::rat(-1, 5);
    }
    assert!(
        !verify(&forged_ratio).passed(),
        "TCB must reject forged linear ratio evaluation"
    );

    // 2. Forged trig quadrant evaluation flipping the sign (-24/7 instead of 24/7).
    let mut forged_trig = solve_proto(
        "{function({eval_where},{tan({2*α})},{system({=({sin({α})},{frac({4},{5})})},{>({sin({4*α})},{0})})})}",
        None,
    );
    forged_trig.answer = Answer::Expr(Expr::rat(-24, 7));
    if let Some(last) = forged_trig.steps.last_mut() {
        last.after = Expr::rat(-24, 7);
    }
    assert!(
        !verify(&forged_trig).passed(),
        "TCB must reject wrong-quadrant trig eval_where value"
    );

    // 3. Forged Vieta evaluation claiming wrong integer (-200 instead of -207).
    let mut forged_vieta = solve_proto(
        "{function({eval_where},{frac({1},{a^3})-frac({abs({b})},{b^4})},{system({=({a+b},{-12})},{=({a*b},{2})})})}",
        None,
    );
    forged_vieta.answer = Answer::Expr(Expr::int(-200));
    if let Some(last) = forged_vieta.steps.last_mut() {
        last.after = Expr::int(-200);
    }
    assert!(
        !verify(&forged_vieta).passed(),
        "TCB must reject forged Vieta eval_where value"
    );
}
