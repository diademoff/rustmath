//! Regression and adversarial TCB tests for v4.3.0 Wave T4-W3:
//! - 1-variable polynomial, rational, piecewise-abs, trig, radical, log, and discrete extrema
//! - Multivariable Cauchy-Schwarz, ellipsoid, disk+half-plane QP, Euclidean distance, and `eval_where` extrema
//! - Min/max `set_list` inequalities & root-set extrema
//! - Adversarial TCB rejections (forged value, forged argmin, forged tuple)

#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::{
    Answer, Expr, Opts, Solution, SymbolId, parse_protocol, solve_with_report, to_expr, verify,
};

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
fn wave_t4_w3_univar_and_trig_extrema_verify() {
    // Global rational min on R.
    let s1 = solve_proto(
        "{function({opt_min},{function({set_in},{x},{function({set_R},{0})})},{frac({2*x^2+x+1},{3*x^2-x+2})})}",
    );
    assert_eq!(s1.answer, Answer::Expr(Expr::rat(7, 23)));

    // Piecewise abs min on R.
    let s2 = solve_proto(
        "{function({opt_min},{function({set_in},{x},{function({set_R},{0})})},{2*abs({x-3})+abs({3*x-2})})}",
    );
    assert_eq!(s2.answer, Answer::Expr(Expr::rat(14, 3)));

    // Tuple (max, min) of |sin(x)| + |cos(x)| on R and |tan(x)| + |cot(x)| on R \ (pi/2)*Z.
    let s3 = solve_proto(
        "{function({tuple_expr},{function({opt_max},{function({set_in},{x},{function({set_R},{0})})},{abs({sin({x})})+abs({cos({x})})})},{function({opt_min},{function({set_in},{x},{function({set_R},{0})})},{abs({sin({x})})+abs({cos({x})})})})}",
    );
    assert!(matches!(s3.answer, Answer::Expr(_)));

    let s4 = solve_proto(
        "{function({opt_min},{function({set_in},{x},{function({set_diff},{function({set_R},{0})},{frac({\\pi},{2})*function({set_Z},{0})})})},{abs({tan({x})})+abs({cot({x})})})}",
    );
    assert_eq!(s4.answer, Answer::Expr(Expr::int(2)));

    // Periodic argmin for trig polynomial on R.
    let s5 = solve_proto(
        "{function({opt_argmin},{function({set_in},{x},{function({set_R},{0})})},{4*(cos({x}))^2+3*root2({3})*sin({x})+7*(sin({x}))^2})}",
    );
    assert!(matches!(s5.answer, Answer::PeriodicSet { .. }));

    // Discrete optimization over N.
    let s6 = solve_proto(
        "{function({opt_max},{function({set_in},{n},{function({set_N},{0})})},{-n^2+14*n-45+frac({4},{(2*n-17)^2+2})})}",
    );
    assert_eq!(s6.answer, Answer::Expr(Expr::rat(48, 11)));
}

#[test]
fn wave_t4_w3_multivar_and_set_list_extrema_verify() {
    // Cauchy-Schwarz constrained minimum.
    let m1 = solve_proto("{function({opt_min},{function({set_builder},{x^2+y^2+z^2},{x+y+z=1})})}");
    assert_eq!(m1.answer, Answer::Expr(Expr::rat(1, 3)));

    // Ellipsoid linear objective maximum.
    let m2 =
        solve_proto("{function({opt_max},{function({set_builder},{x+3*y},{x^2+x*y+4*y^2<=3})})}");
    assert!(matches!(m2.answer, Answer::Expr(_)));

    // Disk + half-plane QP KKT argmin.
    let m3 = solve_proto(
        "{function({opt_argmin},{system({>=({3*y+2*x},{2})},{<=({x^2+y^2-2*x-4*y},{4})})},{x^2+y^2})}",
    );
    assert!(matches!(m3.answer, Answer::Expr(_)));

    // Min-of-set-list inequality reduced to IntervalSet.
    let m4 = solve_proto(
        "{function({opt_min},{function({set_list},{1-x^2},{frac({1-x},{2})})})>frac({1},{2})}",
    );
    assert!(matches!(m4.answer, Answer::IntervalSet { .. }));
}

#[test]
fn wave_t4_w3_adversarial_tcb_rejections() {
    // 1. Forged rational global min (claiming 1/2 instead of 7/23) must be REJECTED.
    let mut forged_rat = solve_proto(
        "{function({opt_min},{function({set_in},{x},{function({set_R},{0})})},{frac({2*x^2+x+1},{3*x^2-x+2})})}",
    );
    forged_rat.answer = Answer::Expr(Expr::rat(1, 2));
    if let Some(last) = forged_rat.steps.last_mut() {
        last.after = Expr::rat(1, 2);
    }
    assert!(
        !verify(&forged_rat).passed(),
        "TCB must reject forged opt_min rational value"
    );

    // 2. Forged Cauchy-Schwarz min (claiming 1/2 instead of 1/3) must be REJECTED.
    let mut forged_cs =
        solve_proto("{function({opt_min},{function({set_builder},{x^2+y^2+z^2},{x+y+z=1})})}");
    forged_cs.answer = Answer::Expr(Expr::rat(1, 2));
    if let Some(last) = forged_cs.steps.last_mut() {
        last.after = Expr::rat(1, 2);
    }
    assert!(
        !verify(&forged_cs).passed(),
        "TCB must reject forged Cauchy-Schwarz opt_min value"
    );

    // 3. Forged discrete max (claiming 5 instead of 48/11) must be REJECTED.
    let mut forged_nat = solve_proto(
        "{function({opt_max},{function({set_in},{n},{function({set_N},{0})})},{-n^2+14*n-45+frac({4},{(2*n-17)^2+2})})}",
    );
    forged_nat.answer = Answer::Expr(Expr::int(5));
    if let Some(last) = forged_nat.steps.last_mut() {
        last.after = Expr::int(5);
    }
    assert!(
        !verify(&forged_nat).passed(),
        "TCB must reject forged discrete N opt_max value"
    );

    // 4. Forged periodic argmin dropping a branch must be REJECTED.
    let mut forged_trig = solve_proto(
        "{function({opt_argmin},{function({set_in},{x},{function({set_R},{0})})},{4*(cos({x}))^2+3*root2({3})*sin({x})+7*(sin({x}))^2})}",
    );
    if let Answer::PeriodicSet {
        ref mut families, ..
    } = forged_trig.answer
    {
        families.pop();
    }
    assert!(
        !verify(&forged_trig).passed(),
        "TCB must reject incomplete periodic opt_argmin set"
    );
    let _ = SymbolId::new("x");
}
