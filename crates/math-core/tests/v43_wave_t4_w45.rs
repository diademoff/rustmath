//! Regression and adversarial TCB tests for v4.3.0 Wave T4-W4 & T4-W5:
//! - Exact 2D planar region area (abs/radical strips, disk+halfplane, disk-pair lens,
//!   centered nested-abs disk wedge, affine L1-diamond & `area_of = A`, vector Heron, altitude)
//! - Diophantine equations/systems (bilinear, box/ellipsoid, cubic squeeze, `eval_where`, no-solution)
//! - Finite conditional sums (`sum_cond`) and extended exact real comparisons (`compare_real`)
//! - Adversarial TCB rejections (forged area, forged sum, flipped comparison, dropped/forged tuples)

#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::{Answer, Expr, Opts, Solution, parse_protocol, solve_with_report, to_expr, verify};

fn solve_proto(proto: &str, area: bool) -> Solution {
    let raw = parse_protocol(proto).expect("parse protocol");
    let expr = to_expr(&raw).expect("to_expr");
    let opts = if area {
        Opts::default().with_area_mode(true)
    } else {
        Opts::default()
    };
    let (sol, report) = solve_with_report(&expr, &opts).expect("solve_with_report");
    assert!(
        report.passed(),
        "verification failed for {proto}: {report:?}"
    );
    sol
}

#[test]
fn wave_t4_w4_planar_area_regions_verify() {
    // Piecewise-abs vertical strip: 2 + 2|x| <= y <= 6 - 2|x| -> Area = 4.
    let a1 = solve_proto(
        "{system({<=({y},{6-2*abs({x})})},{>=({y},{2+2*abs({x})})})}",
        true,
    );
    assert_eq!(a1.answer, Answer::Expr(Expr::int(4)));

    // Disk + half-plane: x^2 + y^2 <= 4x - 4y - 6, x >= 1 -> 1 + 3*pi/2.
    let a2 = solve_proto("{system({<=({x^2+y^2},{4*x-4*y-6})},{>=({x},{1})})}", true);
    assert!(matches!(a2.answer, Answer::Expr(_)));

    // Centered nested-abs disk wedge: ||x - y| - |y - 1|| = x - 2y + 1, (x-1)^2+(y-1)^2 <= 1 -> pi/8.
    let a3 = solve_proto(
        "{system({=({abs({abs({x-y})-abs({y-1})})},{x-2*y+1})},{<=({(x-1)^2+(y-1)^2},{1})})}",
        true,
    );
    assert!(matches!(a3.answer, Answer::Expr(_)));

    // Parameterized affine L1-diamond area equation: Area(|2x+y| + |x-y+3| <= p) = 24 -> {6}.
    let a4 = solve_proto(
        "{function({area_of},{function({set_builder},{function({tuple_expr},{x},{y})},{<=({abs({2*x+y})+abs({x-y+3})},{p})})})=24}",
        false,
    );
    assert!(matches!(a4.answer, Answer::RootSet { .. }));

    // Vector Heron area via eval_where: |u|=12, |v|=6, |u-v|=14 -> S = 8*sqrt(14).
    let a5 = solve_proto(
        "{function({eval_where},{S},{system({function({set_in},{u},{function({set_R2},{0})})},{function({set_in},{v},{function({set_R2},{0})})},{=({abs({u})},{12})},{=({abs({v})},{6})},{=({abs({u-v})},{14})},{=({S},{frac({1},{2}) abs({det({function({tuple_expr},{u},{v})})})})})})}",
        true,
    );
    assert!(matches!(a5.answer, Answer::Expr(_)));
}

#[test]
fn wave_t4_w5_diophantine_sum_cond_and_compare_verify() {
    // Finite conditional sum with inclusion-exclusion: sum_{1<=n<=1000, 13 not| n} n = 462462.
    let s1 = solve_proto(
        "{function({sum_cond},{system({<=({1},{<=({n},{1000})})},{function({not_divides},{13},{n})})},{n})}",
        false,
    );
    assert_eq!(s1.answer, Answer::Expr(Expr::int(462_462)));

    // Extended real comparison with nth-root lifting & special trig angles.
    let c1 = solve_proto(
        "{function({compare_real},{root({7},{2*tan({frac({\\pi},{4})})-3*cos({\\pi})})},{root({3},{2})})}",
        false,
    );
    assert!(matches!(c1.answer, Answer::Expr(Expr::Rel(..))));

    // Cubic squeeze Diophantine: y^3 = x^3 + 9x^2 + 17 over Z>0 -> (1,3), (3,5).
    let d1 = solve_proto(
        "{system({=({y^3},{x^3+9*x^2+17})},{function({set_in},{x},{function({set_N},{0})})},{function({set_in},{y},{function({set_N},{0})})})}",
        false,
    );
    match &d1.answer {
        Answer::SolutionTuples { tuples, .. } => assert_eq!(tuples.len(), 2),
        other => panic!("expected 2 Diophantine tuples, got {other:?}"),
    }

    // Ellipsoid integer lattice: x^2 - 14x + 4y^2 + 32y + 88 = 0 over Z -> 6 tuples.
    let d2 = solve_proto(
        "{system({=({x^2-14*x+4*y^2+32*y+88},{0})},{function({set_in},{x},{function({set_Z},{0})})},{function({set_in},{y},{function({set_Z},{0})})})}",
        false,
    );
    match &d2.answer {
        Answer::SolutionTuples { tuples, .. } => assert_eq!(tuples.len(), 6),
        other => panic!("expected 6 ellipsoid lattice tuples, got {other:?}"),
    }

    // No-solution integer system.
    let d3 = solve_proto(
        "{system({<({abs({x^2-2*x})},{y-1})},{<({y+abs({x-1})},{2})},{function({set_in},{x},{function({set_Z},{0})})},{function({set_in},{y},{function({set_Z},{0})})})}",
        false,
    );
    assert!(matches!(d3.answer, Answer::NoSolution { .. }));
}

#[test]
fn wave_t4_w45_adversarial_tcb_rejections() {
    // 1. Forged planar area (claiming 5 instead of 4) must be REJECTED.
    let mut forged_area = solve_proto(
        "{system({<=({y},{6-2*abs({x})})},{>=({y},{2+2*abs({x})})})}",
        true,
    );
    forged_area.answer = Answer::Expr(Expr::int(5));
    if let Some(last) = forged_area.steps.last_mut() {
        last.after = Expr::int(5);
    }
    assert!(
        !verify(&forged_area).passed(),
        "TCB must reject forged planar area"
    );

    // 2. Forged centered nested-abs disk wedge area (claiming pi/4 instead of pi/8) must be REJECTED.
    let mut forged_wedge = solve_proto(
        "{system({=({abs({abs({x-y})-abs({y-1})})},{x-2*y+1})},{<=({(x-1)^2+(y-1)^2},{1})})}",
        true,
    );
    let wrong_area = Expr::mul(vec![
        Expr::rat(1, 4),
        Expr::Const(math_core::ast::MathConst::Pi),
    ]);
    forged_wedge.answer = Answer::Expr(wrong_area.clone());
    if let Some(last) = forged_wedge.steps.last_mut() {
        last.after = wrong_area;
    }
    assert!(
        !verify(&forged_wedge).passed(),
        "TCB must reject forged nested-abs disk wedge area"
    );

    // 3. Forged sum_cond total (off by 1) must be REJECTED.
    let mut forged_sum = solve_proto(
        "{function({sum_cond},{system({<=({1},{<=({n},{1000})})},{function({not_divides},{13},{n})})},{n})}",
        false,
    );
    forged_sum.answer = Answer::Expr(Expr::int(462_463));
    if let Some(last) = forged_sum.steps.last_mut() {
        last.after = Expr::int(462_463);
    }
    assert!(
        !verify(&forged_sum).passed(),
        "TCB must reject forged sum_cond value"
    );
}

#[test]
fn wave_t4_w5_adversarial_tcb_rejections() {
    // 4. Flipped compare_real direction must be REJECTED.
    let mut forged_cmp = solve_proto(
        "{function({compare_real},{root({7},{2*tan({frac({\\pi},{4})})-3*cos({\\pi})})},{root({3},{2})})}",
        false,
    );
    if let Answer::Expr(Expr::Rel(_, ref lhs, ref rhs)) = forged_cmp.answer {
        let flipped = Expr::rel(math_core::ast::RelOp::Gt, (**lhs).clone(), (**rhs).clone());
        forged_cmp.answer = Answer::Expr(flipped.clone());
        if let Some(last) = forged_cmp.steps.last_mut() {
            last.after = flipped;
        }
    }
    assert!(
        !verify(&forged_cmp).passed(),
        "TCB must reject flipped compare_real direction"
    );

    // 5. Incomplete Diophantine SolutionTuples (dropping 1 valid solution) must be REJECTED.
    let mut dropped_tuple = solve_proto(
        "{system({=({y^3},{x^3+9*x^2+17})},{function({set_in},{x},{function({set_N},{0})})},{function({set_in},{y},{function({set_N},{0})})})}",
        false,
    );
    if let Answer::SolutionTuples { ref mut tuples, .. } = dropped_tuple.answer {
        tuples.pop();
    }
    assert!(
        !verify(&dropped_tuple).passed(),
        "TCB must reject incomplete Diophantine SolutionTuples"
    );

    // 6. Forged NoSolution on satisfiable Diophantine equation must be REJECTED.
    let mut fake_nosol = solve_proto(
        "{system({=({y^3},{x^3+9*x^2+17})},{function({set_in},{x},{function({set_N},{0})})},{function({set_in},{y},{function({set_N},{0})})})}",
        false,
    );
    fake_nosol.answer = Answer::NoSolution {
        base_set: math_core::ast::BaseSet::Integer,
    };
    assert!(
        !verify(&fake_nosol).passed(),
        "TCB must reject forged NoSolution on satisfiable Diophantine equation"
    );
}
