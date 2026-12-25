//! Regression and adversarial TCB tests for v4.3.0 Wave T1a:
//! - Exact piecewise-rational abs critical-point poles & Sturm-certified quadratic factors
//! - Cyclotomic shifted-angle trig coverage & double-angle quarter-pi equations
//! - Reduced-denominator radical completeness & pure-surd exact logarithms
//! - Variable-base log no-solution, nested-mul exp inequalities, parametric abs/quadratic branches
//! - Adversarial TCB rejection of tampered answers

#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::{
    Answer, Bound, Interval, Opts, Solution, SymbolId, parse_protocol, solve_with_report, to_expr,
    verify,
};

fn solve_proto(proto: &str, var: Option<&str>) -> Solution {
    let raw = parse_protocol(proto).expect("parse protocol");
    let expr = to_expr(&raw).expect("to_expr");
    let mut opts = Opts::default();
    if let Some(v) = var {
        opts = opts.with_target_var(SymbolId::new(v));
    }
    let (sol, report) = solve_with_report(&expr, &opts).expect("solve_with_report");
    assert!(
        report.passed(),
        "verification failed for {proto}: {report:?}"
    );
    sol
}

#[test]
fn wave_t1a_abs_and_radical_verifications() {
    // Removable poles x = ±3 must stay excluded in ((x^2-9)/(|x|-3))*(x+4) >= 0.
    let s1 = solve_proto("{frac({x^2-9},{abs({x})-3})*(x+4)>=0}", Some("x"));
    match &s1.answer {
        Answer::IntervalSet { intervals, .. } => assert_eq!(intervals.len(), 3),
        other => panic!("expected 3 intervals excluding ±3, got {other:?}"),
    }

    // Quartic numerator factoring into two irreducible quadratics on x < 0.
    let s2 = solve_proto(
        "{frac({(x^2+3*x+4)^2-2*abs({x^3+3*x^2+4*x})-35*x^2},{2*x^2-5*x-3})>=0}",
        Some("x"),
    );
    assert!(matches!(s2.answer, Answer::IntervalSet { .. }));

    // Piecewise-linear abs equations: impossible surd RHS and ray solution.
    let s3 = solve_proto("{abs({19-x})+3=2*root2({2})}", Some("x"));
    assert!(matches!(s3.answer, Answer::NoSolution { .. }));
    let s4 = solve_proto("{abs({5*x-13})-abs({6-5*x})=7}", Some("x"));
    assert!(matches!(s4.answer, Answer::IntervalSet { .. }));

    // Single-sqrt rational equation with shared denominator pole cancelled.
    let s5 = solve_proto("{root2({1-frac({6},{3-x})})=frac({1},{3-x})}", Some("x"));
    match &s5.answer {
        Answer::RootSet { roots, .. } => assert_eq!(roots.len(), 1),
        other => panic!("expected 1 valid root (-sqrt(10)), got {other:?}"),
    }
}

#[test]
fn wave_t1a_trig_exp_log_and_system_verifications() {
    let t1 = solve_proto(
        "{cos({2*(x+frac({\\pi},{3}))})+4*sin({x+frac({\\pi},{3})})=frac({5},{2})}",
        Some("x"),
    );
    assert!(matches!(t1.answer, Answer::PeriodicSet { .. }));

    let t2 = solve_proto(
        "{2*(cos({x+frac({\\pi},{4})}))^2+3*cos({2*x+frac({\\pi},{2})})=-3}",
        Some("x"),
    );
    assert!(matches!(t2.answer, Answer::PeriodicSet { .. }));

    let e1 = solve_proto(
        "{(frac({1},{3}))^(log({x^2-3*x+1},{frac({1},{4})}))<9}",
        Some("x"),
    );
    assert!(matches!(e1.answer, Answer::IntervalSet { .. }));

    let e2 = solve_proto("{4*9^x-5*3^(x+1)-4>=0}", Some("x"));
    assert!(matches!(e2.answer, Answer::IntervalSet { .. }));

    let e3 = solve_proto(
        "{9^(2*x+0.5)-10*27^(frac({2},{3})*x)>frac({11},{3})}",
        Some("x"),
    );
    assert!(matches!(e3.answer, Answer::IntervalSet { .. }));

    let v1 = solve_proto("{log({x^2+x-6},{x+1})>=4}", Some("x"));
    assert!(matches!(v1.answer, Answer::NoSolution { .. }));

    let sys = solve_proto(
        "{system({=({y^x},{3*y})},{=({2*log({y},{3})+log({3},{y})},{3*x})})}",
        Some("x"),
    );
    match &sys.answer {
        Answer::SolutionTuples { tuples, .. } => assert_eq!(tuples.len(), 2),
        other => panic!("expected 2 solution tuples, got {other:?}"),
    }
}

#[test]
fn wave_t1a_parametric_and_guard_verifications() {
    let p1 = solve_proto("{abs({x+3})>-a^2}", Some("x"));
    assert!(matches!(p1.answer, Answer::Conditional { .. }));

    let p2 = solve_proto("{a*x^2+(a+1)*x+1>0}", Some("x"));
    assert!(matches!(p2.answer, Answer::Conditional { .. }));

    let p3 = solve_proto("{a*x^2-2*a*x+1>0}", Some("x"));
    assert!(matches!(p3.answer, Answer::Conditional { .. }));

    let p4 = solve_proto("{frac({x^2-4*x+3},{x-a})=0}", Some("x"));
    assert!(matches!(p4.answer, Answer::Conditional { .. }));

    let p5 = solve_proto(
        "{frac({x^2-(3*a+1)*x+2*a^2+3*a-2},{x^2-6*x+5})=0}",
        Some("x"),
    );
    assert!(matches!(p5.answer, Answer::Conditional { .. }));

    let c1 = solve_proto(
        "{system({<({2},{log({(x-3)^4},{3})})},{<=({log({(x-3)^4},{3})},{8})})}",
        Some("x"),
    );
    assert!(matches!(c1.answer, Answer::IntervalSet { .. }));

    let c2 = solve_proto("{system({>({x^(3*x+7)},{x^12})},{>({x},{0})})}", Some("x"));
    assert!(matches!(c2.answer, Answer::IntervalSet { .. }));

    let g3 = solve_proto("{gcd({720},{756},{468})}", None);
    assert_eq!(g3.answer, Answer::Expr(math_core::Expr::int(36)));
}

#[test]
fn wave_t1a_adversarial_tcb_rejections() {
    // 1. Tampering ((x^2-9)/(|x|-3))*(x+4) >= 0 to include removable poles ±3 must fail TCB.
    let mut bad_abs = solve_proto("{frac({x^2-9},{abs({x})-3})*(x+4)>=0}", Some("x"));
    bad_abs.answer = Answer::IntervalSet {
        var: SymbolId::new("x"),
        intervals: vec![
            Interval::new(Bound::closed(math_core::Expr::int(-4)), Bound::pos_inf()).unwrap(),
        ],
    };
    assert!(!verify(&bad_abs).passed());

    // 2. Dropping the valid root of sqrt(1 - 6/(3-x)) = 1/(3-x) must fail TCB.
    let mut bad_rad = solve_proto("{root2({1-frac({6},{3-x})})=frac({1},{3-x})}", Some("x"));
    bad_rad.answer = Answer::RootSet {
        roots: Vec::new(),
        completeness: math_core::Completeness::Complete,
    };
    assert!(!verify(&bad_rad).passed());

    // 3. Dropping a family from cos(2(x+pi/3)) + 4*sin(x+pi/3) = 5/2 must fail TCB.
    let mut bad_trig = solve_proto(
        "{cos({2*(x+frac({\\pi},{3}))})+4*sin({x+frac({\\pi},{3})})=frac({5},{2})}",
        Some("x"),
    );
    if let Answer::PeriodicSet { families, .. } = &mut bad_trig.answer {
        families.pop();
    }
    assert!(!verify(&bad_trig).passed());

    // 4. Forging NoSolution for 2*cos^2(x+pi/4) + 3*cos(2x+pi/2) = -3 must fail TCB.
    let mut bad_trig2 = solve_proto(
        "{2*(cos({x+frac({\\pi},{4})}))^2+3*cos({2*x+frac({\\pi},{2})})=-3}",
        Some("x"),
    );
    bad_trig2.answer = Answer::NoSolution {
        base_set: math_core::BaseSet::Real,
    };
    assert!(!verify(&bad_trig2).passed());

    // 5. Dropping a tuple from the transcendental system must fail TCB.
    let mut bad_sys = solve_proto(
        "{system({=({y^x},{3*y})},{=({2*log({y},{3})+log({3},{y})},{3*x})})}",
        Some("x"),
    );
    if let Answer::SolutionTuples { tuples, .. } = &mut bad_sys.answer {
        tuples.pop();
    }
    assert!(!verify(&bad_sys).passed());
}
