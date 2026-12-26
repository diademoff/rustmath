//! Regression and adversarial TCB tests for v4.3.0 Wave T3:
//! - Guarded trigonometric equations (product-radical, radical, abs, rational, log, exp)
//! - Extended trig equations (boundedness, extrema-lock, nested/inverse trig, phase-shift/sum-prod)
//! - 1-variable interval-restricted & side-guarded trig systems
//! - Multivariable trigonometric systems (2- and 3-variable)

#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use std::collections::BTreeMap;

use math_core::{
    Answer, BaseSet, Completeness, Expr, MathConst, Opts, Solution, SymbolId, parse_protocol,
    solve_with_report, to_expr, verify,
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
fn wave_t3_guarded_trig_equations_verify() {
    // Product with radical guard (filtering sin(x + pi/4) >= 0).
    let g1 = solve_proto(
        "{(1+2*cos({x}))*root2({sin({x+frac({\\pi},{4})})})=0}",
        Some("x"),
    );
    assert!(matches!(g1.answer, Answer::PeriodicSet { .. }));

    // Abs / rational pole guard (excluding sin(x) = 0 and cos(x) = 1).
    let g2 = solve_proto(
        "{frac({abs({sin({x})})},{sin({x})})=1-cos({2*x})}",
        Some("x"),
    );
    assert!(matches!(g2.answer, Answer::PeriodicSet { .. }));

    let g3 = solve_proto(
        "{frac({abs({1-cos({x})})},{1-cos({x})})*sin({x})=4*(sin({x}))^2*cos({x})}",
        Some("x"),
    );
    assert!(matches!(g3.answer, Answer::PeriodicSet { .. }));

    // Log-trig & exp-trig equations with intrinsic domain filtering.
    let g4 = solve_proto(
        "{log({3*sin({x})-cos({x})},{2})+log({cos({x})},{2})=0}",
        Some("x"),
    );
    assert!(matches!(g4.answer, Answer::PeriodicSet { .. }));

    let g5 = solve_proto("{4^(sin({x}))+2^(5-2*sin({x}))=18}", Some("x"));
    assert!(matches!(g5.answer, Answer::PeriodicSet { .. }));

    // Radical trig equation filtering sign of RHS.
    let g6 = solve_proto("{root2({1-cos({2*x})})=sin({2*x})}", Some("x"));
    assert!(matches!(g6.answer, Answer::PeriodicSet { .. }));
}

#[test]
fn wave_t3_bounded_inverse_and_phase_trig_verify() {
    // Boundedness / extrema-lock empty-set proofs.
    let b1 = solve_proto("{2*root2({2})*cos({x^8+x^7+1})=3}", Some("x"));
    assert!(matches!(
        b1.answer,
        Answer::NoSolution {
            base_set: BaseSet::Real
        }
    ));

    let b2 = solve_proto("{(sin({x})+root2({3})*cos({x}))*sin({4*x})=2}", Some("x"));
    assert!(matches!(
        b2.answer,
        Answer::NoSolution {
            base_set: BaseSet::Real
        }
    ));

    let b3 = solve_proto("{root2({5+(sin({3*x}))^2})=sin({x})+2*cos({x})}", Some("x"));
    assert!(matches!(
        b3.answer,
        Answer::NoSolution {
            base_set: BaseSet::Real
        }
    ));

    // Nested & inverse-trig equations.
    let n1 = solve_proto("{sin({3*cos({x})})=frac({1},{2})}", Some("x"));
    assert!(matches!(n1.answer, Answer::PeriodicSet { .. }));

    let n2 = solve_proto("{sin({3*acos({x})})=frac({1},{2})}", Some("x"));
    assert!(matches!(n2.answer, Answer::RootSet { .. }));

    let n3 = solve_proto("{sin({5*acot({x})})=1}", Some("x"));
    assert!(matches!(n3.answer, Answer::RootSet { .. }));

    // Phase-shift + constant-trig table folding.
    let p1 = solve_proto(
        "{3-(tan({frac({10},{3})*\\pi}))^2*cos({4*(x-frac({7*\\pi},{2}))})+frac({8},{(cos({frac({9*\\pi},{4})}))^2})*sin({frac({5*\\pi},{2})-2*x})=0}",
        Some("x"),
    );
    assert!(matches!(p1.answer, Answer::PeriodicSet { .. }));
}

#[test]
fn wave_t3_interval_and_multivar_trig_systems_verify() {
    // 1-var interval-restricted trig system.
    let i1 = solve_proto(
        "{system({=({sin({2*x})+cos({x})+2*sin({x})},{-1})},{<({0},{x})},{<({x},{5})})}",
        Some("x"),
    );
    match &i1.answer {
        Answer::RootSet { roots, .. } => assert_eq!(roots.len(), 2),
        other => panic!("expected 2 roots in (0, 5), got {other:?}"),
    }

    // 1-var side-guarded trig system.
    let i2 = solve_proto(
        "{system({=({1-5*sin({x})+2*(cos({x}))^2},{0})},{>=({cos({x})},{0})})}",
        Some("x"),
    );
    assert!(matches!(i2.answer, Answer::PeriodicSet { .. }));

    // Multivariable 2-var and 3-var trig systems.
    let m1 = solve_proto(
        "{system({=({sin({x})+tan({y})},{0})},{=({(sin({x}))^2+(tan({y}))^2},{1})})}",
        None,
    );
    assert!(matches!(m1.answer, Answer::SolutionTuples { .. }));

    let m2 = solve_proto(
        "{system({=({tan({x})*tan({z})},{3})},{=({tan({y})*tan({z})},{6})},{=({x+y+z},{\\pi})})}",
        None,
    );
    assert!(matches!(m2.answer, Answer::SolutionTuples { .. }));

    let m3 = solve_proto(
        "{system({=({root2({sin({x})})*cos({y})},{0})},{=({2*(sin({x}))^2-cos({2*y})-2},{0})})}",
        None,
    );
    assert!(matches!(m3.answer, Answer::SolutionTuples { .. }));
}

#[test]
fn wave_t3_adversarial_tcb_rejections() {
    // 1. Forged guarded trig solution keeping a guard-violating root (x = 4*pi/3 has sin(x+pi/4) < 0).
    let mut forged_guard = solve_proto(
        "{(1+2*cos({x}))*root2({sin({x+frac({\\pi},{4})})})=0}",
        Some("x"),
    );
    if let Answer::PeriodicSet {
        ref mut families, ..
    } = forged_guard.answer
    {
        let mut extra = families[0].clone();
        extra.base = Expr::mul(vec![Expr::rat(4, 3), Expr::constant(MathConst::Pi)]);
        extra.period = Expr::mul(vec![Expr::int(2), Expr::constant(MathConst::Pi)]);
        families.push(extra);
    }
    assert!(
        !verify(&forged_guard).passed(),
        "TCB must reject guard-violating trig family"
    );

    // 2. Forged NoSolution on a solvable trig equation.
    let mut forged_empty = solve_proto("{2*root2({2})*cos({x^8+x^7+1})=3}", Some("x"));
    let solvable = to_expr(&parse_protocol("{sin({x})+cos({x})=1}").unwrap()).unwrap();
    forged_empty.problem = solvable.clone();
    forged_empty.steps[0].before = solvable.clone();
    forged_empty.steps[0].after = solvable;
    assert!(
        !verify(&forged_empty).passed(),
        "TCB must reject forged NoSolution on solvable trig equation"
    );

    // 3. Forged interval-bounded trig system adding an out-of-range root (x = 7*pi/2 > 5).
    let mut forged_iv = solve_proto(
        "{system({=({sin({2*x})+cos({x})+2*sin({x})},{-1})},{<({0},{x})},{<({x},{5})})}",
        Some("x"),
    );
    if let Answer::RootSet { ref mut roots, .. } = forged_iv.answer {
        let mut extra = roots[0].clone();
        extra.expr = Expr::mul(vec![Expr::rat(7, 2), Expr::constant(MathConst::Pi)]);
        roots.push(extra);
    }
    assert!(
        !verify(&forged_iv).passed(),
        "TCB must reject out-of-range root in interval-bounded trig system"
    );

    // 4. Forged multivariable trig system replacing a tuple with an invalid point (x=0, y=0).
    let mut forged_sys = solve_proto(
        "{system({=({sin({x})+tan({y})},{0})},{=({(sin({x}))^2+(tan({y}))^2},{1})})}",
        None,
    );
    forged_sys.answer = Answer::SolutionTuples {
        vars: vec![SymbolId::new("x"), SymbolId::new("y")],
        tuples: vec![BTreeMap::from([
            (SymbolId::new("x"), Expr::int(0)),
            (SymbolId::new("y"), Expr::int(0)),
        ])],
        completeness: Completeness::Complete,
    };
    assert!(
        !verify(&forged_sys).passed(),
        "TCB must reject invalid tuple in multivariable trig system"
    );
}
