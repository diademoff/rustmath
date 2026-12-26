//! Regression and adversarial TCB tests for v4.3.0 Wave T4-W1:
//! - Log/exp separable, row-elimination, reciprocal variable-base, and composite systems
//! - Radical, symmetric pairwise-difference, cyclic cubic, and underdetermined SOS systems
//! - Integer-domain constrained inequalities, bilinear Diophantine boxes, and GP/AP systems
//! - Adversarial TCB rejections (forged tuples, forged no-solution, missing root)

#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use std::collections::BTreeMap;

use math_core::{
    Answer, BaseSet, Completeness, Expr, Opts, Solution, SymbolId, parse_protocol,
    solve_with_report, to_expr, verify,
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
fn wave_t4_w1_transcendental_radical_and_symmetric_systems_verify() {
    // Separable log/exp & reciprocal variable-base log systems.
    let s1 = solve_proto("{system({=({6^x-2*3^y},{2})},{=({6^x*3^y},{12})})}");
    assert!(matches!(s1.answer, Answer::SolutionTuples { .. }));

    let s2 = solve_proto("{system({=({log({x},{y})-2*log({y},{x})},{1})},{=({x^2+2*y^2},{3})})}");
    assert!(matches!(s2.answer, Answer::SolutionTuples { .. }));

    // Real empty-set log/exp system.
    let s3 = solve_proto(
        "{system({=({6*log({root2({x})},{10})+3*2^y},{5})},{=({10*log({x},{10})+3*4^y},{17})})}",
    );
    assert!(matches!(
        s3.answer,
        Answer::NoSolution {
            base_set: BaseSet::Real
        }
    ));

    // 3x3 symmetric pairwise-difference & cyclic monotone cubic systems.
    let s4 =
        solve_proto("{system({=({x^2+y^2+z},{2})},{=({x^2+y+z^2},{2})},{=({x+y^2+z^2},{2})})}");
    assert!(matches!(s4.answer, Answer::SolutionTuples { .. }));

    let s5 = solve_proto(
        "{system({=({y^3-9*x^2+27*x-27},{0})},{=({z^3-9*y^2+27*y-27},{0})},{=({x^3-9*z^2+27*z-27},{0})})}",
    );
    assert!(matches!(s5.answer, Answer::SolutionTuples { .. }));

    // Underdetermined SOS equality & inequality systems.
    let s6 = solve_proto("{system({=({x+y+z},{2})},{=({2*x*y-z^2},{4})})}");
    assert!(matches!(s6.answer, Answer::SolutionTuples { .. }));
    let s7 = solve_proto("{system({=({x^2+4*y^2+5},{4*z})},{>=({x-y},{z})})}");
    assert!(matches!(s7.answer, Answer::SolutionTuples { .. }));

    // Radical 2-atom & side-inequality systems.
    let s8 =
        solve_proto("{system({=({root2({2*x-1})+root2({y+3})},{3})},{=({2*x*y-y+6*x-3},{4})})}");
    assert!(matches!(s8.answer, Answer::SolutionTuples { .. }));
}

#[test]
fn wave_t4_w1_integer_domain_and_progression_systems_verify() {
    // 1-var integer-domain constrained radical inequality.
    let i1 = solve_proto(
        "{system({<({root({6},{z+1})},{root({8},{6-z})})},{function({set_in},{z},{function({set_Z},{0})})})}",
    );
    match &i1.answer {
        Answer::RootSet { roots, .. } => assert_eq!(roots.len(), 3),
        other => panic!("expected 3 integer roots, got {other:?}"),
    }

    // 2-var bilinear Diophantine divisor system.
    let i2 = solve_proto(
        "{system({=({2*n*m+n},{14})},{>=({n*m},{9})},{function({set_in},{n},{function({set_Z},{0})})},{function({set_in},{m},{function({set_Z},{0})})})}",
    );
    assert!(matches!(i2.answer, Answer::SolutionTuples { .. }));

    // Geometric & arithmetic progression systems.
    let p1 =
        solve_proto("{system({=({b_1*(b_1*q^2)*(b_1*q^10)},{8})},{=({x},{(b_1*q)*(b_1*q^7)})})}");
    match &p1.answer {
        Answer::RootSet { roots, .. } => assert_eq!(roots.len(), 1),
        other => panic!("expected 1 GP root, got {other:?}"),
    }
    let p2 = solve_proto(
        "{system({=({(a_1+2*d)+(a_1+6*d)+(a_1+13*d)+(a_1+17*d)},{10})},{=({x},{sigma_def({k},{1},{20},{a_1+(k-1)*d})})})}",
    );
    match &p2.answer {
        Answer::RootSet { roots, .. } => assert_eq!(roots.len(), 1),
        other => panic!("expected 1 AP sum root, got {other:?}"),
    }
}

#[test]
fn wave_t4_w1_adversarial_tcb_rejections() {
    // 1. Forged wrong tuple on a 2x2 log/exp system must be REJECTED.
    let mut forged_tuple = solve_proto("{system({=({6^x-2*3^y},{2})},{=({6^x*3^y},{12})})}");
    forged_tuple.answer = Answer::SolutionTuples {
        vars: vec![SymbolId::new("x"), SymbolId::new("y")],
        tuples: vec![BTreeMap::from([
            (SymbolId::new("x"), Expr::int(0)),
            (SymbolId::new("y"), Expr::int(0)),
        ])],
        completeness: Completeness::Complete,
    };
    assert!(
        !verify(&forged_tuple).passed(),
        "TCB must reject invalid tuple in sys_v43_log_exp_atoms"
    );

    // 2. Dropping a valid tuple from the 3x3 symmetric system must be REJECTED.
    let mut forged_drop =
        solve_proto("{system({=({x^2+y^2+z},{2})},{=({x^2+y+z^2},{2})},{=({x+y^2+z^2},{2})})}");
    if let Answer::SolutionTuples { ref mut tuples, .. } = forged_drop.answer {
        tuples.pop();
    }
    assert!(
        !verify(&forged_drop).passed(),
        "TCB must reject incomplete tuple set in sys_v43_sym_diff"
    );

    // 3. Forged extra integer root (z = 2) on integer radical inequality must be REJECTED.
    let mut forged_int = solve_proto(
        "{system({<({root({6},{z+1})},{root({8},{6-z})})},{function({set_in},{z},{function({set_Z},{0})})})}",
    );
    if let Answer::RootSet { ref mut roots, .. } = forged_int.answer {
        let mut extra = roots[0].clone();
        extra.expr = Expr::int(2);
        roots.push(extra);
    }
    assert!(
        !verify(&forged_int).passed(),
        "TCB must reject invalid integer root in sys_v43_int_interval"
    );

    // 4. Forged NoSolution on a solvable log/exp system must be REJECTED.
    let mut forged_ns = solve_proto(
        "{system({=({6*log({root2({x})},{10})+3*2^y},{5})},{=({10*log({x},{10})+3*4^y},{17})})}",
    );
    let solvable =
        to_expr(&parse_protocol("{system({=({6^x-2*3^y},{2})},{=({6^x*3^y},{12})})}").unwrap())
            .unwrap();
    forged_ns.problem = solvable.clone();
    forged_ns.steps[0].before = solvable.clone();
    forged_ns.steps[0].after = solvable;
    assert!(
        !verify(&forged_ns).passed(),
        "TCB must reject forged NoSolution on solvable log/exp system"
    );
}
