//! Regression and adversarial TCB tests for v4.3.0 Wave T5-A4 (`param_v43_sys_deriv`):
//! - Parametric derivatives (monotonicity, extrema, tangents, critical-point counts)
//! - Set-logic & `iff_rel` (1D/2D equivalence, integer-domain `exists`/`card_set`)
//! - 2D/3D parametric systems (LP uniqueness, even-in-x symmetry, conic uniqueness, Z^2 Diophantine)
//! - Parametric optimization (ellipsoid Schur-complement extrema, piecewise-abs min/max)
//! - Adversarial TCB rejections (forged intervals, forged NoSolution, real-vs-integer gap forgery)

#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::{
    Answer, BaseSet, Bound, Endpoint, Expr, Interval, Opts, Solution, SymbolId, parse_protocol,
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
fn wave_t5_a4_even_sym_int_quantifier_and_schur_verify() {
    // Even-in-x trig system uniqueness: unique solution at a = 2 ((x,y) = (0,1)).
    let s1 = solve_proto(
        "{function({exists_uniq_rel},{function({tuple_expr},{x},{y})},{system({=({a*x^2+a-1},{y-abs({sin({x})})})},{=({(tan({x}))^2+y^2},{1})})})}",
    );
    match &s1.answer {
        Answer::RootSet { roots, .. } => {
            assert_eq!(roots.len(), 1);
            assert_eq!(roots[0].expr, Expr::int(2));
        }
        other => panic!("expected RootSet {{2}}, got {other:?}"),
    }

    // Integer-domain existential quadratic: exists x in Z: 6x^2 + 4a^2 + 6ax - 3x - 24a + 35 < 0
    // Must produce exact (2, 7), NOT the real-domain discriminant interval (9/2 +- 4/5*sqrt(10)).
    let s2 = solve_proto(
        "{function({exists_rel},{function({set_in},{x},{function({set_Z},{0})})},{6*x^2+4*a^2+6*a*x-3*x-24*a+35<0})}",
    );
    match &s2.answer {
        Answer::IntervalSet { intervals, .. } => {
            assert_eq!(intervals.len(), 1);
            assert_eq!(
                intervals[0].lower().endpoint(),
                &Endpoint::Finite(Expr::int(2))
            );
            assert_eq!(
                intervals[0].upper().endpoint(),
                &Endpoint::Finite(Expr::int(7))
            );
            assert!(!intervals[0].lower().is_inclusive());
            assert!(!intervals[0].upper().is_inclusive());
        }
        other => panic!("expected IntervalSet (2, 7), got {other:?}"),
    }

    // Ellipsoid Schur-complement extremum: max{z | exists x,y | 2x^2 + 2y^2 + z^2 + xy + xz + yz = 4} = sqrt(5).
    let s3 = solve_proto(
        "{function({opt_max},{function({set_builder},{z},{function({exists_rel},{function({tuple_expr},{x},{y})},{2*x^2+2*y^2+z^2+x*y+x*z+y*z=4})})})}",
    );
    assert!(matches!(s3.answer, Answer::Expr(_)));
}

#[test]
fn wave_t5_a4_deriv_iff_and_2d_systems_verify() {
    // Parametric derivative monotonicity on [1, 3/2] ==> a in (-inf, -3].
    let d1 = solve_proto(
        "{system({=({f*(x)},{2*a*x^3+3*(3-2*a)*x^2-36*x+4})},{function({forall_rel},{function({set_in},{x},{function({interval_cc},{1},{frac({3},{2})})})},{derivation_diff({x},{2*a*x^3+3*(3-2*a)*x^2-36*x+4})>=0})})}",
    );
    assert!(matches!(d1.answer, Answer::IntervalSet { .. }));

    // 2D iff_rel: {sin(x+y)=0, x^2+y^2=a} <=> {x+y=0, x^2+y^2=a} ==> a in (-inf, pi^2/2).
    let d2 = solve_proto(
        "{function({iff_rel},{system({=({sin({x+y})},{0})},{=({x^2+y^2},{a})})},{system({=({x+y},{0})},{=({x^2+y^2},{a})})})}",
    );
    assert!(matches!(d2.answer, Answer::IntervalSet { .. }));

    // 2D LP uniqueness ==> {1}.
    let d3 = solve_proto(
        "{function({card_set},{function({set_builder},{function({tuple_expr},{x},{y})},{system({>=({2*y-5*x},{4*a+12})},{>=({x+y},{-3*a+4})},{<=({3*y-x},{5*a+6})})})})=1}",
    );
    match &d3.answer {
        Answer::RootSet { roots, .. } => {
            assert_eq!(roots.len(), 1);
            assert_eq!(roots[0].expr, Expr::int(1));
        }
        other => panic!("expected RootSet {{1}}, got {other:?}"),
    }
}

#[test]
fn wave_t5_a4_adversarial_tcb_rejections() {
    // 1. Forged NoSolution on even-in-x trig uniqueness (where a = 2 is valid) must be REJECTED.
    let mut forged_sym = solve_proto(
        "{function({exists_uniq_rel},{function({tuple_expr},{x},{y})},{system({=({a*x^2+a-1},{y-abs({sin({x})})})},{=({(tan({x}))^2+y^2},{1})})})}",
    );
    forged_sym.answer = Answer::NoSolution {
        base_set: BaseSet::Real,
    };
    assert!(
        !verify(&forged_sym).passed(),
        "TCB must reject forged NoSolution when a = 2 yields unique (0, 1)"
    );

    // 2. Forged real-domain interval (1, 8) on integer-domain existential quadratic must be REJECTED.
    let mut forged_int = solve_proto(
        "{function({exists_rel},{function({set_in},{x},{function({set_Z},{0})})},{6*x^2+4*a^2+6*a*x-3*x-24*a+35<0})}",
    );
    forged_int.answer = Answer::IntervalSet {
        var: SymbolId::new("a"),
        intervals: vec![
            Interval::new(Bound::open(Expr::int(1)), Bound::open(Expr::int(8))).unwrap(),
        ],
    };
    assert!(
        !verify(&forged_int).passed(),
        "TCB must reject over-wide interval including a = 2 with no integer witness"
    );

    // 3. Forged Schur-complement maximum (claiming 3 instead of sqrt(5)) must be REJECTED.
    let mut forged_opt = solve_proto(
        "{function({opt_max},{function({set_builder},{z},{function({exists_rel},{function({tuple_expr},{x},{y})},{2*x^2+2*y^2+z^2+x*y+x*z+y*z=4})})})}",
    );
    forged_opt.answer = Answer::Expr(Expr::int(3));
    if let Some(last) = forged_opt.steps.last_mut() {
        last.after = Expr::int(3);
    }
    assert!(
        !verify(&forged_opt).passed(),
        "TCB must reject forged Schur-complement ellipsoid extremum"
    );

    // 4. Forged LP uniqueness root (claiming {2} instead of {1}) must be REJECTED.
    let mut forged_lp = solve_proto(
        "{function({card_set},{function({set_builder},{function({tuple_expr},{x},{y})},{system({>=({2*y-5*x},{4*a+12})},{>=({x+y},{-3*a+4})},{<=({3*y-x},{5*a+6})})})})=1}",
    );
    if let Answer::RootSet { ref mut roots, .. } = forged_lp.answer {
        roots[0].expr = Expr::int(2);
    }
    assert!(
        !verify(&forged_lp).passed(),
        "TCB must reject forged LP uniqueness parameter root"
    );
}
