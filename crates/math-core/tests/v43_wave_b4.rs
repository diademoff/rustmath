//! Integration and adversarial TCB tests for v4.3.0 Wave B4 algebra routes:
//! - Multi-binding `eval_at`, `poly_deg`, `poly_rem`, `set_eq`, linear & geometric `chain_eq`
//! - Triangular formula systems, reciprocal systems, GP monomial pairs, Vieta symmetric 2x2
//! - Monomial radicals with explicit positivity guards (`SymExpPoly`)
//! - Negative-power trinomials, square-root quotients, nested square roots, shifted binomials
//! - Independent TCB adversarial rejection tests (zero trust in solver output)

#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::{
    Answer, Domain, Expr, Opts, RelOp, Solution, SymbolId, parse_protocol, solve_with_report,
    to_expr, verify,
};

fn solve_proto(proto: &str, opts: &Opts) -> Solution {
    let raw = parse_protocol(proto).expect("parse protocol");
    let expr = to_expr(&raw).expect("to_expr");
    let (sol, report) = solve_with_report(&expr, opts).expect("solve_with_report");
    assert!(
        report.passed(),
        "verification failed for {proto}: {report:?}"
    );
    sol
}

#[test]
fn poly_deg_rem_set_eq_and_multi_eval_at_verify() {
    let opts = Opts::default();
    let d1 = solve_proto("{function({poly_deg},{x^3+x^2+x})}", &opts);
    assert_eq!(d1.answer, Answer::Expr(Expr::int(3)));

    let d2 = solve_proto(
        "{function({poly_deg},{a^3*b-a^2*b^2+a*b^3-b^4},{a},{b})}",
        &opts,
    );
    assert!(matches!(d2.answer, Answer::Expr(Expr::Matrix(_))));

    let r1 = solve_proto("{function({poly_rem},{x^3-2*x+5},{x-1})}", &opts);
    assert_eq!(r1.answer, Answer::Expr(Expr::int(4)));

    let s1 = solve_proto("{function({set_eq},{x},{x^2+x-6},{0},{2},{-3})}", &opts);
    assert!(matches!(
        s1.answer,
        Answer::Expr(Expr::Rel(RelOp::Eq, _, _))
    ));

    let ev = solve_proto(
        "{function({eval_at},{a^2-2*a*b+b^2},{a},{3},{b},{1})}",
        &opts,
    );
    assert_eq!(ev.answer, Answer::Expr(Expr::int(4)));
}

#[test]
fn v43_systems_and_equations_verify() {
    let opts = Opts::default();
    let gm = solve_proto(
        "{function({chain_eq},{frac({x_1},{5})},{frac({x_2},{x_1})},{frac({x_3},{x_2})},{frac({3125},{x_3})})}",
        &opts,
    );
    match gm.answer {
        Answer::SolutionTuples { tuples, .. } => assert_eq!(tuples.len(), 2),
        other => panic!("expected SolutionTuples, got {other:?}"),
    }

    let rec = solve_proto(
        "{system({=({frac({2},{x})+frac({3},{y})},{2})},{=({frac({4},{x})-frac({3},{y})},{1})})}",
        &opts,
    );
    assert!(matches!(rec.answer, Answer::SolutionTuples { .. }));

    let gp = solve_proto(
        "{system({=({a*r^(5-1)},{frac({16},{125})})},{=({a*r^(6-1)},{frac({32},{625})})})}",
        &opts,
    );
    assert!(matches!(gp.answer, Answer::SolutionTuples { .. }));

    let vieta = solve_proto("{system({=({x+y},{a})},{=({x*y},{-2*a^2})})}", &opts);
    match vieta.answer {
        Answer::SolutionTuples { tuples, .. } => assert_eq!(tuples.len(), 2),
        other => panic!("expected 2 Vieta tuples, got {other:?}"),
    }

    let tri = solve_proto("{x^(-6)+35*x^(-3)=-216}", &opts);
    match tri.answer {
        Answer::RootSet { roots, .. } => assert_eq!(roots.len(), 2),
        other => panic!("expected 2 roots, got {other:?}"),
    }

    let rq = solve_proto(
        "{frac({root2({x+4})},{root2({x-2})})=frac({root2({x+11})},{root2({x-1})})}",
        &opts,
    );
    match rq.answer {
        Answer::RootSet { roots, .. } => {
            assert_eq!(roots.len(), 1);
            assert_eq!(roots[0].expr, Expr::int(3));
        }
        other => panic!("expected x=3, got {other:?}"),
    }
    let ns = solve_proto("{root2({x+root2({x+8})})=2*root2({x})}", &opts);
    match ns.answer {
        Answer::RootSet { roots, .. } => {
            assert_eq!(roots.len(), 1);
            assert_eq!(roots[0].expr, Expr::int(1));
        }
        other => panic!("expected x=1, got {other:?}"),
    }

    let sb = solve_proto("{800*(1+r)^4=1048.63}", &opts);
    match sb.answer {
        Answer::RootSet { roots, .. } => assert_eq!(roots.len(), 2),
        other => panic!("expected 2 shifted-binomial roots, got {other:?}"),
    }

    let rad = solve_proto("{3*root2({2*a*b})*root({4},{8*a^3})}", &opts);
    assert!(matches!(rad.answer, Answer::Expr(_)));
    assert!(!rad.domain.constraints.is_empty());
}

#[test]
fn tcb_rejects_radical_simplification_without_positive_guard() {
    let mut rad = solve_proto("{root2({root({3},{a^2})})}", &Opts::default());
    // Stripping the positivity guard on `a` must cause independent TCB verification to fail.
    rad.domain = Domain::real();
    assert!(
        !verify(&rad).passed(),
        "TCB must reject sqrt(cbrt(a^2)) = a^(1/3) when a > 0 guard is dropped"
    );
}

#[test]
fn tcb_rejects_forged_vieta_tuple_and_extraneous_nested_sqrt_root() {
    let mut vieta = solve_proto(
        "{system({=({x+y},{a})},{=({x*y},{-2*a^2})})}",
        &Opts::default(),
    );
    if let Answer::SolutionTuples { tuples, .. } = &mut vieta.answer {
        tuples[0].insert(
            SymbolId::new("x"),
            Expr::mul(vec![Expr::int(3), Expr::sym("a")]),
        );
    }
    assert!(
        !verify(&vieta).passed(),
        "TCB must reject forged Vieta tuple"
    );

    let mut ns = solve_proto("{root2({x+root2({x+8})})=2*root2({x})}", &Opts::default());
    if let Answer::RootSet { roots, .. } = &mut ns.answer {
        let mut extra = roots[0].clone();
        extra.expr = Expr::rat(-8, 9);
        roots.push(extra);
    }
    assert!(
        !verify(&ns).passed(),
        "TCB must reject extraneous root -8/9 in nested square-root equation"
    );

    let mut deg = solve_proto("{function({poly_deg},{x^3+x^2+x})}", &Opts::default());
    deg.answer = Answer::Expr(Expr::int(2));
    deg.steps[0].after = Expr::int(2);
    assert!(
        !verify(&deg).passed(),
        "TCB must reject forged poly_deg answer"
    );
}
