use super::support::*;

#[test]
fn hyperbola_valid() {
    let p = Expr::rel(
        RelOp::Eq,
        add(vec![pow(sym("x"), i(2)), neg(pow(sym("y"), i(2))), i(-1)]),
        i(0),
    );
    let a = conic(
        ConicKind::Hyperbola,
        p.clone(),
        vec![(i(1), i(0)), (i(-1), i(0))],
        vec![(sqrt(i(2)), i(0)), (neg(sqrt(i(2))), i(0))],
        Some(sqrt(i(2))),
        vec![
            add(vec![sym("y"), neg(sym("x"))]),
            add(vec![sym("y"), sym("x")]),
        ],
    );
    assert_eq!(
        None,
        check(
            &p,
            &a,
            Obligation::ConicCheck,
            i(0),
            vec![],
            Confidence::Proved
        )
    );
}

#[test]
fn hyperbola_wrong_asymptote_rejected() {
    let p = Expr::rel(
        RelOp::Eq,
        add(vec![pow(sym("x"), i(2)), neg(pow(sym("y"), i(2))), i(-1)]),
        i(0),
    );
    let a = conic(
        ConicKind::Hyperbola,
        p.clone(),
        vec![(i(1), i(0))],
        vec![(sqrt(i(2)), i(0))],
        Some(sqrt(i(2))),
        vec![add(vec![sym("y"), neg(sym("x")), i(-1)])],
    );
    assert_eq!(
        Some(VerifyFailure::ConicMismatch),
        check(
            &p,
            &a,
            Obligation::ConicCheck,
            i(0),
            vec![],
            Confidence::Proved
        )
    );
}

#[test]
fn hyperbola_axis_asymptote_rejected() {
    let p = Expr::rel(
        RelOp::Eq,
        add(vec![pow(sym("x"), i(2)), neg(pow(sym("y"), i(2))), i(-1)]),
        i(0),
    );
    let a = conic(
        ConicKind::Hyperbola,
        p.clone(),
        vec![(i(1), i(0)), (i(-1), i(0))],
        vec![(sqrt(i(2)), i(0)), (neg(sqrt(i(2))), i(0))],
        Some(sqrt(i(2))),
        vec![sym("y"), sym("x")],
    );
    assert_eq!(
        Some(VerifyFailure::ConicMismatch),
        check(
            &p,
            &a,
            Obligation::ConicCheck,
            i(0),
            vec![],
            Confidence::Proved
        )
    );
}

#[test]
fn hyperbola_forged_foci_rejected() {
    let p = Expr::rel(
        RelOp::Eq,
        add(vec![pow(sym("x"), i(2)), neg(pow(sym("y"), i(2))), i(-1)]),
        i(0),
    );
    let a = conic(
        ConicKind::Hyperbola,
        p.clone(),
        vec![(i(1), i(0)), (i(-1), i(0))],
        vec![(i(2), i(0)), (i(-2), i(0))],
        Some(sqrt(i(2))),
        vec![
            add(vec![sym("y"), neg(sym("x"))]),
            add(vec![sym("y"), sym("x")]),
        ],
    );
    assert_eq!(
        Some(VerifyFailure::ConicMismatch),
        check(
            &p,
            &a,
            Obligation::ConicCheck,
            i(0),
            vec![],
            Confidence::Proved
        )
    );
}
