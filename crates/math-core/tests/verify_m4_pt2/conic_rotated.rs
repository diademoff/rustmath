use super::support::*;

#[test]
fn parabola_valid() {
    let p = Expr::rel(
        RelOp::Eq,
        add(vec![pow(sym("y"), i(2)), mul(vec![i(-4), sym("x")])]),
        i(0),
    );
    let a = conic_answer(
        ConicKind::Parabola,
        p.clone(),
        None,
        None,
        vec![(i(1), i(0))],
        vec![(i(0), i(0))],
        Some(i(1)),
        Vec::new(),
        Vec::new(),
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
fn parabola_wrong_eccentricity_rejected() {
    let p = Expr::rel(
        RelOp::Eq,
        add(vec![pow(sym("y"), i(2)), mul(vec![i(-4), sym("x")])]),
        i(0),
    );
    let a = conic_answer(
        ConicKind::Parabola,
        p.clone(),
        None,
        None,
        vec![(i(1), i(0))],
        vec![(i(0), i(0))],
        Some(i(2)),
        Vec::new(),
        Vec::new(),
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
fn parabola_directrix_valid() {
    let p = Expr::rel(
        RelOp::Eq,
        add(vec![pow(sym("y"), i(2)), mul(vec![i(-4), sym("x")])]),
        i(0),
    );
    let a = conic_answer(
        ConicKind::Parabola,
        p.clone(),
        None,
        None,
        vec![(i(1), i(0))],
        vec![(i(0), i(0))],
        Some(i(1)),
        Vec::new(),
        vec![Expr::rel(RelOp::Eq, add(vec![sym("x"), i(1)]), i(0))],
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
fn parabola_forged_directrix_rejected() {
    let p = Expr::rel(
        RelOp::Eq,
        add(vec![pow(sym("y"), i(2)), mul(vec![i(-4), sym("x")])]),
        i(0),
    );
    let a = conic_answer(
        ConicKind::Parabola,
        p.clone(),
        None,
        None,
        vec![(i(1), i(0))],
        vec![(i(0), i(0))],
        Some(i(1)),
        Vec::new(),
        vec![Expr::rel(RelOp::Eq, add(vec![sym("x"), i(-1)]), i(0))],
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
fn parabola_forged_focus_rejected() {
    let p = Expr::rel(
        RelOp::Eq,
        add(vec![pow(sym("y"), i(2)), mul(vec![i(-4), sym("x")])]),
        i(0),
    );
    let a = conic_answer(
        ConicKind::Parabola,
        p.clone(),
        None,
        None,
        vec![(i(2), i(0))],
        vec![(i(0), i(0))],
        Some(i(1)),
        Vec::new(),
        Vec::new(),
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
fn ellipse_forged_directrix_rejected() {
    let p = Expr::rel(
        RelOp::Eq,
        add(vec![
            pow(sym("x"), i(2)),
            mul(vec![i(4), pow(sym("y"), i(2))]),
            i(-4),
        ]),
        i(0),
    );
    let a = conic_answer(
        ConicKind::Ellipse,
        p.clone(),
        Some((i(0), i(0))),
        None,
        vec![(sqrt(i(3)), i(0)), (neg(sqrt(i(3))), i(0))],
        vec![(i(2), i(0)), (i(-2), i(0)), (i(0), i(1)), (i(0), i(-1))],
        Some(div(sqrt(i(3)), i(2))),
        Vec::new(),
        vec![Expr::rel(RelOp::Eq, add(vec![sym("x"), i(-2)]), i(0))],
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
