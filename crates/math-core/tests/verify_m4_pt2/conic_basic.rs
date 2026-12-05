use super::support::*;

// ---- Conics -----------------------------------------------------------

#[test]
fn circle_valid() {
    let p = circle_problem();
    let a = conic(
        ConicKind::Circle,
        circle_problem(),
        vec![(i(2), i(0)), (i(-2), i(0)), (i(0), i(2)), (i(0), i(-2))],
        vec![(i(0), i(0))],
        Some(i(0)),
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
fn circle_wrong_kind_rejected() {
    let p = circle_problem();
    let a = conic(
        ConicKind::Hyperbola,
        circle_problem(),
        vec![(i(2), i(0))],
        vec![(i(0), i(0))],
        Some(i(0)),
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
fn circle_wrong_canonical_rejected() {
    let p = circle_problem();
    let wrong = Expr::rel(
        RelOp::Eq,
        add(vec![pow(sym("x"), i(2)), pow(sym("y"), i(2)), i(-9)]),
        i(0),
    );
    let a = conic(
        ConicKind::Circle,
        wrong,
        vec![(i(2), i(0))],
        vec![(i(0), i(0))],
        Some(i(0)),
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
fn circle_wrong_vertex_rejected() {
    let p = circle_problem();
    let a = conic(
        ConicKind::Circle,
        circle_problem(),
        vec![(i(1), i(1))],
        vec![(i(0), i(0))],
        Some(i(0)),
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
fn circle_wrong_eccentricity_rejected() {
    let p = circle_problem();
    let a = conic(
        ConicKind::Circle,
        circle_problem(),
        vec![(i(2), i(0))],
        vec![(i(0), i(0))],
        Some(i(1)),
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
fn circle_wrong_rotation_rejected() {
    let p = circle_problem();
    let a = conic_answer(
        ConicKind::Circle,
        circle_problem(),
        Some((i(0), i(0))),
        Some((i(1), i(1))),
        vec![(i(0), i(0))],
        vec![(i(2), i(0))],
        Some(i(0)),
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
fn circle_rotation_valid() {
    let p = circle_problem();
    let half = div(sqrt(i(2)), i(2));
    let a = conic_answer(
        ConicKind::Circle,
        circle_problem(),
        Some((i(0), i(0))),
        Some((half.clone(), half)),
        vec![(i(0), i(0))],
        vec![(i(2), i(0))],
        Some(i(0)),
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
fn ellipse_valid() {
    let p = Expr::rel(
        RelOp::Eq,
        add(vec![
            pow(sym("x"), i(2)),
            mul(vec![i(4), pow(sym("y"), i(2))]),
            i(-4),
        ]),
        i(0),
    );
    let a = conic(
        ConicKind::Ellipse,
        p.clone(),
        vec![(i(2), i(0)), (i(-2), i(0)), (i(0), i(1)), (i(0), i(-1))],
        vec![(sqrt(i(3)), i(0)), (neg(sqrt(i(3))), i(0))],
        Some(div(sqrt(i(3)), i(2))),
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
fn ellipse_forged_focus_rejected() {
    let p = Expr::rel(
        RelOp::Eq,
        add(vec![
            pow(sym("x"), i(2)),
            mul(vec![i(4), pow(sym("y"), i(2))]),
            i(-4),
        ]),
        i(0),
    );
    let a = conic(
        ConicKind::Ellipse,
        p.clone(),
        vec![(i(2), i(0)), (i(0), i(1))],
        vec![(i(5), i(0))],
        Some(div(sqrt(i(3)), i(2))),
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
