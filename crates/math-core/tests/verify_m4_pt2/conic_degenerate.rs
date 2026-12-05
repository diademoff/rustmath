use super::support::*;

#[test]
fn degenerate_point_valid() {
    let p = Expr::rel(
        RelOp::Eq,
        add(vec![pow(sym("x"), i(2)), pow(sym("y"), i(2))]),
        i(0),
    );
    let a = conic(
        ConicKind::DegeneratePoint,
        p.clone(),
        vec![(i(0), i(0))],
        Vec::new(),
        None,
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
fn degenerate_empty_valid() {
    let p = Expr::rel(
        RelOp::Eq,
        add(vec![pow(sym("x"), i(2)), pow(sym("y"), i(2)), i(1)]),
        i(0),
    );
    let a = conic(
        ConicKind::DegenerateEmpty,
        p.clone(),
        Vec::new(),
        Vec::new(),
        None,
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
fn degenerate_lines_valid() {
    let p = Expr::rel(
        RelOp::Eq,
        add(vec![pow(sym("x"), i(2)), neg(pow(sym("y"), i(2)))]),
        i(0),
    );
    let a = conic(
        ConicKind::DegenerateLines,
        p.clone(),
        Vec::new(),
        Vec::new(),
        None,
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
fn degenerate_wrong_kind_rejected() {
    let p = Expr::rel(
        RelOp::Eq,
        add(vec![pow(sym("x"), i(2)), neg(pow(sym("y"), i(2)))]),
        i(0),
    );
    let a = conic(
        ConicKind::Hyperbola,
        p.clone(),
        Vec::new(),
        Vec::new(),
        None,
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
