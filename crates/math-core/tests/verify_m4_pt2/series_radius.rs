use super::support::*;

fn radius_answer(radius: Expr, bounds: (Bound, Bound)) -> Answer {
    series_answer(
        ConvergenceVerdict::ConvergesConditionally,
        SeriesTestKind::RatioTest,
        Some(radius),
        Some(interval(bounds.0, bounds.1)),
        None,
    )
}

#[test]
fn radius_interval_valid() {
    let p = sum(
        div(pow(sym("x"), sym("k")), sym("k")),
        i(1),
        Expr::infinity(),
    );
    let a = radius_answer(i(1), (Bound::closed(i(-1)), Bound::open(i(1))));
    assert_eq!(
        None,
        check(
            &p,
            &a,
            series_step(SeriesCheckKind::PowerRadiusAndInterval),
            i(0),
            vec![],
            Confidence::Proved
        )
    );
}

#[test]
fn radius_wrong_rejected() {
    let p = sum(
        div(pow(sym("x"), sym("k")), sym("k")),
        i(1),
        Expr::infinity(),
    );
    let a = radius_answer(i(2), (Bound::open(i(-1)), Bound::open(i(1))));
    assert_eq!(
        Some(VerifyFailure::SeriesMismatch),
        check(
            &p,
            &a,
            series_step(SeriesCheckKind::PowerRadiusAndInterval),
            i(0),
            vec![],
            Confidence::Proved
        )
    );
}

#[test]
fn radius_wrong_endpoint_inclusion_rejected() {
    let p = sum(
        div(pow(sym("x"), sym("k")), sym("k")),
        i(1),
        Expr::infinity(),
    );
    let a = radius_answer(i(1), (Bound::closed(i(-1)), Bound::closed(i(1))));
    assert_eq!(
        Some(VerifyFailure::SeriesMismatch),
        check(
            &p,
            &a,
            series_step(SeriesCheckKind::PowerRadiusAndInterval),
            i(0),
            vec![],
            Confidence::Proved
        )
    );
}

#[test]
fn radius_geometric_valid() {
    let p = sum(pow(sym("x"), sym("k")), i(0), Expr::infinity());
    let a = radius_answer(i(1), (Bound::open(i(-1)), Bound::open(i(1))));
    assert_eq!(
        None,
        check(
            &p,
            &a,
            series_step(SeriesCheckKind::PowerRadiusAndInterval),
            i(0),
            vec![],
            Confidence::Proved
        )
    );
}
