use super::support::*;

// ---- Series -----------------------------------------------------------

#[test]
fn finite_direct_valid() {
    let p = sum(sym("k"), i(1), i(10));
    let a = fixtures::expression_answer(i(55));
    assert_eq!(
        None,
        check(
            &p,
            &a,
            series_step(SeriesCheckKind::FiniteDirect),
            i(55),
            vec![],
            Confidence::Proved
        )
    );
}

#[test]
fn finite_direct_polynomial_valid() {
    let p = sum(pow(sym("k"), i(2)), i(1), i(3));
    let a = fixtures::expression_answer(i(14));
    assert_eq!(
        None,
        check(
            &p,
            &a,
            series_step(SeriesCheckKind::FiniteDirect),
            i(14),
            vec![],
            Confidence::Proved
        )
    );
}

#[test]
fn finite_direct_wrong_sum_rejected() {
    let p = sum(sym("k"), i(1), i(10));
    let a = fixtures::expression_answer(i(56));
    assert_eq!(
        Some(VerifyFailure::SeriesMismatch),
        check(
            &p,
            &a,
            series_step(SeriesCheckKind::FiniteDirect),
            i(56),
            vec![],
            Confidence::Proved
        )
    );
}

#[test]
fn finite_direct_wrong_polynomial_rejected() {
    let p = sum(pow(sym("k"), i(2)), i(1), i(3));
    let a = fixtures::expression_answer(i(13));
    assert_eq!(
        Some(VerifyFailure::SeriesMismatch),
        check(
            &p,
            &a,
            series_step(SeriesCheckKind::FiniteDirect),
            i(13),
            vec![],
            Confidence::Proved
        )
    );
}

#[test]
fn finite_direct_budget_rejected() {
    let p = sum(sym("k"), i(1), i(300));
    let a = fixtures::expression_answer(i(45150));
    assert_eq!(
        Some(VerifyFailure::BudgetExceeded("finite_sum_direct")),
        check(
            &p,
            &a,
            series_step(SeriesCheckKind::FiniteDirect),
            i(45150),
            vec![],
            Confidence::Proved
        )
    );
}

fn telescoping_problem() -> Expr {
    let body = div(i(1), mul(vec![sym("k"), add(vec![sym("k"), i(1)])]));
    Expr::sum(body, k(), i(1), sym("n"))
}

#[test]
fn telescoping_valid() {
    let p = telescoping_problem();
    let closed = add(vec![i(1), neg(div(i(1), add(vec![sym("n"), i(1)])))]);
    let a = fixtures::expression_answer(closed.clone());
    assert_eq!(
        None,
        check(
            &p,
            &a,
            series_step(SeriesCheckKind::Telescoping),
            closed,
            vec![],
            Confidence::Proved
        )
    );
}

#[test]
fn telescoping_wrong_form_rejected() {
    let p = telescoping_problem();
    let closed = div(sym("n"), add(vec![sym("n"), i(2)]));
    let a = fixtures::expression_answer(closed.clone());
    assert_eq!(
        Some(VerifyFailure::SeriesMismatch),
        check(
            &p,
            &a,
            series_step(SeriesCheckKind::Telescoping),
            closed,
            vec![],
            Confidence::Proved
        )
    );
}

#[test]
fn telescoping_wrong_base_rejected() {
    let p = telescoping_problem();
    let closed = add(vec![i(2), neg(div(i(1), add(vec![sym("n"), i(1)])))]);
    let a = fixtures::expression_answer(closed.clone());
    assert_eq!(
        Some(VerifyFailure::SeriesMismatch),
        check(
            &p,
            &a,
            series_step(SeriesCheckKind::Telescoping),
            closed,
            vec![],
            Confidence::Proved
        )
    );
}

#[test]
fn geometric_finite_valid() {
    let p = sum(pow(i(2), sym("k")), i(0), i(3));
    let a = fixtures::expression_answer(i(15));
    assert_eq!(
        None,
        check(
            &p,
            &a,
            series_step(SeriesCheckKind::GeometricSum),
            i(15),
            vec![],
            Confidence::Proved
        )
    );
}

#[test]
fn geometric_finite_wrong_sum_rejected() {
    let p = sum(pow(i(2), sym("k")), i(0), i(3));
    let a = fixtures::expression_answer(i(16));
    assert_eq!(
        Some(VerifyFailure::SeriesMismatch),
        check(
            &p,
            &a,
            series_step(SeriesCheckKind::GeometricSum),
            i(16),
            vec![],
            Confidence::Proved
        )
    );
}

#[test]
fn geometric_ratio_one_valid() {
    let p = sum(i(1), i(0), i(4));
    let a = fixtures::expression_answer(i(5));
    assert_eq!(
        None,
        check(
            &p,
            &a,
            series_step(SeriesCheckKind::GeometricSum),
            i(5),
            vec![],
            Confidence::Proved
        )
    );
}

#[test]
fn geometric_infinite_valid() {
    let p = sum(pow(Expr::rat(1, 2), sym("k")), i(0), Expr::infinity());
    let a = fixtures::expression_answer(i(2));
    assert_eq!(
        None,
        check(
            &p,
            &a,
            series_step(SeriesCheckKind::GeometricSum),
            i(2),
            vec![],
            Confidence::Proved
        )
    );
}

#[test]
fn geometric_infinite_divergent_ratio_rejected() {
    let p = sum(pow(i(2), sym("k")), i(0), Expr::infinity());
    let a = fixtures::expression_answer(i(-1));
    assert_eq!(
        Some(VerifyFailure::SeriesMismatch),
        check(
            &p,
            &a,
            series_step(SeriesCheckKind::GeometricSum),
            i(-1),
            vec![],
            Confidence::Proved
        )
    );
}

#[test]
fn geometric_non_geometric_rejected() {
    let p = sum(sym("k"), i(0), i(3));
    let a = fixtures::expression_answer(i(6));
    assert_eq!(
        Some(VerifyFailure::SeriesMismatch),
        check(
            &p,
            &a,
            series_step(SeriesCheckKind::GeometricSum),
            i(6),
            vec![],
            Confidence::Proved
        )
    );
}

#[test]
fn finite_direct_huge_span_rejected() {
    let p = sum(sym("k"), i(i64::MIN), i(i64::MAX));
    let a = fixtures::expression_answer(i(0));
    assert_eq!(
        Some(VerifyFailure::BudgetExceeded("sum_direct_budget")),
        check(
            &p,
            &a,
            series_step(SeriesCheckKind::FiniteDirect),
            i(0),
            vec![],
            Confidence::Proved
        )
    );
}

#[test]
fn concrete_telescoping_wrong_sum_rejected() {
    let body = div(
        i(2),
        add(vec![
            Expr::func(FuncKind::Sqrt, vec![sym("k")]),
            Expr::func(FuncKind::Sqrt, vec![add(vec![sym("k"), i(2)])]),
        ]),
    );
    let p = sum(body, i(1), i(99));
    let wrong = add(vec![
        i(10),
        Expr::func(FuncKind::Sqrt, vec![i(101)]),
        neg(Expr::func(FuncKind::Sqrt, vec![i(2)])),
    ]);
    let a = fixtures::expression_answer(wrong.clone());
    assert_eq!(
        Some(VerifyFailure::SeriesMismatch),
        check(
            &p,
            &a,
            series_step(SeriesCheckKind::Telescoping),
            wrong,
            vec![],
            Confidence::Proved
        )
    );
}
