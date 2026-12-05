use super::support::*;

fn alternating_problem(base: Expr) -> Expr {
    let body = mul(vec![pow(i(-1), sym("k")), base]);
    sum(body, i(1), Expr::infinity())
}

#[test]
fn leibniz_converges_valid() {
    let p = alternating_problem(pow(sym("k"), i(-1)));
    let a = convergence_answer(
        ConvergenceVerdict::ConvergesConditionally,
        SeriesTestKind::AlternatingLeibniz,
    );
    assert_eq!(
        None,
        check(
            &p,
            &a,
            series_step(SeriesCheckKind::ConvergenceTest),
            i(0),
            vec![],
            Confidence::Proved
        )
    );
}

#[test]
fn leibniz_wrong_verdict_rejected() {
    let p = alternating_problem(pow(sym("k"), i(-1)));
    let a = convergence_answer(
        ConvergenceVerdict::ConvergesAbsolutely,
        SeriesTestKind::AlternatingLeibniz,
    );
    assert_eq!(
        Some(VerifyFailure::SeriesMismatch),
        check(
            &p,
            &a,
            series_step(SeriesCheckKind::ConvergenceTest),
            i(0),
            vec![],
            Confidence::Proved
        )
    );
}

#[test]
fn leibniz_absolutely_convergent_accepts_absolute() {
    let p = alternating_problem(pow(sym("k"), i(-2)));
    let a = convergence_answer(
        ConvergenceVerdict::ConvergesAbsolutely,
        SeriesTestKind::AlternatingLeibniz,
    );
    assert_eq!(
        None,
        check(
            &p,
            &a,
            series_step(SeriesCheckKind::ConvergenceTest),
            i(0),
            vec![],
            Confidence::Proved
        )
    );
}

#[test]
fn leibniz_absolutely_convergent_rejects_conditional() {
    let p = alternating_problem(pow(sym("k"), i(-2)));
    let a = convergence_answer(
        ConvergenceVerdict::ConvergesConditionally,
        SeriesTestKind::AlternatingLeibniz,
    );
    assert_eq!(
        Some(VerifyFailure::SeriesMismatch),
        check(
            &p,
            &a,
            series_step(SeriesCheckKind::ConvergenceTest),
            i(0),
            vec![],
            Confidence::Proved
        )
    );
}

#[test]
fn geometric_correct_infinite_sum_accepted() {
    let p = sum(pow(Expr::rat(1, 2), sym("k")), i(0), Expr::infinity());
    let a = series_answer(
        ConvergenceVerdict::ConvergesAbsolutely,
        SeriesTestKind::Geometric,
        None,
        None,
        Some(i(2)),
    );
    assert_eq!(
        None,
        check(
            &p,
            &a,
            series_step(SeriesCheckKind::ConvergenceTest),
            i(0),
            vec![],
            Confidence::Proved
        )
    );
}

#[test]
fn geometric_wrong_infinite_sum_rejected() {
    let p = sum(pow(Expr::rat(1, 2), sym("k")), i(0), Expr::infinity());
    let a = series_answer(
        ConvergenceVerdict::ConvergesAbsolutely,
        SeriesTestKind::Geometric,
        None,
        None,
        Some(i(3)),
    );
    assert_eq!(
        Some(VerifyFailure::SeriesMismatch),
        check(
            &p,
            &a,
            series_step(SeriesCheckKind::ConvergenceTest),
            i(0),
            vec![],
            Confidence::Proved
        )
    );
}

#[test]
fn leibniz_numeric_limit_proved_forgery_rejected() {
    let p = alternating_problem(func(FuncKind::Sin, div(i(1), sym("k"))));
    let a = convergence_answer(
        ConvergenceVerdict::ConvergesConditionally,
        SeriesTestKind::AlternatingLeibniz,
    );
    assert_eq!(
        Some(VerifyFailure::FalseProvedDowngrade),
        check(
            &p,
            &a,
            series_step(SeriesCheckKind::ConvergenceTest),
            i(0),
            vec![],
            Confidence::Proved
        )
    );
}

#[test]
fn leibniz_numeric_limit_numeric_claim_accepted() {
    let p = alternating_problem(func(FuncKind::Sin, div(i(1), sym("k"))));
    let a = convergence_answer(
        ConvergenceVerdict::ConvergesConditionally,
        SeriesTestKind::AlternatingLeibniz,
    );
    assert_eq!(
        None,
        check(
            &p,
            &a,
            series_step(SeriesCheckKind::ConvergenceTest),
            i(0),
            vec![],
            Confidence::Numeric
        )
    );
}

#[test]
fn limit_comparison_converges_valid() {
    let p = sum(pow(sym("k"), i(-2)), i(1), Expr::infinity());
    let a = convergence_answer(
        ConvergenceVerdict::ConvergesAbsolutely,
        SeriesTestKind::LimitComparison,
    );
    assert_eq!(
        None,
        check(
            &p,
            &a,
            series_step(SeriesCheckKind::ConvergenceTest),
            i(0),
            vec![pow(sym("k"), i(-2))],
            Confidence::Proved
        )
    );
}

#[test]
fn limit_comparison_diverges_valid() {
    let p = sum(pow(sym("k"), i(-1)), i(1), Expr::infinity());
    let a = convergence_answer(
        ConvergenceVerdict::Diverges,
        SeriesTestKind::LimitComparison,
    );
    assert_eq!(
        None,
        check(
            &p,
            &a,
            series_step(SeriesCheckKind::ConvergenceTest),
            i(0),
            vec![pow(sym("k"), i(-1))],
            Confidence::Proved
        )
    );
}
