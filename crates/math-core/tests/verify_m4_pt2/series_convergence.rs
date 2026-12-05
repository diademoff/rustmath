use super::support::*;

#[test]
fn pseries_converges_valid() {
    let p = sum(pow(sym("k"), i(-2)), i(1), Expr::infinity());
    let a = convergence_answer(
        ConvergenceVerdict::ConvergesAbsolutely,
        SeriesTestKind::PSeries,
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
fn pseries_diverges_valid() {
    let p = sum(pow(sym("k"), i(-1)), i(1), Expr::infinity());
    let a = convergence_answer(ConvergenceVerdict::Diverges, SeriesTestKind::PSeries);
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
fn pseries_wrong_verdict_rejected() {
    let p = sum(pow(sym("k"), i(-2)), i(1), Expr::infinity());
    let a = convergence_answer(ConvergenceVerdict::Diverges, SeriesTestKind::PSeries);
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
fn geometric_converges_valid() {
    let p = sum(pow(Expr::rat(1, 2), sym("k")), i(0), Expr::infinity());
    let a = convergence_answer(
        ConvergenceVerdict::ConvergesAbsolutely,
        SeriesTestKind::Geometric,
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
fn geometric_diverges_valid() {
    let p = sum(pow(i(2), sym("k")), i(0), Expr::infinity());
    let a = convergence_answer(ConvergenceVerdict::Diverges, SeriesTestKind::Geometric);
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
fn nth_term_diverges_valid() {
    let p = sum(
        div(sym("k"), add(vec![sym("k"), i(1)])),
        i(1),
        Expr::infinity(),
    );
    let a = convergence_answer(
        ConvergenceVerdict::Diverges,
        SeriesTestKind::NthTermDivergence,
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
fn nth_term_zero_divergence_rejected() {
    let p = sum(pow(sym("k"), i(-1)), i(1), Expr::infinity());
    let a = convergence_answer(
        ConvergenceVerdict::Diverges,
        SeriesTestKind::NthTermDivergence,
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
fn nth_term_harmonic_convergence_forgery_rejected() {
    let p = sum(pow(sym("k"), i(-1)), i(1), Expr::infinity());
    let a = convergence_answer(
        ConvergenceVerdict::ConvergesAbsolutely,
        SeriesTestKind::NthTermDivergence,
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
fn ratio_test_converges_valid() {
    let p = sum(pow(Expr::rat(1, 2), sym("k")), i(0), Expr::infinity());
    let a = convergence_answer(
        ConvergenceVerdict::ConvergesAbsolutely,
        SeriesTestKind::RatioTest,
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
fn ratio_test_diverges_valid() {
    let p = sum(pow(i(2), sym("k")), i(0), Expr::infinity());
    let a = convergence_answer(ConvergenceVerdict::Diverges, SeriesTestKind::RatioTest);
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
fn root_test_converges_valid() {
    let p = sum(pow(Expr::rat(1, 3), sym("k")), i(0), Expr::infinity());
    let a = convergence_answer(
        ConvergenceVerdict::ConvergesAbsolutely,
        SeriesTestKind::RootTest,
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
fn root_test_diverges_valid() {
    let p = sum(pow(i(3), sym("k")), i(0), Expr::infinity());
    let a = convergence_answer(ConvergenceVerdict::Diverges, SeriesTestKind::RootTest);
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
fn ratio_test_unit_limit_divergence_forgery_rejected() {
    let p = sum(pow(sym("k"), i(-2)), i(1), Expr::infinity());
    let a = convergence_answer(ConvergenceVerdict::Diverges, SeriesTestKind::RatioTest);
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
