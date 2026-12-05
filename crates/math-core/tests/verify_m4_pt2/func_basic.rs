use super::support::*;

// ---- Function analysis ------------------------------------------------

#[test]
fn function_parabola_valid() {
    let f = parabola();
    let samples = fixed_samples(&f, &[-2_000_000, -1_000_000, 0, 1_000_000, 2_000_000]);
    let a = analysis(
        &f,
        vec![i(1), i(-1)],
        Some(i(-1)),
        Parity::Even,
        Vec::new(),
        vec![i(0)],
        vec![extremum(ExtremumKind::LocalMin, i(0), i(-1))],
        Vec::new(),
        samples,
    );
    assert_eq!(
        None,
        check(
            &f,
            &a,
            Obligation::FunctionAnalysisCheck,
            i(0),
            vec![],
            Confidence::Proved
        )
    );
}

#[test]
fn function_wrong_intercept_rejected() {
    let f = parabola();
    let a = analysis(
        &f,
        vec![i(2)],
        Some(i(-1)),
        Parity::Even,
        Vec::new(),
        vec![i(0)],
        Vec::new(),
        Vec::new(),
        Vec::new(),
    );
    assert_eq!(
        Some(VerifyFailure::FunctionAnalysisMismatch),
        check(
            &f,
            &a,
            Obligation::FunctionAnalysisCheck,
            i(0),
            vec![],
            Confidence::Proved
        )
    );
}

#[test]
fn function_wrong_y_intercept_rejected() {
    let f = parabola();
    let a = analysis(
        &f,
        Vec::new(),
        Some(i(0)),
        Parity::Even,
        Vec::new(),
        Vec::new(),
        Vec::new(),
        Vec::new(),
        Vec::new(),
    );
    assert_eq!(
        Some(VerifyFailure::FunctionAnalysisMismatch),
        check(
            &f,
            &a,
            Obligation::FunctionAnalysisCheck,
            i(0),
            vec![],
            Confidence::Proved
        )
    );
}

#[test]
fn function_wrong_parity_rejected() {
    let f = parabola();
    let a = analysis(
        &f,
        Vec::new(),
        Some(i(-1)),
        Parity::Odd,
        Vec::new(),
        Vec::new(),
        Vec::new(),
        Vec::new(),
        Vec::new(),
    );
    assert_eq!(
        Some(VerifyFailure::FunctionAnalysisMismatch),
        check(
            &f,
            &a,
            Obligation::FunctionAnalysisCheck,
            i(0),
            vec![],
            Confidence::Proved
        )
    );
}

#[test]
fn function_odd_parity_valid() {
    let f = pow(sym("x"), i(3));
    let a = analysis(
        &f,
        Vec::new(),
        Some(i(0)),
        Parity::Odd,
        Vec::new(),
        vec![i(0)],
        Vec::new(),
        vec![i(0)],
        Vec::new(),
    );
    assert_eq!(
        None,
        check(
            &f,
            &a,
            Obligation::FunctionAnalysisCheck,
            i(0),
            vec![],
            Confidence::Proved
        )
    );
}

#[test]
fn function_neither_parity_valid() {
    let f = add(vec![pow(sym("x"), i(2)), sym("x")]);
    let a = analysis(
        &f,
        Vec::new(),
        Some(i(0)),
        Parity::Neither,
        Vec::new(),
        Vec::new(),
        Vec::new(),
        Vec::new(),
        Vec::new(),
    );
    assert_eq!(
        None,
        check(
            &f,
            &a,
            Obligation::FunctionAnalysisCheck,
            i(0),
            vec![],
            Confidence::Proved
        )
    );
}

#[test]
fn function_wrong_critical_point_rejected() {
    let f = parabola();
    let a = analysis(
        &f,
        Vec::new(),
        Some(i(-1)),
        Parity::Even,
        Vec::new(),
        vec![i(1)],
        Vec::new(),
        Vec::new(),
        Vec::new(),
    );
    assert_eq!(
        Some(VerifyFailure::FunctionAnalysisMismatch),
        check(
            &f,
            &a,
            Obligation::FunctionAnalysisCheck,
            i(0),
            vec![],
            Confidence::Proved
        )
    );
}

#[test]
fn function_wrong_inflection_rejected() {
    let f = parabola();
    let a = analysis(
        &f,
        Vec::new(),
        Some(i(-1)),
        Parity::Even,
        Vec::new(),
        vec![i(0)],
        Vec::new(),
        vec![i(0)],
        Vec::new(),
    );
    assert_eq!(
        Some(VerifyFailure::FunctionAnalysisMismatch),
        check(
            &f,
            &a,
            Obligation::FunctionAnalysisCheck,
            i(0),
            vec![],
            Confidence::Proved
        )
    );
}

#[test]
fn function_wrong_extremum_kind_rejected() {
    let f = parabola();
    let a = analysis(
        &f,
        Vec::new(),
        Some(i(-1)),
        Parity::Even,
        Vec::new(),
        vec![i(0)],
        vec![extremum(ExtremumKind::LocalMax, i(0), i(-1))],
        Vec::new(),
        Vec::new(),
    );
    assert_eq!(
        Some(VerifyFailure::FunctionAnalysisMismatch),
        check(
            &f,
            &a,
            Obligation::FunctionAnalysisCheck,
            i(0),
            vec![],
            Confidence::Proved
        )
    );
}

#[test]
fn function_wrong_extremum_y_rejected() {
    let f = parabola();
    let a = analysis(
        &f,
        Vec::new(),
        Some(i(-1)),
        Parity::Even,
        Vec::new(),
        vec![i(0)],
        vec![extremum(ExtremumKind::LocalMin, i(0), i(0))],
        Vec::new(),
        Vec::new(),
    );
    assert_eq!(
        Some(VerifyFailure::FunctionAnalysisMismatch),
        check(
            &f,
            &a,
            Obligation::FunctionAnalysisCheck,
            i(0),
            vec![],
            Confidence::Proved
        )
    );
}
