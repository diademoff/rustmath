use super::support::*;

#[test]
fn function_bounded_bump_vertical_forgery_rejected() {
    let bump = add(vec![i(1), pow(add(vec![sym("x"), i(-1)]), i(2))]);
    let f = div(i(20_000), bump);
    let a = analysis(
        &f,
        Vec::new(),
        Some(i(10_000)),
        Parity::Neither,
        vec![asymptote(
            AsymptoteKind::Vertical,
            Expr::rel(RelOp::Eq, sym("x"), i(1)),
        )],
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
fn function_missing_domain_guard_rejected() {
    let f = div(i(1), sym("x"));
    let mut samples = fixed_samples(&f, &[-2_000_000, -1_000_000]);
    samples.extend(fixed_samples(&f, &[1_000_000, 2_000_000]));
    let a = analysis(
        &f,
        Vec::new(),
        None,
        Parity::Odd,
        vec![
            asymptote(
                AsymptoteKind::Vertical,
                Expr::rel(RelOp::Eq, sym("x"), i(0)),
            ),
            asymptote(
                AsymptoteKind::Horizontal,
                Expr::rel(RelOp::Eq, sym("y"), i(0)),
            ),
        ],
        Vec::new(),
        Vec::new(),
        Vec::new(),
        samples,
    );
    assert_eq!(
        Some(VerifyFailure::MissingDomainGuard(Constraint::non_zero(
            sym("x")
        ))),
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
fn function_hidden_pole_span_rejected() {
    let f = div(i(1), sym("x"));
    let a = with_domain(
        analysis(
            &f,
            Vec::new(),
            None,
            Parity::Odd,
            Vec::new(),
            Vec::new(),
            Vec::new(),
            Vec::new(),
            vec![vec![(-1_000_000, -1_000_000), (1_000_000, 1_000_000)]],
        ),
        nonzero_domain("x"),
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
