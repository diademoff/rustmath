use super::support::*;

#[test]
fn ode_implicit_valid() {
    let relation = Expr::rel(RelOp::Eq, y(), pow(x(), i(2)));
    let answer = ode_answer(
        "y",
        "x",
        OdeForm::Implicit,
        relation,
        Vec::new(),
        Vec::new(),
        Vec::new(),
        Completeness::SoundOnly,
    );
    assert_eq!(
        None,
        check(
            &ode_eq(dy(1), mul(vec![i(2), x()])),
            &answer,
            Obligation::OdeCheck {
                form: OdeForm::Implicit
            },
            ode_relation(&answer),
            vec![],
            Confidence::Proved
        )
    );
}

#[test]
fn ode_implicit_wrong_relation_rejected() {
    let relation = Expr::rel(RelOp::Eq, y(), pow(x(), i(3)));
    let answer = ode_answer(
        "y",
        "x",
        OdeForm::Implicit,
        relation,
        Vec::new(),
        Vec::new(),
        Vec::new(),
        Completeness::SoundOnly,
    );
    assert_eq!(
        Some(VerifyFailure::OdeMismatch),
        check(
            &ode_eq(dy(1), mul(vec![i(2), x()])),
            &answer,
            Obligation::OdeCheck {
                form: OdeForm::Implicit
            },
            ode_relation(&answer),
            vec![],
            Confidence::Proved
        )
    );
}

#[test]
fn ode_implicit_zero_dfdy_rejected() {
    let relation = Expr::rel(RelOp::Eq, x(), i(1));
    let answer = ode_answer(
        "y",
        "x",
        OdeForm::Implicit,
        relation,
        Vec::new(),
        Vec::new(),
        Vec::new(),
        Completeness::SoundOnly,
    );
    assert_eq!(
        Some(VerifyFailure::OdeMismatch),
        check(
            &ode_eq(dy(1), y()),
            &answer,
            Obligation::OdeCheck {
                form: OdeForm::Implicit
            },
            ode_relation(&answer),
            vec![],
            Confidence::Proved
        )
    );
}

#[test]
fn ode_singular_solution_valid() {
    let problem = ode_eq(dy(1), pow(y(), i(2)));
    let relation = ode_eq(y(), div(i(1), add(vec![sym("C"), neg(x())])));
    let answer = ode_answer(
        "y",
        "x",
        OdeForm::Explicit,
        relation,
        vec!["C"],
        vec![i(0)],
        Vec::new(),
        Completeness::SoundOnly,
    );
    assert_eq!(
        None,
        check(
            &problem,
            &answer,
            Obligation::OdeCheck {
                form: OdeForm::Explicit
            },
            ode_relation(&answer),
            vec![],
            Confidence::Proved
        )
    );
}

#[test]
fn ode_singular_solution_forged_rejected() {
    let problem = ode_eq(dy(1), pow(y(), i(2)));
    let relation = ode_eq(y(), div(i(1), add(vec![sym("C"), neg(x())])));
    let answer = ode_answer(
        "y",
        "x",
        OdeForm::Explicit,
        relation,
        vec!["C"],
        vec![i(1)],
        Vec::new(),
        Completeness::SoundOnly,
    );
    assert_eq!(
        Some(VerifyFailure::OdeMismatch),
        check(
            &problem,
            &answer,
            Obligation::OdeCheck {
                form: OdeForm::Explicit
            },
            ode_relation(&answer),
            vec![],
            Confidence::Proved
        )
    );
}

#[test]
fn ode_nonlinear_complete_rejected() {
    let problem = ode_eq(dy(1), pow(y(), i(2)));
    let relation = ode_eq(y(), div(i(1), add(vec![sym("C"), neg(x())])));
    let answer = ode_answer(
        "y",
        "x",
        OdeForm::Explicit,
        relation,
        vec!["C"],
        Vec::new(),
        Vec::new(),
        Completeness::Complete,
    );
    assert_eq!(
        Some(VerifyFailure::OdeMismatch),
        check(
            &problem,
            &answer,
            Obligation::OdeCheck {
                form: OdeForm::Explicit
            },
            ode_relation(&answer),
            vec![],
            Confidence::Proved
        )
    );
}

#[test]
fn ode_second_order_nonlinear_complete_rejected() {
    let problem = ode_eq(add(vec![dy(2), pow(y(), i(2))]), i(0));
    let relation = ode_eq(y(), i(0));
    let answer = explicit_answer(relation, Completeness::Complete);
    assert_eq!(
        Some(VerifyFailure::OdeMismatch),
        check(
            &problem,
            &answer,
            Obligation::OdeCheck {
                form: OdeForm::Explicit
            },
            ode_relation(&answer),
            vec![],
            Confidence::Proved
        )
    );
}

#[test]
fn ode_second_order_variable_coefficient_complete_rejected() {
    let problem = ode_eq(add(vec![mul(vec![x(), dy(2)]), y()]), i(0));
    let relation = ode_eq(y(), i(0));
    let answer = explicit_answer(relation, Completeness::Complete);
    assert_eq!(
        Some(VerifyFailure::OdeMismatch),
        check(
            &problem,
            &answer,
            Obligation::OdeCheck {
                form: OdeForm::Explicit
            },
            ode_relation(&answer),
            vec![],
            Confidence::Proved
        )
    );
}

#[test]
fn ode_form_mismatch_rejected() {
    let problem = ode_eq(dy(1), y());
    let answer = particular_answer(ode_eq(y(), pow(e(), x())));
    assert_eq!(
        Some(VerifyFailure::OdeMismatch),
        check(
            &problem,
            &answer,
            Obligation::OdeCheck {
                form: OdeForm::Explicit
            },
            ode_relation(&answer),
            vec![],
            Confidence::Proved
        )
    );
}
