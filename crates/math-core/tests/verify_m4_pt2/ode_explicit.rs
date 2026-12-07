use super::support::*;

#[test]
fn ode_explicit_first_order_valid() {
    let problem = ode_eq(dy(1), y());
    let answer = explicit_answer(ode_eq(y(), pow(e(), x())), Completeness::Complete);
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
fn ode_explicit_first_order_wrong_rejected() {
    let problem = ode_eq(dy(1), y());
    let answer = explicit_answer(
        ode_eq(y(), pow(e(), mul(vec![i(2), x()]))),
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
fn ode_second_order_trig_valid() {
    let problem = ode_eq(add(vec![dy(2), y()]), i(0));
    let relation = ode_eq(
        y(),
        add(vec![
            mul(vec![sym("C1"), func(FuncKind::Cos, x())]),
            mul(vec![sym("C2"), func(FuncKind::Sin, x())]),
        ]),
    );
    let answer = explicit_answer(relation, Completeness::Complete);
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
fn ode_second_order_exponential_valid() {
    let a = sym("a");
    let b = sym("b");
    let problem = ode_eq(
        add(vec![
            dy(2),
            mul(vec![i(-2), a.clone(), dy(1)]),
            mul(vec![
                add(vec![pow(a.clone(), i(2)), pow(b.clone(), i(2))]),
                y(),
            ]),
        ]),
        i(0),
    );
    let relation = ode_eq(
        y(),
        mul(vec![
            pow(e(), mul(vec![a, x()])),
            func(FuncKind::Sin, mul(vec![b, x()])),
        ]),
    );
    let answer = explicit_answer(relation, Completeness::Complete);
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
fn ode_second_order_wrong_rejected() {
    let problem = ode_eq(add(vec![dy(2), y()]), i(0));
    let relation = ode_eq(
        y(),
        add(vec![
            mul(vec![sym("C1"), func(FuncKind::Cosh, x())]),
            mul(vec![sym("C2"), func(FuncKind::Sinh, x())]),
        ]),
    );
    let answer = explicit_answer(relation, Completeness::SoundOnly);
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
fn ode_particular_ivp_valid() {
    let ic = Expr::rel(RelOp::Eq, Expr::func_call(sid("y"), 0, vec![i(0)]), i(1));
    let problem = Expr::system(vec![ode_eq(dy(1), y()), ic]);
    let answer = particular_answer(ode_eq(y(), pow(e(), x())));
    assert_eq!(
        None,
        check(
            &problem,
            &answer,
            Obligation::OdeCheck {
                form: OdeForm::Particular
            },
            ode_relation(&answer),
            vec![],
            Confidence::Proved
        )
    );
}

#[test]
fn ode_particular_ivp_violated_rejected() {
    let ic = Expr::rel(RelOp::Eq, Expr::func_call(sid("y"), 0, vec![i(0)]), i(2));
    let problem = Expr::system(vec![ode_eq(dy(1), y()), ic]);
    let answer = particular_answer(ode_eq(y(), pow(e(), x())));
    assert_eq!(
        Some(VerifyFailure::OdeIvpMismatch),
        check(
            &problem,
            &answer,
            Obligation::OdeCheck {
                form: OdeForm::Particular
            },
            ode_relation(&answer),
            vec![],
            Confidence::Proved
        )
    );
}

#[test]
fn ode_particular_wrong_constant_rejected() {
    let ic = Expr::rel(RelOp::Eq, Expr::func_call(sid("y"), 0, vec![i(0)]), i(1));
    let problem = Expr::system(vec![ode_eq(dy(1), y()), ic]);
    let answer = particular_answer(ode_eq(y(), mul(vec![i(2), pow(e(), x())])));
    assert_eq!(
        Some(VerifyFailure::OdeIvpMismatch),
        check(
            &problem,
            &answer,
            Obligation::OdeCheck {
                form: OdeForm::Particular
            },
            ode_relation(&answer),
            vec![],
            Confidence::Proved
        )
    );
}

#[test]
fn ode_particular_wrong_derivative_ic_rejected() {
    let ic = Expr::rel(RelOp::Eq, Expr::func_call(sid("y"), 1, vec![i(0)]), i(5));
    let problem = Expr::system(vec![ode_eq(dy(1), y()), ic]);
    let answer = particular_answer(ode_eq(y(), pow(e(), x())));
    assert_eq!(
        Some(VerifyFailure::OdeIvpMismatch),
        check(
            &problem,
            &answer,
            Obligation::OdeCheck {
                form: OdeForm::Particular
            },
            ode_relation(&answer),
            vec![],
            Confidence::Proved
        )
    );
}
