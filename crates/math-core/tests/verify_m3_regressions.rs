//! Regression tests for M3 verifier soundness findings (C1, M2, M3, M4, M7).
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::ast::{Constraint, Domain, Expr, FuncKind, MathConst, Obligation, VerifyFailure};
use math_core::verify::fixtures::{step, verify_diff, verify_trig_equiv};
use math_core::verify::{VerificationContext, verify_step};
use math_core::{canon, parse_protocol, to_expr};

fn expr(input: &str) -> Expr {
    to_expr(&parse_protocol(input).unwrap()).unwrap()
}

fn f1(kind: FuncKind, arg: Expr) -> Expr {
    Expr::func(kind, vec![arg])
}

fn check_guard(target: &Expr, domain: &Domain) -> Option<VerifyFailure> {
    let s = step(
        "test",
        target.clone(),
        target.clone(),
        Obligation::ExprIdentity,
    );
    let ctx = VerificationContext {
        original_problem: target,
        target_var: None,
        target_vars: &[],
        active_domain: domain,
        answer: None,
    };
    verify_step(&ctx, &s, 0).failure
}

#[test]
fn hyperbolic_pi_multiples_are_never_folded_as_circular() {
    let pi = Expr::constant(MathConst::Pi);
    let pi_over_2 = Expr::mul(vec![Expr::rat(1, 2), pi.clone()]);
    let pi_over_6 = Expr::mul(vec![Expr::rat(1, 6), pi.clone()]);
    let sqrt3_over_2 = Expr::mul(vec![Expr::rat(1, 2), f1(FuncKind::Sqrt, Expr::int(3))]);

    assert!(!verify_trig_equiv(
        &f1(FuncKind::Sinh, pi.clone()),
        &Expr::int(-1)
    ));
    assert!(!verify_trig_equiv(&f1(FuncKind::Cosh, pi), &Expr::int(-1)));
    assert!(!verify_trig_equiv(
        &f1(FuncKind::Cosh, pi_over_2),
        &Expr::int(0)
    ));
    assert!(!verify_trig_equiv(
        &f1(FuncKind::Sinh, pi_over_6),
        &sqrt3_over_2
    ));
    assert!(verify_trig_equiv(
        &f1(FuncKind::Sinh, Expr::int(0)),
        &Expr::int(0)
    ));
    assert!(verify_trig_equiv(
        &f1(FuncKind::Cosh, Expr::int(0)),
        &Expr::int(1)
    ));
}

#[test]
fn quotient_and_reciprocal_trig_special_angles_and_parity() {
    let pi = Expr::constant(MathConst::Pi);
    let pi_over_4 = Expr::mul(vec![Expr::rat(1, 4), pi.clone()]);
    let pi_over_2 = Expr::mul(vec![Expr::rat(1, 2), pi]);
    let x = Expr::sym("x");
    let neg_x = Expr::mul(vec![Expr::int(-1), x.clone()]);

    assert!(verify_trig_equiv(
        &f1(FuncKind::Tan, pi_over_4),
        &Expr::int(1)
    ));
    assert!(verify_trig_equiv(
        &f1(FuncKind::Tan, Expr::int(0)),
        &Expr::int(0)
    ));
    assert!(verify_trig_equiv(
        &f1(FuncKind::Sec, Expr::int(0)),
        &Expr::int(1)
    ));
    assert!(verify_trig_equiv(
        &f1(FuncKind::Tan, neg_x),
        &Expr::mul(vec![Expr::int(-1), f1(FuncKind::Tan, x)]),
    ));
    // Poles must fail closed, never falsely equate.
    assert!(!verify_trig_equiv(
        &f1(FuncKind::Tan, pi_over_2.clone()),
        &f1(FuncKind::Tan, pi_over_2),
    ));
    assert!(!verify_trig_equiv(
        &f1(FuncKind::Cot, Expr::int(0)),
        &f1(FuncKind::Cot, Expr::int(0)),
    ));
}

#[test]
fn zero_pythagorean_denominator_and_non_finite_constants_fail_closed() {
    let x = Expr::sym("x");
    let zero_denom = Expr::add(vec![
        Expr::pow(f1(FuncKind::Sin, x.clone()), Expr::int(2)),
        Expr::pow(f1(FuncKind::Cos, x), Expr::int(2)),
        Expr::int(-1),
    ]);
    let a = Expr::mul(vec![
        Expr::int(1),
        Expr::pow(zero_denom.clone(), Expr::int(-1)),
    ]);
    let b = Expr::mul(vec![Expr::int(2), Expr::pow(zero_denom, Expr::int(-1))]);
    assert!(!verify_trig_equiv(&a, &b));

    assert!(!verify_trig_equiv(&Expr::infinity(), &Expr::infinity()));
    assert!(!verify_trig_equiv(
        &Expr::constant(MathConst::I),
        &Expr::constant(MathConst::I),
    ));
}

#[test]
fn exp_base_unifies_e_with_e_pow_1() {
    let x = Expr::sym("x");
    let lhs = Expr::mul(vec![
        Expr::constant(MathConst::E),
        Expr::pow(Expr::constant(MathConst::E), x.clone()),
    ]);
    let rhs = Expr::pow(
        Expr::constant(MathConst::E),
        Expr::add(vec![Expr::int(1), x]),
    );
    assert!(verify_trig_equiv(&lhs, &rhs));
}

#[test]
fn diff_rejects_non_finite_constants_and_handles_unit_and_zero_powers() {
    assert!(verify_diff(&Expr::infinity(), "x").is_err());
    assert!(verify_diff(&Expr::constant(MathConst::I), "x").is_err());
    assert_eq!(
        verify_diff(&Expr::pow(Expr::sym("x"), Expr::int(1)), "x").unwrap(),
        Expr::int(1)
    );
    assert_eq!(
        verify_diff(&Expr::pow(Expr::sym("x"), Expr::int(0)), "x").unwrap(),
        Expr::int(0)
    );
}

#[test]
fn domain_check_enforces_extra_hyperbolic_and_closed_pole_guards() {
    let x = Expr::sym("x");
    let pi_over_2 = Expr::mul(vec![Expr::rat(1, 2), Expr::constant(MathConst::Pi)]);
    let active = Domain::real();

    for guarded in [
        f1(FuncKind::Coth, x.clone()),
        f1(FuncKind::Csch, x.clone()),
        f1(FuncKind::Asec, x.clone()),
        f1(FuncKind::Acsc, x.clone()),
        f1(FuncKind::Acoth, x.clone()),
        f1(FuncKind::Asech, x.clone()),
        f1(FuncKind::Acsch, x.clone()),
        f1(FuncKind::Tan, pi_over_2),
    ] {
        let failure = check_guard(&guarded, &active);
        assert!(
            matches!(failure, Some(VerifyFailure::MissingDomainGuard(_))),
            "expected MissingDomainGuard for {guarded}, got {failure:?}"
        );
    }
}

#[test]
fn canonical_constraint_shape_covers_acosh_and_asin_guards() {
    let x = Expr::sym("x");
    let acosh_x = f1(FuncKind::Acosh, x.clone());
    let mut dom = Domain::real();
    dom.insert(Constraint::NonNegative(canon(&expr("{x-1}")).unwrap()));
    assert_eq!(check_guard(&acosh_x, &dom), None);

    let asin_x = f1(FuncKind::Asin, x);
    let mut dom2 = Domain::real();
    dom2.insert(Constraint::NonNegative(canon(&expr("{1-x^2}")).unwrap()));
    assert_eq!(check_guard(&asin_x, &dom2), None);
}
