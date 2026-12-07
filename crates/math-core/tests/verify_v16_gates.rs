//! Adversarial and positive gates for the v1.6 compositional M3 obligations.
#![allow(
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::panic,
    clippy::too_many_lines
)]

mod v16_support;

use math_core::ast::{
    Confidence, Constraint, Domain, Expr, FuncKind, IntegralSubst, LimitStepKind, MathConst,
    MethodId, Obligation, SymbolId, VerifyFailure,
};
use math_core::verify::{VerificationContext, fixtures, verify_step};
use v16_support::*;

#[test]
fn trig_identity_accepts_pythagorean_parity_and_double_angle() {
    let pythagorean = add(vec![pow(sin(x()), i(2)), pow(cos(x()), i(2))]);
    assert_eq!(
        single(pythagorean.clone(), i(1), Obligation::TrigIdentity),
        None
    );
    let parity = sin(neg(x()));
    assert_eq!(
        single(parity, neg(sin(x())), Obligation::TrigIdentity),
        None
    );
    let double = mul(vec![i(2), sin(x()), cos(x())]);
    assert_eq!(
        single(double, sin(mul(vec![i(2), x()])), Obligation::TrigIdentity),
        None
    );
}

#[test]
fn trig_identity_rejects_false_and_unguarded_quotients() {
    assert_eq!(
        single(sin(x()), cos(x()), Obligation::TrigIdentity),
        Some(VerifyFailure::IdentityUnproved)
    );
    let tangent = add(vec![i(1), pow(fun(FuncKind::Tan, x()), i(2))]);
    let secant = pow(fun(FuncKind::Sec, x()), i(2));
    assert!(matches!(
        single(tangent.clone(), secant.clone(), Obligation::TrigIdentity),
        Some(VerifyFailure::MissingDomainGuard(_))
    ));
    let mut guarded = Domain::real();
    guarded.insert(Constraint::NonZero(cos(x())));
    assert_eq!(
        check(
            &tangent,
            &["x"],
            &guarded,
            None,
            tangent.clone(),
            secant,
            Obligation::TrigIdentity
        ),
        None
    );
    assert_eq!(
        single(fun(FuncKind::Ln, i(-1)), i(0), Obligation::TrigIdentity),
        Some(VerifyFailure::MissingDomainGuard(Constraint::Positive(i(
            -1
        ))))
    );
}

#[test]
fn deriv_step_lowers_formal_derivatives() {
    let body = pow(x(), i(3));
    let problem = Expr::deriv(body.clone(), None, 1);
    let before = Expr::deriv(body, Some(SymbolId::new("x")), 1);
    let good = mul(vec![i(3), pow(x(), i(2))]);
    assert_eq!(
        real(
            &problem,
            &["x"],
            before.clone(),
            good,
            Obligation::DerivStep
        ),
        None
    );
    assert_eq!(
        real(
            &problem,
            &["x"],
            before,
            mul(vec![i(2), x()]),
            Obligation::DerivStep
        ),
        Some(VerifyFailure::DerivativeMismatch)
    );
}

#[test]
fn integral_step_linearity_and_ibp() {
    let before = integral(mul(vec![i(2), x()]));
    let obligation = Obligation::IntegralStep { subst: None };
    assert_eq!(
        single(before.clone(), pow(x(), i(2)), obligation.clone()),
        None
    );
    assert_eq!(
        single(before, pow(x(), i(3)), obligation),
        Some(VerifyFailure::AntiderivativeMismatch)
    );
}

#[test]
fn integral_step_forward_and_backward_substitution() {
    let forward_before = integral(mul(vec![i(2), x(), cos(pow(x(), i(2)))]));
    let u_integral = Expr::integral(cos(u()), Some(SymbolId::new("u")), None);
    let forward = Obligation::IntegralStep {
        subst: Some(IntegralSubst::Forward {
            var: SymbolId::new("u"),
            expr: pow(x(), i(2)),
        }),
    };
    assert_eq!(
        single(forward_before.clone(), u_integral.clone(), forward.clone()),
        None
    );
    let wrong = Expr::integral(sin(u()), Some(SymbolId::new("u")), None);
    assert_eq!(
        single(forward_before.clone(), wrong, forward),
        Some(VerifyFailure::AntiderivativeMismatch)
    );
    let backward = Obligation::IntegralStep {
        subst: Some(IntegralSubst::Backward {
            var: SymbolId::new("u"),
            expr: pow(x(), i(2)),
        }),
    };
    assert_eq!(
        real(
            &u_integral.clone(),
            &["u"],
            u_integral,
            forward_before,
            backward
        ),
        None
    );
}

#[test]
fn antiderivative_back_subst_is_a_terminal_answer() {
    let problem = Expr::integral(
        mul(vec![i(2), x(), sin(pow(x(), i(2)))]),
        Some(SymbolId::new("x")),
        None,
    );
    let before = neg(cos(u()));
    let after = neg(cos(pow(x(), i(2))));
    let obligation = Obligation::AntiderivativeBackSubst {
        var: SymbolId::new("u"),
        expr: pow(x(), i(2)),
    };
    let answer = fixtures::antiderivative(after.clone(), "x", "C");
    let step = fixtures::step("back_subst", before.clone(), after, obligation.clone());
    assert_eq!(
        run(&problem, &["x"], &Domain::real(), Some(&answer), &step),
        None
    );
    let bad = fixtures::step(
        "back_subst",
        before,
        neg(sin(pow(x(), i(2)))),
        obligation.clone(),
    );
    assert_eq!(
        run(&problem, &["x"], &Domain::real(), Some(&answer), &bad),
        Some(VerifyFailure::AntiderivativeMismatch)
    );
    let u_integral = Expr::integral(sin(u()), Some(SymbolId::new("u")), None);
    let forward = fixtures::step(
        "subst_fwd",
        problem.clone(),
        u_integral.clone(),
        Obligation::IntegralStep {
            subst: Some(IntegralSubst::Forward {
                var: SymbolId::new("u"),
                expr: pow(x(), i(2)),
            }),
        },
    );
    let eval_u = fixtures::step(
        "int_u",
        u_integral,
        neg(cos(u())),
        Obligation::IntegralStep { subst: None },
    );
    let audit_step = fixtures::step(
        "back_subst",
        neg(cos(u())),
        neg(cos(pow(x(), i(2)))),
        obligation,
    );
    let answer = fixtures::antiderivative(neg(cos(pow(x(), i(2)))), "x", "C");
    let solution = fixtures::solution(
        problem,
        MethodId::IntegralSubstitution,
        vec![forward, eval_u, audit_step],
        answer,
        Vec::new(),
        Domain::real(),
    );
    assert!(math_core::verify::verify(&solution).passed());
}

#[test]
fn ftc_eval_bar_checks_primitive_and_endpoints() {
    let before = Expr::integral(pow(x(), i(2)), Some(SymbolId::new("x")), Some((i(0), i(1))));
    let bar = Expr::eval_bar(
        div(pow(x(), i(3)), i(3)),
        Some(SymbolId::new("x")),
        i(0),
        i(1),
    );
    assert_eq!(
        single(before.clone(), bar.clone(), Obligation::FtcEvalBar),
        None
    );
    assert_eq!(
        single(before, Expr::rat(1, 3), Obligation::FtcEvalBar),
        Some(VerifyFailure::DefiniteIntegralMismatch)
    );
    assert_eq!(
        single(bar.clone(), Expr::rat(1, 3), Obligation::FtcEvalBar),
        None
    );
    assert_eq!(
        single(bar, Expr::rat(1, 4), Obligation::FtcEvalBar),
        Some(VerifyFailure::DefiniteIntegralMismatch)
    );
}

#[test]
fn limit_step_algebraic_and_lhopital() {
    let before = limit(
        div(add(vec![pow(x(), i(2)), i(-1)]), add(vec![x(), i(-1)])),
        i(1),
    );
    let after = limit(add(vec![x(), i(1)]), i(1));
    assert_eq!(
        single(
            before.clone(),
            after,
            Obligation::LimitStep {
                kind: LimitStepKind::Algebraic
            }
        ),
        None
    );
    let wrong = limit(add(vec![x(), i(2)]), i(1));
    assert_eq!(
        single(
            before,
            wrong,
            Obligation::LimitStep {
                kind: LimitStepKind::Algebraic
            }
        ),
        Some(VerifyFailure::LimitMismatch)
    );
    let lhopital = limit(div(sin(x()), x()), i(0));
    assert_eq!(
        single(
            lhopital,
            limit(cos(x()), i(0)),
            Obligation::LimitStep {
                kind: LimitStepKind::LHopital
            }
        ),
        None
    );
}

#[test]
fn limit_step_substitution_and_exp_log_lift() {
    let before = limit(div(sin(x()), x()), i(0));
    let with_u = Expr::limit(
        div(sin(u()), u()),
        Some(SymbolId::new("u")),
        i(0),
        math_core::ast::LimitDir::Both,
    );
    let subst = LimitStepKind::Subst {
        var: SymbolId::new("u"),
        expr: x(),
    };
    assert_eq!(
        single(before, with_u, Obligation::LimitStep { kind: subst }),
        None
    );
    let power = limit(pow(add(vec![i(1), x()]), div(i(1), x())), i(0));
    let lifted = pow(
        Expr::constant(MathConst::E),
        limit(
            mul(vec![
                div(i(1), x()),
                fun(FuncKind::Ln, add(vec![i(1), x()])),
            ]),
            i(0),
        ),
    );
    assert_eq!(
        single(
            power,
            lifted,
            Obligation::LimitStep {
                kind: LimitStepKind::ExpLogLift
            }
        ),
        None
    );
}

#[test]
fn infinity_quotient_limit_is_proved() {
    let body = div(pow(Expr::constant(MathConst::E), x()), pow(x(), i(2)));
    let problem = limit(body, Expr::infinity());
    let answer = fixtures::diverges(math_core::ast::DivergenceKind::PosInfinity);
    let step = fixtures::step("limit", problem.clone(), i(0), Obligation::LimitCheck);
    let var = SymbolId::new("x");
    let vars = [var.clone()];
    let domain = Domain::real();
    let ctx = VerificationContext::new(&problem, Some(&var), &vars, &domain, Some(&answer));
    let report = verify_step(&ctx, &step, 0);
    assert_eq!(report.failure, None);
    assert_eq!(report.confidence, Some(Confidence::Proved));
}
