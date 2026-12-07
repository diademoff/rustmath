//! Adversarial soundness gates for the v1.6 compositional M3 verifiers.
#![allow(
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::panic,
    clippy::too_many_lines
)]

mod v16_support;

use math_core::ast::{
    Answer, Confidence, Constraint, DivergenceKind, Domain, Expr, FuncKind, IntegralSubst,
    LimitDir, LimitStepKind, MathConst, MethodId, Obligation, SymbolId, VerifyFailure,
};
use math_core::verify::{VerificationContext, fixtures, verify_step};
use v16_support::*;

#[test]
fn positive_implication_rejects_square_with_negative_summand() {
    // `x^2 - 100 + 1` has both `x^2` and `+1`, yet is negative at `x = 0`.
    let bad_arg = add(vec![pow(x(), i(2)), i(-100), i(1)]);
    let expr = fun(FuncKind::Ln, bad_arg);
    let step = fixtures::conclusion("v16", expr.clone(), expr.clone(), Obligation::TrigIdentity);
    assert!(matches!(
        run(&expr, &["x"], &Domain::real(), None, &step),
        Some(VerifyFailure::MissingDomainGuard(_))
    ));
}

#[test]
fn forward_subst_handles_outer_scalar_and_rejects_forged_scale() {
    let before = integral(mul(vec![
        x(),
        pow(Expr::constant(MathConst::E), pow(x(), i(2))),
    ]));
    let u_int = Expr::integral(
        pow(Expr::constant(MathConst::E), u()),
        Some(SymbolId::new("u")),
        None,
    );
    let obligation = Obligation::IntegralStep {
        subst: Some(IntegralSubst::Forward {
            var: SymbolId::new("u"),
            expr: pow(x(), i(2)),
        }),
    };
    let good = mul(vec![Expr::rat(1, 2), u_int.clone()]);
    assert_eq!(single(before.clone(), good, obligation.clone()), None);
    let forged_scale = mul(vec![i(999), u_int.clone()]);
    assert_eq!(
        single(before.clone(), forged_scale, obligation.clone()),
        Some(VerifyFailure::AntiderivativeMismatch)
    );
    let forged_term = add(vec![mul(vec![Expr::rat(1, 2), u_int]), pow(x(), i(2))]);
    assert_eq!(
        single(before, forged_term, obligation),
        Some(VerifyFailure::AntiderivativeMismatch)
    );
}

#[test]
fn antiderivative_back_subst_rejects_non_integral_and_expr_answer() {
    let bad_problem = i(0);
    let step = fixtures::step(
        "back_subst",
        u(),
        pow(x(), i(2)),
        Obligation::AntiderivativeBackSubst {
            var: SymbolId::new("u"),
            expr: pow(x(), i(2)),
        },
    );
    assert_eq!(
        run(&bad_problem, &["x"], &Domain::real(), None, &step),
        Some(VerifyFailure::AntiderivativeMismatch)
    );
    let problem = integral(mul(vec![i(2), x()]));
    let sol = fixtures::solution(
        problem,
        MethodId::IntegralSubstitution,
        vec![step],
        Answer::Expr(pow(x(), i(2))),
        Vec::new(),
        Domain::real(),
    );
    assert!(!math_core::verify::verify(&sol).passed());
}

#[test]
fn ftc_eval_bar_rejects_wrong_var_and_interior_discontinuity() {
    let before = Expr::integral(pow(x(), i(2)), Some(SymbolId::new("x")), Some((i(0), i(1))));
    let wrong_var = Expr::eval_bar(
        div(pow(x(), i(3)), i(3)),
        Some(SymbolId::new("y")),
        i(0),
        i(1),
    );
    assert_eq!(
        single(before, wrong_var, Obligation::FtcEvalBar),
        Some(VerifyFailure::DefiniteIntegralMismatch)
    );
    let singular = Expr::integral(
        div(i(1), x()),
        Some(SymbolId::new("x")),
        Some((i(-1), i(1))),
    );
    let bar = Expr::eval_bar(
        fun(FuncKind::Ln, fun(FuncKind::Abs, x())),
        Some(SymbolId::new("x")),
        i(-1),
        i(1),
    );
    assert_eq!(
        single(singular, bar, Obligation::FtcEvalBar),
        Some(VerifyFailure::DefiniteIntegralDiscontinuity)
    );
}

#[test]
fn limit_lhopital_subst_and_exp_log_soundness() {
    let lh_before = limit(div(sin(x()), x()), i(0));
    let lh_wrong_point = limit(cos(x()), i(5));
    assert_eq!(
        single(
            lh_before.clone(),
            lh_wrong_point,
            Obligation::LimitStep {
                kind: LimitStepKind::LHopital
            }
        ),
        Some(VerifyFailure::LimitMismatch)
    );
    let lh_wrong_dir = Expr::limit(cos(x()), Some(SymbolId::new("x")), i(0), LimitDir::Right);
    assert_eq!(
        single(
            lh_before,
            lh_wrong_dir,
            Obligation::LimitStep {
                kind: LimitStepKind::LHopital
            }
        ),
        Some(VerifyFailure::LimitMismatch)
    );
    // `u = x^2` maps `x -> 2` to `u -> 4`, NOT `u -> 2`.
    let subst_before = limit(fun(FuncKind::Sin, pow(x(), i(2))), i(2));
    let subst_good = Expr::limit(sin(u()), Some(SymbolId::new("u")), i(4), LimitDir::Both);
    let subst_bad = Expr::limit(sin(u()), Some(SymbolId::new("u")), i(2), LimitDir::Both);
    let kind = LimitStepKind::Subst {
        var: SymbolId::new("u"),
        expr: pow(x(), i(2)),
    };
    assert_eq!(
        single(
            subst_before.clone(),
            subst_good,
            Obligation::LimitStep { kind: kind.clone() }
        ),
        None
    );
    assert_eq!(
        single(subst_before, subst_bad, Obligation::LimitStep { kind }),
        Some(VerifyFailure::LimitMismatch)
    );
    // Negative base in `ExpLogLift` must be rejected.
    let neg_base = limit(pow(add(vec![i(-2), x()]), div(i(1), x())), i(0));
    let lifted = pow(
        Expr::constant(MathConst::E),
        limit(
            mul(vec![
                div(i(1), x()),
                fun(FuncKind::Ln, add(vec![i(-2), x()])),
            ]),
            i(0),
        ),
    );
    assert_eq!(
        single(
            neg_base,
            lifted,
            Obligation::LimitStep {
                kind: LimitStepKind::ExpLogLift
            }
        ),
        Some(VerifyFailure::LimitMismatch)
    );
}

#[test]
fn infinity_classifier_preserves_signs_and_rejects_false_limits() {
    let var = SymbolId::new("x");
    let vars = [var.clone()];
    let domain = Domain::real();
    // `-e^x / x^2 -> -inf`, MUST reject `+inf`.
    let neg_exp = limit(
        div(neg(pow(Expr::constant(MathConst::E), x())), pow(x(), i(2))),
        Expr::infinity(),
    );
    let pos_inf = fixtures::diverges(DivergenceKind::PosInfinity);
    let neg_inf = fixtures::diverges(DivergenceKind::NegInfinity);
    let step = fixtures::step("limit", neg_exp.clone(), i(0), Obligation::LimitCheck);
    let bad_ctx = VerificationContext::new(&neg_exp, Some(&var), &vars, &domain, Some(&pos_inf));
    assert_ne!(verify_step(&bad_ctx, &step, 0).failure, None);
    let good_ctx = VerificationContext::new(&neg_exp, Some(&var), &vars, &domain, Some(&neg_inf));
    let report = verify_step(&good_ctx, &step, 0);
    assert_eq!(report.failure, None);
    assert_eq!(report.confidence, Some(Confidence::Proved));
    // `5 + 1/x -> 5`, MUST reject `0`.
    let shifted = limit(add(vec![i(5), div(i(1), x())]), Expr::infinity());
    let zero_ans = Answer::Expr(i(0));
    let zero_step = fixtures::step("limit", shifted.clone(), i(0), Obligation::LimitCheck);
    let ctx = VerificationContext::new(&shifted, Some(&var), &vars, &domain, Some(&zero_ans));
    assert_ne!(verify_step(&ctx, &zero_step, 0).failure, None);
    // `x*ln(x) / x -> +inf`, MUST reject `0`.
    let log_ratio = limit(
        div(mul(vec![x(), fun(FuncKind::Ln, x())]), x()),
        Expr::infinity(),
    );
    let log_step = fixtures::step("limit", log_ratio.clone(), i(0), Obligation::LimitCheck);
    let ctx = VerificationContext::new(&log_ratio, Some(&var), &vars, &domain, Some(&zero_ans));
    assert_ne!(verify_step(&ctx, &log_step, 0).failure, None);
}

#[test]
fn trig_cofunction_and_radical_conjugate_and_abs_deriv_guard() {
    let cofun = sin(add(vec![
        mul(vec![Expr::rat(1, 2), Expr::constant(MathConst::Pi)]),
        neg(x()),
    ]));
    assert_eq!(single(cofun, cos(x()), Obligation::TrigIdentity), None);
    // Conjugate radical limit `(sqrt(9+x)-3)/x -> 1/(sqrt(9+x)+3)` at `x = 0`.
    let before = limit(
        div(
            add(vec![fun(FuncKind::Sqrt, add(vec![i(9), x()])), i(-3)]),
            x(),
        ),
        i(0),
    );
    let after = limit(
        div(
            i(1),
            add(vec![fun(FuncKind::Sqrt, add(vec![i(9), x()])), i(3)]),
        ),
        i(0),
    );
    assert_eq!(
        single(
            before,
            after,
            Obligation::LimitStep {
                kind: LimitStepKind::Algebraic
            }
        ),
        None
    );
    // `d/dx(abs(x)) -> sign(x)` requires `NonZero(x)`.
    let abs_deriv = Expr::deriv(fun(FuncKind::Abs, x()), Some(SymbolId::new("x")), 1);
    let sign_x = fun(FuncKind::Sign, x());
    assert!(matches!(
        single(abs_deriv.clone(), sign_x.clone(), Obligation::DerivStep),
        Some(VerifyFailure::MissingDomainGuard(_))
    ));
    let mut guarded = Domain::real();
    guarded.insert(Constraint::NonZero(x()));
    assert_eq!(
        check(
            &abs_deriv,
            &["x"],
            &guarded,
            None,
            abs_deriv.clone(),
            sign_x,
            Obligation::DerivStep
        ),
        None
    );
}
