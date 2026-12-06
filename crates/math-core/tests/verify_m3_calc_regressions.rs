//! Regression tests for M3-04 blind review soundness fixes (C1-C4, M1, M2, M4, M7, M8).
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::ast::{
    Answer, Confidence, DivergenceKind, Domain, Expr, FuncKind, LimitDir, MathConst, MethodId,
    Obligation, VerifyFailure,
};
use math_core::verify::fixtures::{
    alternative, antiderivative, diverges, expression_answer, solution, step,
    verify_interior_discontinuity,
};
use math_core::verify::{VerificationContext, verify, verify_step};

fn i(v: i64) -> Expr {
    Expr::int(v)
}
fn x() -> Expr {
    Expr::sym("x")
}
fn add(items: Vec<Expr>) -> Expr {
    Expr::add(items)
}
fn mul(items: Vec<Expr>) -> Expr {
    Expr::mul(items)
}
fn pow(base: Expr, exp: Expr) -> Expr {
    Expr::pow(base, exp)
}
fn div(num: Expr, den: Expr) -> Expr {
    mul(vec![num, pow(den, i(-1))])
}
fn f1(kind: FuncKind, arg: Expr) -> Expr {
    Expr::func(kind, vec![arg])
}

fn check(
    problem: &Expr,
    answer: &Answer,
    obligation: Obligation,
    after: Expr,
    args: Vec<Expr>,
    confidence: Confidence,
) -> Option<VerifyFailure> {
    let domain = Domain::real();
    let mut s = step("calc", problem.clone(), after, obligation);
    s.confidence = confidence;
    s.args = args;
    let ctx = VerificationContext {
        original_problem: problem,
        target_var: None,
        target_vars: &[],
        active_domain: &domain,
        answer: Some(answer),
    };
    verify_step(&ctx, &s, 0).failure
}

#[test]
fn c1_rational_limit_with_surd_denominator_rejects_wrong_rational_ratio() {
    let lead = add(vec![i(1), f1(FuncKind::Sqrt, i(2))]);
    let body = div(x(), add(vec![mul(vec![lead.clone(), x()]), i(1)]));
    let problem = Expr::limit(body, None, Expr::infinity(), LimitDir::Both);
    // Bogus claim `1` must be rejected!
    assert_eq!(
        check(
            &problem,
            &expression_answer(i(1)),
            Obligation::LimitCheck,
            i(1),
            vec![],
            Confidence::Proved,
        ),
        Some(VerifyFailure::LimitMismatch)
    );
    // Exact `1/(1 + sqrt(2))` = `sqrt(2) - 1` must be Proved!
    let exact = add(vec![f1(FuncKind::Sqrt, i(2)), i(-1)]);
    assert_eq!(
        check(
            &problem,
            &expression_answer(exact.clone()),
            Obligation::LimitCheck,
            exact,
            vec![],
            Confidence::Proved,
        ),
        None
    );
}

#[test]
fn c2_lhopital_rejects_decimal_approximation_as_proved() {
    let pi = Expr::constant(MathConst::Pi);
    let body = div(f1(FuncKind::Sin, mul(vec![pi, x()])), x());
    let problem = Expr::limit(body, None, i(0), LimitDir::Both);
    let approx = Expr::rat(314_159_265_358_979, 100_000_000_000_000);
    // Must NEVER pass as Confidence::Proved!
    assert_eq!(
        check(
            &problem,
            &expression_answer(approx.clone()),
            Obligation::LimitCheck,
            approx,
            vec![],
            Confidence::Proved,
        ),
        Some(VerifyFailure::FalseProvedDowngrade)
    );
}

#[test]
fn c3_improper_lower_endpoint_divergence_respects_sign_and_indeterminates() {
    // ∫_0^1 1/x dx = ln(1) - ln(0+) = 0 - (-∞) = +∞
    let p1 = Expr::integral(div(i(1), x()), None, Some((i(0), i(1))));
    let ln_x = vec![f1(FuncKind::Ln, x())];
    assert_eq!(
        check(
            &p1,
            &diverges(DivergenceKind::PosInfinity),
            Obligation::DefiniteIntegralCheck,
            Expr::infinity(),
            ln_x.clone(),
            Confidence::Numeric,
        ),
        None
    );
    assert_eq!(
        check(
            &p1,
            &diverges(DivergenceKind::NegInfinity),
            Obligation::DefiniteIntegralCheck,
            Expr::neg_infinity(),
            ln_x,
            Confidence::Numeric,
        ),
        Some(VerifyFailure::DefiniteIntegralMismatch)
    );
    // ∫_{-∞}^∞ x dx has F(+∞) - F(-∞) = +∞ - (+∞) -> DoesNotExist, NOT PosInfinity!
    let p2 = Expr::integral(x(), None, Some((Expr::neg_infinity(), Expr::infinity())));
    let half_x2 = vec![mul(vec![Expr::rat(1, 2), pow(x(), i(2))])];
    assert_eq!(
        check(
            &p2,
            &diverges(DivergenceKind::PosInfinity),
            Obligation::DefiniteIntegralCheck,
            Expr::infinity(),
            half_x2.clone(),
            Confidence::Numeric,
        ),
        Some(VerifyFailure::DefiniteIntegralMismatch)
    );
    assert_eq!(
        check(
            &p2,
            &diverges(DivergenceKind::DoesNotExist),
            Obligation::DefiniteIntegralCheck,
            i(0),
            half_x2,
            Confidence::Numeric,
        ),
        None
    );
}

#[test]
fn c4_forged_step_args_cannot_bypass_invalid_antiderivative_after() {
    let problem = Expr::integral(f1(FuncKind::Sin, x()), None, None);
    let wrong_after = f1(FuncKind::Cos, x());
    let valid_arg = mul(vec![i(-1), f1(FuncKind::Cos, x())]);
    assert_eq!(
        check(
            &problem,
            &antiderivative(wrong_after.clone(), "x", "C"),
            Obligation::AntiderivativeCheck,
            wrong_after,
            vec![valid_arg],
            Confidence::Proved,
        ),
        Some(VerifyFailure::AntiderivativeMismatch)
    );
}

#[test]
fn m1_exact_area_proves_when_polynomial_has_roots_outside_interval() {
    // ∫_1^2 |x| dx = 3/2 (root 0 lies outside (1, 2))
    let p1 = Expr::integral(x(), None, Some((i(1), i(2))));
    let f1_prim = vec![mul(vec![Expr::rat(1, 2), pow(x(), i(2))])];
    assert_eq!(
        check(
            &p1,
            &expression_answer(Expr::rat(3, 2)),
            Obligation::AreaCheck,
            Expr::rat(3, 2),
            f1_prim,
            Confidence::Proved,
        ),
        None
    );
    // ∫_0^2 |x^2 - 1| dx = 2 (root -1 outside, root 1 inside)
    let p2 = Expr::integral(add(vec![pow(x(), i(2)), i(-1)]), None, Some((i(0), i(2))));
    let f2_prim = vec![add(vec![
        mul(vec![Expr::rat(1, 3), pow(x(), i(3))]),
        mul(vec![i(-1), x()]),
    ])];
    assert_eq!(
        check(
            &p2,
            &expression_answer(i(2)),
            Obligation::AreaCheck,
            i(2),
            f2_prim,
            Confidence::Proved,
        ),
        None
    );
}

#[test]
fn m2_unbounded_non_poly_pole_and_negative_slope_trig_pole_detected() {
    // 1 / (e^x - 1) has a pole at x = 0 inside (-1, ∞)
    let exp_pole = div(
        i(1),
        add(vec![pow(Expr::constant(MathConst::E), x()), i(-1)]),
    );
    let p = Expr::integral(exp_pole, None, Some((i(-1), Expr::infinity())));
    assert_eq!(
        check(
            &p,
            &expression_answer(i(1)),
            Obligation::DefiniteIntegralCheck,
            i(1),
            vec![],
            Confidence::Numeric,
        ),
        Some(VerifyFailure::DefiniteIntegralDiscontinuity)
    );
    // tan(-x) has a pole at x = pi/2 inside (0, pi)
    let tan_neg = f1(FuncKind::Tan, mul(vec![i(-1), x()]));
    assert!(verify_interior_discontinuity(
        &tan_neg,
        "x",
        0.0,
        std::f64::consts::PI
    ));
}

#[test]
fn m4_and_reversed_bounds_definite_integral_and_step_after_check() {
    let p = Expr::integral(pow(x(), i(2)), None, Some((i(2), i(0))));
    // Reversed bounds ∫_2^0 x^2 dx = -8/3 passes!
    assert_eq!(
        check(
            &p,
            &expression_answer(Expr::rat(-8, 3)),
            Obligation::DefiniteIntegralCheck,
            Expr::rat(-8, 3),
            vec![div(pow(x(), i(3)), i(3))],
            Confidence::Proved,
        ),
        None
    );
    // M4: wrong step.after must fail even if ctx.answer is right!
    assert_eq!(
        check(
            &p,
            &expression_answer(Expr::rat(-8, 3)),
            Obligation::DefiniteIntegralCheck,
            Expr::rat(8, 3),
            vec![div(pow(x(), i(3)), i(3))],
            Confidence::Proved,
        ),
        Some(VerifyFailure::DefiniteIntegralMismatch)
    );
}

#[test]
fn m7_primary_proved_survives_numeric_alternative_while_forged_alt_fails() {
    let problem = Expr::integral(pow(x(), i(2)), None, Some((i(0), i(1))));
    let ans = expression_answer(Expr::rat(1, 3));
    let mut proved_step = step(
        "int_def",
        problem.clone(),
        Expr::rat(1, 3),
        Obligation::DefiniteIntegralCheck,
    );
    proved_step.args = vec![div(pow(x(), i(3)), i(3))];
    let mut num_step = step(
        "int_def_num",
        problem.clone(),
        Expr::rat(1, 3),
        Obligation::DefiniteIntegralCheck,
    );
    num_step.confidence = Confidence::Numeric;

    let mut alt_honest = alternative(
        MethodId::IntegralDefinite,
        vec![num_step.clone()],
        ans.clone(),
        Domain::real(),
    );
    alt_honest.confidence = Confidence::Numeric;
    let sol = solution(
        problem.clone(),
        MethodId::IntegralDefinite,
        vec![proved_step.clone()],
        ans.clone(),
        vec![alt_honest],
        Domain::real(),
    );
    assert!(verify(&sol).passed(), "{:?}", verify(&sol));

    // Forged alternative claiming Proved with Numeric step must fail!
    let mut alt_forged = alternative(
        MethodId::IntegralDefinite,
        vec![num_step],
        ans.clone(),
        Domain::real(),
    );
    alt_forged.confidence = Confidence::Proved;
    let sol2 = solution(
        problem,
        MethodId::IntegralDefinite,
        vec![proved_step],
        ans,
        vec![alt_forged],
        Domain::real(),
    );
    let rep = verify(&sol2);
    assert!(!rep.passed());
    assert!(
        rep.alternative_reports[0]
            .cross_step_failures
            .contains(&VerifyFailure::FalseProvedDowngrade)
    );
}
