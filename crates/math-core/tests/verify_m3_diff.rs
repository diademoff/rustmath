//! Independent M3 differentiation and trig/hyperbolic equivalence coverage.
#![allow(clippy::too_many_lines)]

use math_core::ast::{
    Constraint, Domain, Expr, FuncKind, MathConst, Obligation, RelOp, VerifyFailure,
};
use math_core::verify::fixtures::{self, verify_diff, verify_diff_n, verify_trig_equiv};
use math_core::verify::{VerificationContext, verify_step};

macro_rules! zero_arg {
    ($($name:ident => $expr:expr),* $(,)?) => {
        $(fn $name() -> Expr { $expr })*
    };
}
zero_arg!(
    x => Expr::sym("x"), y => Expr::sym("y"), b => Expr::sym("b"),
    e => Expr::constant(MathConst::E), pi => Expr::constant(MathConst::Pi),
);
fn i(value: i64) -> Expr {
    Expr::int(value)
}
fn add(items: Vec<Expr>) -> Expr {
    Expr::add(items)
}
fn mul(items: Vec<Expr>) -> Expr {
    Expr::mul(items)
}
fn pow(base: Expr, exponent: Expr) -> Expr {
    Expr::pow(base, exponent)
}
fn neg(expr: Expr) -> Expr {
    mul(vec![i(-1), expr])
}
fn div(numerator: Expr, denominator: Expr) -> Expr {
    mul(vec![numerator, pow(denominator, i(-1))])
}
fn sq(expr: Expr) -> Expr {
    pow(expr, i(2))
}
fn sqrt(expr: Expr) -> Expr {
    Expr::func(FuncKind::Sqrt, vec![expr])
}
fn abs(expr: Expr) -> Expr {
    Expr::func(FuncKind::Abs, vec![expr])
}
fn angle(num: i64, den: i64) -> Expr {
    mul(vec![Expr::rat(num, den), pi()])
}
fn one_minus_square(expr: Expr) -> Expr {
    add(vec![i(1), mul(vec![i(-1), sq(expr)])])
}
fn square_shift(expr: Expr, offset: i64) -> Expr {
    add(vec![sq(expr), i(offset)])
}
macro_rules! unary {
    ($($name:ident => $kind:ident),* $(,)?) => {
        $(fn $name(argument: Expr) -> Expr {
            Expr::func(FuncKind::$kind, vec![argument])
        })*
    };
}
unary!(
    sin => Sin, cos => Cos, tan => Tan, cot => Cot, sec => Sec, csc => Csc,
    asin => Asin, acos => Acos, atan => Atan, acot => Acot, asec => Asec, acsc => Acsc,
    sinh => Sinh, cosh => Cosh, tanh => Tanh, coth => Coth, sech => Sech, csch => Csch,
    asinh => Asinh, acosh => Acosh, atanh => Atanh, acoth => Acoth, asech => Asech,
    acsch => Acsch, sign => Sign,
);
#[allow(clippy::unwrap_used)]
fn d(expr: Expr) -> Expr {
    verify_diff(&expr, "x").unwrap()
}
#[allow(clippy::unwrap_used)]
fn dn(expr: Expr, order: u8) -> Expr {
    verify_diff_n(&expr, "x", order).unwrap()
}
macro_rules! same_tests {
    ($($name:ident: $actual:expr => $expected:expr;)*) => {
        $(
            #[test]
            fn $name() {
                assert!(verify_trig_equiv(&$actual, &$expected));
            }
        )*
    };
}
macro_rules! different_tests {
    ($($name:ident: $left:expr, $right:expr;)*) => {
        $(
            #[test]
            fn $name() {
                assert!(!verify_trig_equiv(&$left, &$right));
            }
        )*
    };
}

// ---- Basic rules -------------------------------------------------------
same_tests! {
    diff_int: d(i(7)) => i(0);
    diff_rat: d(Expr::rat(2, 3)) => i(0);
    diff_pi: d(pi()) => i(0);
    diff_other_symbol: d(y()) => i(0);
    diff_symbol: d(x()) => i(1);
    diff_sum: d(add(vec![sq(x()), x(), i(3)])) => add(vec![mul(vec![i(2), x()]), i(1)]);
    diff_difference: d(add(vec![sq(x()), neg(x())])) => add(vec![mul(vec![i(2), x()]), i(-1)]);
    diff_product_two: d(mul(vec![x(), sin(x())])) => add(vec![sin(x()), mul(vec![x(), cos(x())])]);
    diff_reciprocal: d(div(i(1), x())) => neg(div(i(1), sq(x())));
    diff_quotient: d(div(x(), add(vec![x(), i(1)]))) => div(i(1), sq(add(vec![x(), i(1)])));
    diff_chain_sine_square: d(sin(sq(x()))) => mul(vec![i(2), x(), cos(sq(x()))]);
    diff_chain_log_sine: d(Expr::ln(sin(x()))) => div(cos(x()), sin(x()));
    diff_power_cubic: d(pow(x(), i(3))) => mul(vec![i(3), sq(x())]);
    diff_power_negative: d(pow(x(), i(-2))) => mul(vec![i(-2), pow(x(), i(-3))]);
    diff_power_chain: d(pow(add(vec![x(), i(1)]), i(4))) => mul(vec![i(4), pow(add(vec![x(), i(1)]), i(3))]);
    diff_exponential: d(pow(e(), x())) => pow(e(), x());
    diff_exponential_chain: d(pow(e(), mul(vec![i(2), x()]))) => mul(vec![i(2), pow(e(), mul(vec![i(2), x()]))]);
    diff_exponential_symbol_base: d(pow(b(), x())) => mul(vec![pow(b(), x()), Expr::ln(b())]);
    diff_sqrt: d(sqrt(x())) => div(i(1), mul(vec![i(2), sqrt(x())]));
    diff_root: d(Expr::root(i(3), x())) => div(pow(x(), add(vec![pow(i(3), i(-1)), i(-1)])), i(3));
    diff_abs: d(abs(x())) => sign(x());
    diff_sign: d(sign(x())) => i(0);
    diff_ln: d(Expr::ln(x())) => div(i(1), x());
    diff_log10: d(Expr::log10(x())) => div(i(1), mul(vec![x(), Expr::ln(i(10))]));
    diff_log_base: d(Expr::log(x(), b())) => div(i(1), mul(vec![x(), Expr::ln(b())]));
}

// ---- Elementary derivatives -------------------------------------------
same_tests! {
    diff_sin: d(sin(x())) => cos(x());
    diff_cos: d(cos(x())) => neg(sin(x()));
    diff_tan: d(tan(x())) => pow(cos(x()), i(-2));
    diff_cot: d(cot(x())) => neg(pow(sin(x()), i(-2)));
    diff_sec: d(sec(x())) => mul(vec![sec(x()), tan(x())]);
    diff_csc: d(csc(x())) => neg(mul(vec![csc(x()), cot(x())]));
    diff_asin: d(asin(x())) => div(i(1), sqrt(one_minus_square(x())));
    diff_acos: d(acos(x())) => neg(div(i(1), sqrt(one_minus_square(x()))));
    diff_atan: d(atan(x())) => div(i(1), square_shift(x(), 1));
    diff_acot: d(acot(x())) => neg(div(i(1), square_shift(x(), 1)));
    diff_asec: d(asec(x())) => div(i(1), mul(vec![abs(x()), sqrt(square_shift(x(), -1))]));
    diff_acsc: d(acsc(x())) => neg(div(i(1), mul(vec![abs(x()), sqrt(square_shift(x(), -1))])));
    diff_sinh: d(sinh(x())) => cosh(x());
    diff_cosh: d(cosh(x())) => sinh(x());
    diff_tanh: d(tanh(x())) => pow(cosh(x()), i(-2));
    diff_coth: d(coth(x())) => neg(pow(sinh(x()), i(-2)));
    diff_sech: d(sech(x())) => neg(mul(vec![sech(x()), tanh(x())]));
    diff_csch: d(csch(x())) => neg(mul(vec![csch(x()), coth(x())]));
    diff_asinh: d(asinh(x())) => div(i(1), sqrt(square_shift(x(), 1)));
    diff_acosh: d(acosh(x())) => div(i(1), sqrt(square_shift(x(), -1)));
    diff_atanh: d(atanh(x())) => div(i(1), one_minus_square(x()));
    diff_acoth: d(acoth(x())) => div(i(1), one_minus_square(x()));
    diff_asech: d(asech(x())) => neg(div(i(1), mul(vec![x(), sqrt(one_minus_square(x()))])));
    diff_acsch: d(acsch(x())) => neg(div(i(1), mul(vec![abs(x()), sqrt(square_shift(x(), 1))])));
}

// ---- Higher order ------------------------------------------------------
same_tests! {
    higher_sine_second_order: dn(sin(x()), 2) => neg(sin(x()));
    higher_cosine_third_order: dn(cos(x()), 3) => sin(x());
    higher_sine_fourth_order: dn(sin(x()), 4) => sin(x());
    higher_polynomial_third_order: dn(pow(x(), i(4)), 3) => mul(vec![i(24), x()]);
    higher_polynomial_sixth_order: dn(pow(x(), i(6)), 6) => i(720);
    order_zero_returns_input: dn(sq(x()), 0) => sq(x());
}

#[test]
fn diff_product_three() {
    let expression = mul(vec![x(), sq(x()), sin(x())]);
    let expected = add(vec![
        mul(vec![sq(x()), sin(x())]),
        mul(vec![x(), sq(x()), cos(x())]),
        mul(vec![i(2), sq(x()), sin(x())]),
    ]);
    assert!(verify_trig_equiv(&d(expression), &expected));
}
#[test]
fn diff_logarithmic_rule() {
    let expression = pow(x(), x());
    let expected = mul(vec![expression.clone(), add(vec![Expr::ln(x()), i(1)])]);
    assert!(verify_trig_equiv(&d(expression), &expected));
}
#[test]
fn order_budget_is_reported() {
    assert!(verify_diff_n(&x(), "x", 7).is_err());
}
#[test]
fn unsupported_nodes_are_reported() {
    assert!(verify_diff(&Expr::rel(RelOp::Eq, x(), i(0)), "x").is_err());
    assert!(verify_diff(&Expr::deriv(x(), None, 1), "x").is_err());
}

// ---- Identities --------------------------------------------------------
same_tests! {
    identity_pythagorean: add(vec![sq(sin(x())), sq(cos(x()))]) => i(1);
    identity_pythagorean_variant: one_minus_square(cos(x())) => sq(sin(x()));
    identity_tangent_ratio: tan(x()) => div(sin(x()), cos(x()));
    identity_cotangent_ratio: cot(x()) => div(cos(x()), sin(x()));
    identity_tangent_secant: add(vec![i(1), sq(tan(x()))]) => sq(sec(x()));
    identity_secant_reciprocal: sq(sec(x())) => div(i(1), sq(cos(x())));
    identity_cotangent_cosecant: add(vec![i(1), sq(cot(x()))]) => sq(csc(x()));
    identity_hyperbolic_pythagorean: add(vec![sq(cosh(x())), neg(sq(sinh(x())))]) => i(1);
    identity_hyperbolic_tangent: add(vec![i(1), neg(sq(tanh(x())))]) => sq(sech(x()));
    identity_hyperbolic_tangent_ratio: tanh(x()) => div(sinh(x()), cosh(x()));
    identity_hyperbolic_sech: sq(sech(x())) => div(i(1), sq(cosh(x())));
    identity_hyperbolic_coth: add(vec![neg(i(1)), sq(coth(x()))]) => sq(csch(x()));
    identity_derivative_tangent_secant: d(tan(x())) => sq(sec(x()));
    identity_derivative_tangent_sum: d(tan(x())) => add(vec![i(1), sq(tan(x()))]);
    identity_derivative_product_difference: d(mul(vec![sin(x()), cos(x())])) => add(vec![sq(cos(x())), neg(sq(sin(x())))]);
    identity_derivative_product_cosine: d(mul(vec![sin(x()), cos(x())])) => add(vec![mul(vec![i(2), sq(cos(x()))]), i(-1)]);
    identity_sin_pi_six: sin(angle(1, 6)) => Expr::rat(1, 2);
    identity_cos_pi_three: cos(angle(1, 3)) => Expr::rat(1, 2);
    identity_sin_pi_two: sin(angle(1, 2)) => i(1);
    identity_cos_pi: cos(pi()) => i(-1);
    identity_sin_three_pi_two: sin(angle(3, 2)) => i(-1);
    identity_cos_pi_four: cos(angle(1, 4)) => mul(vec![Expr::rat(1, 2), sqrt(i(2))]);
    identity_parity_sine: sin(neg(x())) => neg(sin(x()));
    identity_parity_cosine: cos(neg(x())) => cos(x());
    identity_parity_sinh: sinh(neg(x())) => neg(sinh(x()));
    identity_parity_cosh: cosh(neg(x())) => cosh(x());
    identity_exp_product: mul(vec![pow(e(), x()), pow(e(), y())]) => pow(e(), add(vec![x(), y()]));
    identity_exp_nested: pow(pow(e(), x()), i(2)) => pow(e(), mul(vec![i(2), x()]));
    identity_zero_sin: sin(i(0)) => i(0);
    identity_zero_cos: cos(i(0)) => i(1);
    identity_zero_sinh: sinh(i(0)) => i(0);
    identity_zero_cosh: cosh(i(0)) => i(1);
}

// ---- Negative cases ----------------------------------------------------
different_tests! {
    negative_sine_is_not_cosine: sin(x()), cos(x());
    negative_pythagorean_sign: add(vec![sq(sin(x())), neg(sq(cos(x())))]), i(1);
    negative_missing_chain_factor: d(sin(sq(x()))), cos(sq(x()));
    negative_tangent_identity: add(vec![i(1), sq(tan(x()))]), sq(csc(x()));
    negative_hyperbolic_sign: add(vec![sq(cosh(x())), sq(sinh(x()))]), i(1);
    negative_secant_family: sec(x()), csc(x());
    negative_sech_family: sq(sech(x())), sq(csch(x()));
    negative_polynomial_shift: x(), add(vec![x(), i(1)]);
    negative_polynomial_degree: sq(x()), pow(x(), i(3));
    negative_cosine_sign: d(cos(x())), sin(x());
    negative_ln_sign: d(Expr::ln(x())), neg(div(i(1), x()));
}

// ---- M3 domain guards --------------------------------------------------
fn guard_failure(expr: &Expr, domain: &Domain) -> Option<VerifyFailure> {
    let step = fixtures::step(
        "domain",
        expr.clone(),
        expr.clone(),
        Obligation::ExprIdentity,
    );
    let context = VerificationContext {
        original_problem: expr,
        target_var: None,
        target_vars: &[],
        active_domain: domain,
        answer: None,
    };
    verify_step(&context, &step, 0).failure
}
fn domain_with(constraint: Constraint) -> Domain {
    let mut domain = Domain::real();
    domain.insert(constraint);
    domain
}
#[test]
fn domain_tan_requires_cosine_guard() {
    let expected = VerifyFailure::MissingDomainGuard(Constraint::NonZero(cos(x())));
    assert_eq!(guard_failure(&tan(x()), &Domain::real()), Some(expected));
}
#[test]
fn domain_tan_accepts_cosine_guard() {
    let domain = domain_with(Constraint::NonZero(cos(x())));
    assert_eq!(guard_failure(&tan(x()), &domain), None);
}
#[test]
fn domain_cot_requires_sine_guard() {
    let expected = VerifyFailure::MissingDomainGuard(Constraint::NonZero(sin(x())));
    assert_eq!(guard_failure(&cot(x()), &Domain::real()), Some(expected));
}
#[test]
fn domain_asin_requires_interior_guard() {
    let expected =
        VerifyFailure::MissingDomainGuard(Constraint::NonNegative(one_minus_square(x())));
    assert_eq!(guard_failure(&asin(x()), &Domain::real()), Some(expected));
}
#[test]
fn domain_acosh_requires_shifted_guard() {
    let expected =
        VerifyFailure::MissingDomainGuard(Constraint::NonNegative(add(vec![i(-1), x()])));
    assert_eq!(guard_failure(&acosh(x()), &Domain::real()), Some(expected));
}
#[test]
fn domain_atanh_requires_strict_guard() {
    let expected = VerifyFailure::MissingDomainGuard(Constraint::Positive(one_minus_square(x())));
    assert_eq!(guard_failure(&atanh(x()), &Domain::real()), Some(expected));
}
#[test]
fn domain_recurses_into_calculus_nodes() {
    let expression = Expr::deriv(tan(x()), None, 1);
    let expected = VerifyFailure::MissingDomainGuard(Constraint::NonZero(cos(x())));
    assert_eq!(guard_failure(&expression, &Domain::real()), Some(expected));
}
