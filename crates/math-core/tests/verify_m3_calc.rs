//! Independent M3 calculus obligation coverage, including adversarial cases.
#![allow(clippy::too_many_lines)]

use std::collections::BTreeMap;

use math_core::ast::{
    Answer, Confidence, DivergenceKind, Domain, Expr, FuncKind, LimitDir, MathConst, Obligation,
    SymbolId, VerifyFailure,
};
use math_core::verify::fixtures::{
    self, step, verify_eval_real, verify_interior_discontinuity, verify_trig_equiv,
};
use math_core::verify::{VerificationContext, verify_step};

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
fn div(numerator: Expr, denominator: Expr) -> Expr {
    mul(vec![numerator, pow(denominator, i(-1))])
}
fn neg(expr: Expr) -> Expr {
    mul(vec![i(-1), expr])
}
fn sq(expr: Expr) -> Expr {
    pow(expr, i(2))
}
fn func(kind: FuncKind, arg: Expr) -> Expr {
    Expr::func(kind, vec![arg])
}
fn x() -> Expr {
    Expr::sym("x")
}
fn e() -> Expr {
    Expr::constant(MathConst::E)
}
fn pi() -> Expr {
    Expr::constant(MathConst::Pi)
}
fn sqrt(arg: Expr) -> Expr {
    func(FuncKind::Sqrt, arg)
}
fn expr_answer(value: Expr) -> Answer {
    fixtures::expression_answer(value)
}
fn anti(value: Expr) -> Answer {
    fixtures::antiderivative(value, "x", "C")
}
fn diverges(kind: DivergenceKind) -> Answer {
    fixtures::diverges(kind)
}
fn d_problem(body: Expr) -> Expr {
    Expr::deriv(body, None, 1)
}
fn i_problem(body: Expr) -> Expr {
    Expr::integral(body, None, None)
}
fn def_problem(body: Expr, lower: Expr, upper: Expr) -> Expr {
    Expr::integral(body, None, Some((lower, upper)))
}
fn lim_problem(body: Expr, point: Expr, dir: LimitDir) -> Expr {
    Expr::limit(body, None, point, dir)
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
    let mut calc_step = step("calc", problem.clone(), after, obligation);
    calc_step.confidence = confidence;
    calc_step.args = args;
    let ctx = VerificationContext::new(problem, None, &[], &domain, Some(answer));
    verify_step(&ctx, &calc_step, 0).failure
}

macro_rules! cases {
    ($($name:ident: $p:expr, $a:expr, $o:ident, $after:expr, $args:expr, $conf:ident;)*) => {
        $(#[test] fn $name() {
            assert_eq!(None, check(&$p, &$a, Obligation::$o, $after, $args, Confidence::$conf));
        })*
    };
}
macro_rules! rejects {
    ($($name:ident: $p:expr, $a:expr, $o:ident, $after:expr, $args:expr, $failure:expr;)*) => {
        $(#[test] fn $name() {
            assert_eq!(Some($failure), check(&$p, &$a, Obligation::$o, $after, $args, Confidence::Proved));
        })*
    };
}

cases! {
    d_cube: d_problem(pow(x(), i(3))), expr_answer(mul(vec![i(3), sq(x())])), DerivativeCheck, mul(vec![i(3), sq(x())]), Vec::new(), Proved;
    d_sin: d_problem(func(FuncKind::Sin, x())), expr_answer(func(FuncKind::Cos, x())), DerivativeCheck, func(FuncKind::Cos, x()), Vec::new(), Proved;
    d_chain: d_problem(func(FuncKind::Sin, sq(x()))), expr_answer(i(0)), DerivativeCheck, mul(vec![i(2), x(), func(FuncKind::Cos, sq(x()))]), Vec::new(), Proved;
    d_ln: d_problem(func(FuncKind::Ln, x())), expr_answer(i(0)), DerivativeCheck, div(i(1), x()), Vec::new(), Proved;
    d_higher: Expr::deriv(pow(x(), i(3)), None, 2), expr_answer(i(0)), DerivativeCheck, mul(vec![i(6), x()]), Vec::new(), Proved;
    a_sin: i_problem(func(FuncKind::Sin, x())), anti(neg(func(FuncKind::Cos, x()))), AntiderivativeCheck, neg(func(FuncKind::Cos, x())), Vec::new(), Proved;
    a_poly: i_problem(sq(x())), anti(div(pow(x(), i(3)), i(3))), AntiderivativeCheck, div(pow(x(), i(3)), i(3)), Vec::new(), Proved;
    a_exp: i_problem(pow(e(), x())), anti(pow(e(), x())), AntiderivativeCheck, pow(e(), x()), Vec::new(), Proved;
    a_numeric_sqrt: i_problem(sqrt(x())), anti(mul(vec![Expr::rat(2, 3), pow(x(), Expr::rat(3, 2))])), AntiderivativeCheck, mul(vec![Expr::rat(2, 3), pow(x(), Expr::rat(3, 2))]), Vec::new(), Proved;
    a_numeric_double_angle: i_problem(func(FuncKind::Sin, mul(vec![i(2), x()]))), anti(sq(func(FuncKind::Sin, x()))), AntiderivativeCheck, sq(func(FuncKind::Sin, x())), Vec::new(), Proved;
    a_numeric_angle_shift: i_problem(func(FuncKind::Cos, add(vec![x(), i(1)]))), anti(add(vec![mul(vec![func(FuncKind::Sin, x()), func(FuncKind::Cos, i(1))]), mul(vec![func(FuncKind::Cos, x()), func(FuncKind::Sin, i(1))])])), AntiderivativeCheck, add(vec![mul(vec![func(FuncKind::Sin, x()), func(FuncKind::Cos, i(1))]), mul(vec![func(FuncKind::Cos, x()), func(FuncKind::Sin, i(1))])]), Vec::new(), Numeric;
    l_direct: lim_problem(add(vec![x(), i(1)]), i(2), LimitDir::Both), expr_answer(i(3)), LimitCheck, i(3), Vec::new(), Proved;
    l_lhopital: lim_problem(div(add(vec![sq(x()), i(-1)]), add(vec![x(), i(-1)])), i(1), LimitDir::Both), expr_answer(i(2)), LimitCheck, i(2), Vec::new(), Proved;
    l_sin_over_x: lim_problem(div(func(FuncKind::Sin, x()), x()), i(0), LimitDir::Both), expr_answer(i(1)), LimitCheck, i(1), Vec::new(), Proved;
    l_inf_one_over_x: lim_problem(div(i(1), x()), Expr::infinity(), LimitDir::Both), expr_answer(i(0)), LimitCheck, i(0), Vec::new(), Proved;
    l_oscillatory: lim_problem(mul(vec![x(), func(FuncKind::Sin, div(i(1), x()))]), i(0), LimitDir::Both), expr_answer(i(0)), LimitCheck, i(0), Vec::new(), Numeric;
    l_right_pole: lim_problem(div(i(1), x()), i(0), LimitDir::Right), diverges(DivergenceKind::PosInfinity), LimitCheck, i(0), Vec::new(), Numeric;
    l_left_pole: lim_problem(div(i(1), x()), i(0), LimitDir::Left), diverges(DivergenceKind::NegInfinity), LimitCheck, i(0), Vec::new(), Numeric;
    l_inf_poly: lim_problem(x(), Expr::infinity(), LimitDir::Both), diverges(DivergenceKind::PosInfinity), LimitCheck, i(0), Vec::new(), Numeric;
    l_inf_log: lim_problem(func(FuncKind::Ln, x()), Expr::infinity(), LimitDir::Both), diverges(DivergenceKind::PosInfinity), LimitCheck, i(0), Vec::new(), Numeric;
    def_x2: def_problem(sq(x()), i(0), i(1)), expr_answer(Expr::rat(1, 3)), DefiniteIntegralCheck, Expr::rat(1, 3), Vec::new(), Numeric;
    def_smooth_pi: def_problem(div(i(1), add(vec![sq(x()), i(1)])), i(0), i(1)), expr_answer(div(pi(), i(4))), DefiniteIntegralCheck, div(pi(), i(4)), Vec::new(), Numeric;
    def_pole_outside: def_problem(div(i(1), x()), i(1), i(2)), expr_answer(func(FuncKind::Ln, i(2))), DefiniteIntegralCheck, func(FuncKind::Ln, i(2)), Vec::new(), Numeric;
    def_x2_proved: def_problem(sq(x()), i(0), i(1)), expr_answer(Expr::rat(1, 3)), DefiniteIntegralCheck, Expr::rat(1, 3), vec![div(pow(x(), i(3)), i(3))], Proved;
    def_improper_inf: def_problem(div(i(1), sq(x())), i(1), Expr::infinity()), expr_answer(i(1)), DefiniteIntegralCheck, i(1), vec![neg(div(i(1), x()))], Numeric;
    def_endpoint: def_problem(div(i(1), sqrt(x())), i(0), i(1)), expr_answer(i(2)), DefiniteIntegralCheck, i(2), vec![mul(vec![i(2), sqrt(x())])], Numeric;
    def_diverges: def_problem(div(i(1), x()), i(1), Expr::infinity()), diverges(DivergenceKind::PosInfinity), DefiniteIntegralCheck, i(0), vec![func(FuncKind::Ln, x())], Numeric;
    area_x2: def_problem(sq(x()), i(-1), i(1)), expr_answer(Expr::rat(2, 3)), AreaCheck, Expr::rat(2, 3), Vec::new(), Numeric;
    area_zero: def_problem(mul(vec![i(0), x()]), i(0), i(1)), expr_answer(i(0)), AreaCheck, i(0), Vec::new(), Numeric;
    area_x2_proved: def_problem(sq(x()), i(-1), i(1)), expr_answer(Expr::rat(2, 3)), AreaCheck, Expr::rat(2, 3), vec![div(pow(x(), i(3)), i(3))], Proved;
}
rejects! {
    a_false_proved_angle_shift: i_problem(func(FuncKind::Cos, add(vec![x(), i(1)]))), anti(add(vec![mul(vec![func(FuncKind::Sin, x()), func(FuncKind::Cos, i(1))]), mul(vec![func(FuncKind::Cos, x()), func(FuncKind::Sin, i(1))])])), AntiderivativeCheck, add(vec![mul(vec![func(FuncKind::Sin, x()), func(FuncKind::Cos, i(1))]), mul(vec![func(FuncKind::Cos, x()), func(FuncKind::Sin, i(1))])]), Vec::new(), VerifyFailure::FalseProvedDowngrade;
    a_wrong_sign: i_problem(func(FuncKind::Sin, x())), anti(func(FuncKind::Cos, x())), AntiderivativeCheck, func(FuncKind::Cos, x()), Vec::new(), VerifyFailure::AntiderivativeMismatch;
    a_missing_chain: i_problem(func(FuncKind::Sin, mul(vec![i(2), x()]))), anti(neg(func(FuncKind::Cos, x()))), AntiderivativeCheck, neg(func(FuncKind::Cos, x())), Vec::new(), VerifyFailure::AntiderivativeMismatch;
    a_wrong_power: i_problem(pow(x(), i(3))), anti(div(sq(x()), i(2))), AntiderivativeCheck, div(sq(x()), i(2)), Vec::new(), VerifyFailure::AntiderivativeMismatch;
    a_too_few_samples: i_problem(sqrt(add(vec![x(), i(-1000)]))), anti(mul(vec![Expr::rat(2, 3), pow(add(vec![x(), i(-1000)]), Expr::rat(3, 2))])), AntiderivativeCheck, i(0), Vec::new(), VerifyFailure::AntiderivativeMismatch;
    d_wrong: d_problem(pow(x(), i(3))), expr_answer(i(0)), DerivativeCheck, mul(vec![i(2), sq(x())]), Vec::new(), VerifyFailure::DerivativeMismatch;
    d_wrong_sign: d_problem(func(FuncKind::Sin, x())), expr_answer(i(0)), DerivativeCheck, neg(func(FuncKind::Cos, x())), Vec::new(), VerifyFailure::DerivativeMismatch;
    l_wrong: lim_problem(add(vec![x(), i(1)]), i(2), LimitDir::Both), expr_answer(i(4)), LimitCheck, i(4), Vec::new(), VerifyFailure::LimitMismatch;
    l_lhopital_wrong: lim_problem(div(add(vec![sq(x()), i(-1)]), add(vec![x(), i(-1)])), i(1), LimitDir::Both), expr_answer(i(3)), LimitCheck, i(3), Vec::new(), VerifyFailure::LimitMismatch;
    l_inf_wrong: lim_problem(div(i(1), x()), Expr::infinity(), LimitDir::Both), expr_answer(i(1)), LimitCheck, i(1), Vec::new(), VerifyFailure::LimitMismatch;
    l_two_sided_pole: lim_problem(div(i(1), x()), i(0), LimitDir::Both), diverges(DivergenceKind::PosInfinity), LimitCheck, i(0), Vec::new(), VerifyFailure::LimitMismatch;
    l_false_proved: lim_problem(mul(vec![x(), func(FuncKind::Sin, div(i(1), x()))]), i(0), LimitDir::Both), expr_answer(i(0)), LimitCheck, i(0), Vec::new(), VerifyFailure::FalseProvedDowngrade;
    def_wrong: def_problem(sq(x()), i(0), i(1)), expr_answer(neg(Expr::rat(1, 3))), DefiniteIntegralCheck, neg(Expr::rat(1, 3)), Vec::new(), VerifyFailure::DefiniteIntegralMismatch;
    def_pole_inv_sq: def_problem(pow(x(), i(-2)), i(-1), i(1)), expr_answer(i(-2)), DefiniteIntegralCheck, i(-2), Vec::new(), VerifyFailure::DefiniteIntegralDiscontinuity;
    def_pole_inv: def_problem(div(i(1), x()), i(-1), i(1)), expr_answer(i(0)), DefiniteIntegralCheck, i(0), Vec::new(), VerifyFailure::DefiniteIntegralDiscontinuity;
    def_pole_shifted: def_problem(div(i(1), sq(add(vec![x(), Expr::rat(-1, 2)]))), i(0), i(1)), expr_answer(i(-2)), DefiniteIntegralCheck, i(-2), Vec::new(), VerifyFailure::DefiniteIntegralDiscontinuity;
    def_improper_wrong: def_problem(div(i(1), sq(x())), i(1), Expr::infinity()), expr_answer(i(2)), DefiniteIntegralCheck, i(2), Vec::new(), VerifyFailure::DefiniteIntegralMismatch;
    def_false_proved: def_problem(sq(x()), i(0), i(1)), expr_answer(Expr::rat(1, 3)), DefiniteIntegralCheck, Expr::rat(1, 3), Vec::new(), VerifyFailure::FalseProvedDowngrade;
    area_signed_claim: def_problem(sq(x()), i(-1), i(1)), expr_answer(i(0)), AreaCheck, i(0), Vec::new(), VerifyFailure::AreaPartitionIncomplete;
    area_negative: def_problem(sq(x()), i(0), i(1)), expr_answer(i(-1)), AreaCheck, i(-1), Vec::new(), VerifyFailure::AreaPartitionIncomplete;
    area_pole: def_problem(pow(x(), i(-2)), i(-1), i(1)), expr_answer(i(2)), AreaCheck, i(2), Vec::new(), VerifyFailure::AreaPartitionIncomplete;
    area_false_proved: def_problem(sq(x()), i(-1), i(1)), expr_answer(Expr::rat(2, 3)), AreaCheck, Expr::rat(2, 3), Vec::new(), VerifyFailure::FalseProvedDowngrade;
}

#[test]
fn eval_literals_and_constants() {
    assert_eq!(Some(3.0), verify_eval_real(&i(3), &BTreeMap::new()));
    assert_eq!(
        Some(0.5),
        verify_eval_real(&Expr::rat(1, 2), &BTreeMap::new())
    );
    assert_eq!(
        Some(std::f64::consts::PI),
        verify_eval_real(&pi(), &BTreeMap::new())
    );
    assert_eq!(
        Some(std::f64::consts::E),
        verify_eval_real(&e(), &BTreeMap::new())
    );
}

#[test]
fn eval_reads_environment() {
    let mut env = BTreeMap::new();
    env.insert(SymbolId::new("x"), 4.0);
    assert_eq!(Some(16.0), verify_eval_real(&sq(x()), &env));
}

#[test]
fn eval_rejects_non_finite_constants() {
    assert_eq!(
        None,
        verify_eval_real(&Expr::constant(MathConst::I), &BTreeMap::new())
    );
    assert_eq!(None, verify_eval_real(&Expr::infinity(), &BTreeMap::new()));
}

#[test]
fn eval_rejects_domain_violations() {
    assert_eq!(
        None,
        verify_eval_real(&func(FuncKind::Ln, i(0)), &BTreeMap::new())
    );
    assert_eq!(None, verify_eval_real(&sqrt(i(-1)), &BTreeMap::new()));
    assert_eq!(
        None,
        verify_eval_real(&func(FuncKind::Asin, i(2)), &BTreeMap::new())
    );
    assert_eq!(
        None,
        verify_eval_real(
            &func(FuncKind::Tan, mul(vec![Expr::rat(1, 2), pi()])),
            &BTreeMap::new()
        )
    );
}

#[test]
fn eval_rejects_bad_powers_and_honours_odd_roots() {
    assert_eq!(None, verify_eval_real(&pow(i(0), i(-1)), &BTreeMap::new()));
    assert_eq!(
        None,
        verify_eval_real(&pow(i(-2), Expr::rat(1, 2)), &BTreeMap::new())
    );
    assert_eq!(
        Some(-8.0),
        verify_eval_real(&pow(i(-2), i(3)), &BTreeMap::new())
    );
    assert_eq!(
        Some(-2.0),
        verify_eval_real(&Expr::root(i(3), i(-8)), &BTreeMap::new())
    );
}

#[test]
fn eval_honours_hyperbolic_domains() {
    assert_eq!(
        None,
        verify_eval_real(&func(FuncKind::Acosh, i(0)), &BTreeMap::new())
    );
    assert_eq!(
        None,
        verify_eval_real(&func(FuncKind::Atanh, i(1)), &BTreeMap::new())
    );
    assert!(verify_eval_real(&func(FuncKind::Acosh, i(1)), &BTreeMap::new()).is_some());
}

#[test]
fn eval_rejects_reciprocal_and_log_poles() {
    assert_eq!(
        None,
        verify_eval_real(&func(FuncKind::Cot, i(0)), &BTreeMap::new())
    );
    assert_eq!(
        None,
        verify_eval_real(&func(FuncKind::Csc, i(0)), &BTreeMap::new())
    );
    assert_eq!(
        None,
        verify_eval_real(
            &Expr::func(FuncKind::Log, vec![i(2), i(1)]),
            &BTreeMap::new()
        )
    );
}

#[test]
fn scanner_rejects_odd_and_even_interior_poles() {
    assert!(verify_interior_discontinuity(
        &div(i(1), x()),
        "x",
        -1.0,
        1.0
    ));
    assert!(verify_interior_discontinuity(
        &pow(x(), i(-2)),
        "x",
        -1.0,
        1.0
    ));
}

#[test]
fn scanner_accepts_pole_free_integrands() {
    assert!(!verify_interior_discontinuity(
        &div(i(1), add(vec![sq(x()), i(1)])),
        "x",
        -2.0,
        2.0
    ));
    assert!(!verify_interior_discontinuity(
        &div(i(1), x()),
        "x",
        0.0,
        1.0
    ));
}

#[test]
fn scanner_rejects_log_domain_boundary() {
    assert!(verify_interior_discontinuity(
        &func(FuncKind::Ln, x()),
        "x",
        -1.0,
        1.0
    ));
}

#[test]
fn scanner_detects_trig_poles() {
    assert!(verify_interior_discontinuity(
        &func(FuncKind::Tan, x()),
        "x",
        0.0,
        2.0
    ));
    assert!(!verify_interior_discontinuity(
        &func(FuncKind::Tan, x()),
        "x",
        0.0,
        1.0
    ));
}

#[test]
fn trig_equivalence_stays_exact() {
    assert!(verify_trig_equiv(
        &func(FuncKind::Sin, x()),
        &func(FuncKind::Sin, x())
    ));
    assert!(!verify_trig_equiv(
        &func(FuncKind::Sin, x()),
        &func(FuncKind::Cos, x())
    ));
}
