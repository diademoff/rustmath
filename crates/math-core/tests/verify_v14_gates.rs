//! Focused adversarial coverage for the v1.4 verifier hardening gates.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::ast::{
    Constraint, CoreNode, CoreNodeType, Domain, Expr, MethodId, Obligation, RelOp, StepKind,
    VerifyFailure,
};
use math_core::verify::fixtures;
use math_core::verify::{VerificationContext, verify, verify_step};

fn i(value: i64) -> Expr {
    Expr::int(value)
}
fn x() -> Expr {
    Expr::sym("x")
}
fn eq(left: Expr, right: Expr) -> Expr {
    Expr::rel(RelOp::Eq, left, right)
}
fn d0() -> Domain {
    Domain::real()
}
fn run(
    problem: &Expr,
    step: &math_core::ast::Step,
    answer: Option<&math_core::ast::Answer>,
) -> Option<VerifyFailure> {
    let domain = d0();
    let target = problem.free_symbols().into_iter().next();
    let target_vars: Vec<_> = target.iter().cloned().collect();
    let ctx = VerificationContext::new(problem, target.as_ref(), &target_vars, &domain, answer);
    verify_step(&ctx, step, 0).failure
}

fn identity_failure(problem: &Expr) -> Option<VerifyFailure> {
    let step = fixtures::conclusion(
        "identity",
        problem.clone(),
        problem.clone(),
        Obligation::ExprIdentity,
    );
    run(problem, &step, None)
}

#[test]
fn rejects_compound_negative_exponent_without_guard() {
    let exponent = Expr::add(vec![i(1), i(-3)]);
    let problem = Expr::pow(x(), exponent);
    assert_eq!(
        identity_failure(&problem),
        Some(VerifyFailure::MissingDomainGuard(Constraint::NonZero(x())))
    );
}

#[test]
fn rejects_compound_fractional_exponent_without_guard() {
    let exponent = Expr::pow(Expr::add(vec![i(1), i(1)]), i(-1));
    let problem = Expr::pow(x(), exponent);
    assert_eq!(
        identity_failure(&problem),
        Some(VerifyFailure::MissingDomainGuard(Constraint::NonNegative(
            x()
        )))
    );
}

#[test]
fn rejects_constant_zero_to_negative_power() {
    let problem = Expr::pow(i(0), i(-2));
    assert_eq!(
        identity_failure(&problem),
        Some(VerifyFailure::MissingDomainGuard(Constraint::NonZero(i(0))))
    );
}

#[test]
fn rejects_compound_even_root_without_guard() {
    let problem = Expr::func(
        math_core::ast::FuncKind::Root,
        vec![Expr::add(vec![i(1), i(1)]), x()],
    );
    assert_eq!(
        identity_failure(&problem),
        Some(VerifyFailure::MissingDomainGuard(Constraint::NonNegative(
            x()
        )))
    );
}

#[test]
fn rejects_broken_anchor_on_first_step() {
    let problem = eq(Expr::add(vec![Expr::mul(vec![i(2), x()]), i(3)]), i(7));
    let misanchored = eq(Expr::mul(vec![i(2), x()]), i(8));
    let solved = eq(x(), i(4));
    let step = fixtures::step(
        "isolate",
        misanchored,
        solved,
        Obligation::RootIsolation { degree: 1 },
    );
    let answer = fixtures::root_set(vec![fixtures::root(i(4), 1)]);
    let solution = fixtures::solution(
        problem,
        MethodId::LinearStandard,
        vec![step],
        answer,
        Vec::new(),
        d0(),
    );
    let report = verify(&solution);
    assert!(!report.passed());
    assert!(
        report
            .cross_step_failures
            .contains(&VerifyFailure::StepChainBroken { index: 0 })
    );
}

#[test]
fn rejects_eq_scale_as_conclusion() {
    let problem = eq(Expr::mul(vec![i(2), x()]), i(6));
    let mut step = fixtures::step(
        "scale",
        problem.clone(),
        eq(x(), i(3)),
        Obligation::EqScale { factor: i(2) },
    );
    step.kind = StepKind::Conclusion;
    assert_eq!(
        run(&problem, &step, None),
        Some(VerifyFailure::InvalidConclusion)
    );
}

#[test]
fn rejects_opaque_inside_step_args() {
    let problem = Expr::add(vec![i(1), i(1)]);
    let mut step = fixtures::step(
        "identity",
        problem.clone(),
        problem.clone(),
        Obligation::ExprIdentity,
    );
    step.args = vec![Expr::opaque(CoreNode::leaf(CoreNodeType::Constant, "1+1"))];
    assert_eq!(
        run(&problem, &step, None),
        Some(VerifyFailure::OpaqueNotVerifiable)
    );
}

#[test]
fn rejects_linear_root_isolation_transform_with_non_isolated_after() {
    let problem = eq(Expr::add(vec![Expr::mul(vec![i(2), x()]), i(3)]), i(7));
    let answer = fixtures::root_set(vec![fixtures::root(i(2), 1)]);
    let mut step = fixtures::step(
        "isolate",
        problem.clone(),
        eq(Expr::add(vec![Expr::mul(vec![i(2), x()]), i(4)]), i(7)),
        Obligation::RootIsolation { degree: 1 },
    );
    step.kind = StepKind::Transform;
    assert_eq!(
        run(&problem, &step, Some(&answer)),
        Some(VerifyFailure::VietaMismatch)
    );
}
