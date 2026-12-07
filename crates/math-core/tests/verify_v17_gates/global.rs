//! Global TCB gates: no-op transforms, forged conclusions and step-0 anchoring.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use super::*;
use math_core::ast::{MatrixStepKind, StepKind};
use math_core::verify::fixtures::{alternative, conclusion};

// ---- Global TCB gates --------------------------------------------------

fn precheck(problem: &Expr, candidate: &math_core::ast::Step) -> Option<VerifyFailure> {
    let domain = Domain::real();
    let ctx = VerificationContext::new(problem, None, &[], &domain, None);
    verify_step(&ctx, candidate, 0).failure
}

#[test]
fn transform_noop_is_rejected() {
    let problem = add(vec![s("a"), s("b")]);
    let identical = step(
        "v17",
        problem.clone(),
        problem.clone(),
        Obligation::EqAddSub,
    );
    assert_eq!(
        Some(VerifyFailure::NoOpTransform),
        precheck(&problem, &identical)
    );

    let grouped = add(vec![add(vec![s("a"), s("b")]), s("c")]);
    let regrouped = add(vec![s("a"), add(vec![s("b"), s("c")])]);
    let candidate = step("v17", grouped.clone(), regrouped, Obligation::EqAddSub);
    assert_eq!(
        Some(VerifyFailure::NoOpTransform),
        precheck(&grouped, &candidate)
    );

    let genuine = step(
        "v17",
        eq(add(vec![s("a"), s("a")]), i(0)),
        eq(mul(vec![i(2), s("a")]), i(0)),
        Obligation::EqAddSub,
    );
    assert_eq!(None, precheck(&genuine.before.clone(), &genuine));
}

#[test]
fn forged_conclusion_on_transform_obligations_is_rejected() {
    let problem = eq(mul(vec![i(2), s("x")]), i(6));
    let eq_scale = step(
        "v17",
        problem.clone(),
        eq(s("x"), i(3)),
        Obligation::EqScale { factor: i(2) },
    );
    let ode = step(
        "v17",
        eq(dy(1), y()),
        eq(mul(vec![i(2), dy(1)]), mul(vec![i(2), y()])),
        ode(OdeStepKind::Algebraic { scale: Some(i(2)) }),
    );
    let sum = step(
        "v17",
        Expr::sum(i(1), SymbolId::new("k"), i(1), i(3)),
        i(3),
        Obligation::SumStep,
    );
    let matrix = step(
        "v17",
        Expr::matrix(vec![vec![i(1)]]),
        Expr::matrix(vec![vec![i(2)]]),
        Obligation::MatrixStep {
            kind: MatrixStepKind::RowOp,
        },
    );
    for candidate in [eq_scale, ode, sum, matrix] {
        let mut forged = candidate;
        forged.kind = StepKind::Conclusion;
        assert_eq!(
            Some(VerifyFailure::InvalidConclusion),
            precheck(&forged.before.clone(), &forged)
        );
    }
}

fn unanchored_step() -> math_core::ast::Step {
    conclusion("v17", s("x"), s("x"), Obligation::ExprIdentity)
}

#[test]
fn unanchored_first_step_is_rejected_for_every_milestone() {
    let problems = [
        eq(mul(vec![i(2), s("x")]), i(6)),
        Expr::pow(s("x"), i(2)),
        Expr::deriv(Expr::pow(s("x"), i(3)), Some(SymbolId::new("x")), 1),
        Expr::integral(Expr::pow(s("x"), i(2)), Some(SymbolId::new("x")), None),
        Expr::sum(Expr::pow(s("x"), i(2)), SymbolId::new("k"), i(1), i(4)),
        Expr::matrix(vec![vec![i(1), i(2)], vec![i(3), i(4)]]),
        eq(dy(1), y()),
        Expr::sym("z"),
    ];
    let methods = [
        MethodId::LinearStandard,
        MethodId::PolyStandard,
        MethodId::DerivStandard,
        MethodId::IntegralTable,
        MethodId::SumFinite,
        MethodId::MatrixDet,
        MethodId::OdeFirstOrder,
        MethodId::ComplexPolyRoots,
    ];
    for (problem, method) in problems.iter().zip(methods) {
        let candidate = solution(
            problem.clone(),
            method,
            vec![unanchored_step()],
            fixtures_expression(),
            Vec::new(),
            Domain::real(),
        );
        assert!(
            verify(&candidate)
                .cross_step_failures
                .contains(&VerifyFailure::StepChainBroken { index: 0 }),
            "method {method:?} was not anchored"
        );
    }
}

#[test]
fn unanchored_alternative_first_step_is_rejected() {
    let problem = Expr::pow(s("x"), i(2));
    let alt = alternative(
        MethodId::QuadraticFormula,
        vec![unanchored_step()],
        fixtures_expression(),
        Domain::real(),
    );
    let candidate = solution(
        problem.clone(),
        MethodId::PolyStandard,
        vec![conclusion(
            "v17",
            problem.clone(),
            problem,
            Obligation::ExprIdentity,
        )],
        fixtures_expression(),
        vec![alt],
        Domain::real(),
    );
    let report = verify(&candidate);
    assert!(
        report.alternative_reports[0]
            .cross_step_failures
            .contains(&VerifyFailure::StepChainBroken { index: 0 })
    );
}

#[test]
fn matrix_product_reordering_is_not_chain_equivalent_or_noop() {
    let a = Expr::matrix(vec![vec![i(1), i(2)], vec![i(0), i(1)]]);
    let b = Expr::matrix(vec![vec![i(1), i(0)], vec![i(3), i(1)]]);
    let ab = mul(vec![a.clone(), b.clone()]);
    let ba = mul(vec![b, a]);
    let swapped = conclusion(
        "v17",
        ba.clone(),
        ba.clone(),
        Obligation::MatrixCheck {
            kind: math_core::ast::MatrixCheckKind::Arithmetic,
        },
    );
    let candidate = solution(
        ab.clone(),
        MethodId::MatrixArith,
        vec![swapped],
        fixtures_expression(),
        Vec::new(),
        Domain::real(),
    );
    assert!(
        verify(&candidate)
            .cross_step_failures
            .contains(&VerifyFailure::StepChainBroken { index: 0 })
    );
    let domain = Domain::real();
    let ctx = VerificationContext::new(&ab, None, &[], &domain, None);
    let step_ab_to_ba = step(
        "v17",
        ab.clone(),
        ba,
        Obligation::MatrixCheck {
            kind: math_core::ast::MatrixCheckKind::Arithmetic,
        },
    );
    let report2 = verify_step(&ctx, &step_ab_to_ba, 0);
    assert_ne!(report2.failure, Some(VerifyFailure::NoOpTransform));
    assert!(!report2.passed());
}

#[test]
fn separable_ode_with_reciprocal_divisor_verifies_multi_step() {
    let parsed = math_core::parse_protocol("{derivation_diff({x},{y})=frac({-x},{y})}").unwrap();
    let expr = math_core::to_expr_for_solve(&parsed).unwrap();
    let (solved, report) = math_core::solve_with_report(&expr, &math_core::Opts::new()).unwrap();
    assert!(report.passed());
    assert!(solved.steps.len() >= 3);
}

fn fixtures_expression() -> Answer {
    math_core::verify::fixtures::expression_answer(i(1))
}
