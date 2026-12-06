//! Adversarial coverage for the independent `verify` engine.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::ast::{
    Answer, BaseSet, Constraint, CoreNode, CoreNodeType, Domain, Expr, FuncKind, MethodId,
    Obligation, RelOp, Root, Step, VerifyFailure,
};
use math_core::verify::fixtures;
use math_core::verify::{VerificationContext, verify, verify_step};

fn i(value: i64) -> Expr {
    Expr::int(value)
}
fn x() -> Expr {
    Expr::sym("x")
}
fn s(name: &str) -> Expr {
    Expr::sym(name)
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
fn eq(left: Expr, right: Expr) -> Expr {
    Expr::rel(RelOp::Eq, left, right)
}
fn sqrt(radicand: i64) -> Expr {
    Expr::func(FuncKind::Sqrt, vec![i(radicand)])
}
fn surd(a_num: i64, a_den: i64, b_num: i64, b_den: i64, radicand: i64) -> Expr {
    add(vec![
        Expr::rat(a_num, a_den),
        mul(vec![Expr::rat(b_num, b_den), sqrt(radicand)]),
    ])
}
fn r(expr: Expr, multiplicity: u8) -> Root {
    fixtures::root(expr, multiplicity)
}
fn rs(roots: Vec<Root>) -> Answer {
    fixtures::root_set(roots)
}
fn nz(expr: Expr) -> Constraint {
    Constraint::non_zero(expr)
}
fn d0() -> Domain {
    Domain::real()
}
fn d_with(constraints: Vec<Constraint>) -> Domain {
    let mut domain = Domain::real();
    for constraint in constraints {
        domain.insert(constraint);
    }
    domain
}
fn d_complex() -> Domain {
    let mut domain = Domain::real();
    domain.base_set = BaseSet::Complex;
    domain
}

fn linear() -> Expr {
    eq(add(vec![mul(vec![i(2), x()]), i(3)]), i(7))
}
fn quadratic() -> Expr {
    eq(add(vec![pow(x(), i(2)), mul(vec![i(-5), x()]), i(6)]), i(0))
}
fn quad_minus2() -> Expr {
    eq(add(vec![pow(x(), i(2)), i(-2)]), i(0))
}
fn quad_minus5() -> Expr {
    eq(add(vec![pow(x(), i(2)), i(-5)]), i(0))
}
fn quad_minus9() -> Expr {
    eq(add(vec![pow(x(), i(2)), i(-9)]), i(0))
}
fn quad_plus1() -> Expr {
    eq(add(vec![pow(x(), i(2)), i(1)]), i(0))
}
fn quad_shifted() -> Expr {
    eq(add(vec![pow(x(), i(2)), mul(vec![i(2), x()]), i(5)]), i(0))
}
fn quad_double() -> Expr {
    eq(add(vec![pow(x(), i(2)), mul(vec![i(-2), x()]), i(1)]), i(0))
}
fn quad_fraction() -> Expr {
    eq(
        add(vec![pow(x(), i(2)), mul(vec![i(-1), x()]), i(-1)]),
        i(0),
    )
}
fn constant_problem() -> Expr {
    eq(add(vec![mul(vec![i(0), x()]), i(5)]), i(0))
}

fn roots2() -> Answer {
    rs(vec![r(i(2), 1)])
}
fn roots23() -> Answer {
    rs(vec![r(i(2), 1), r(i(3), 1)])
}
fn roots_sqrt2() -> Answer {
    rs(vec![r(sqrt(2), 1), r(mul(vec![i(-1), sqrt(2)]), 1)])
}
fn roots_sqrt5() -> Answer {
    rs(vec![r(sqrt(5), 1), r(mul(vec![i(-1), sqrt(5)]), 1)])
}
fn roots_frac_sqrt5() -> Answer {
    rs(vec![r(surd(1, 2, 1, 2, 5), 1), r(surd(1, 2, -1, 2, 5), 1)])
}
fn roots_double() -> Answer {
    rs(vec![r(i(1), 2)])
}
fn roots_pm3() -> Answer {
    rs(vec![r(i(3), 1), r(i(-3), 1)])
}
fn roots_empty() -> Answer {
    rs(vec![])
}
fn no_solution() -> Answer {
    fixtures::no_solution(BaseSet::Real)
}

fn check(
    problem: &Expr,
    domain: &Domain,
    answer: Option<&Answer>,
    before: Expr,
    after: Expr,
    obligation: Obligation,
) -> Option<VerifyFailure> {
    let step = fixtures::step("test", before, after, obligation);
    let target = problem.free_symbols().into_iter().next();
    let target_vars = target.iter().cloned().collect::<Vec<_>>();
    let context = VerificationContext {
        original_problem: problem,
        target_var: target.as_ref(),
        target_vars: &target_vars,
        active_domain: domain,
        answer,
    };
    verify_step(&context, &step, 0).failure
}

fn pass(
    problem: &Expr,
    domain: &Domain,
    answer: Option<&Answer>,
    before: Expr,
    after: Expr,
    obligation: Obligation,
) {
    assert_eq!(
        check(problem, domain, answer, before, after, obligation),
        None
    );
}

fn fail(
    problem: &Expr,
    domain: &Domain,
    answer: Option<&Answer>,
    before: Expr,
    after: Expr,
    obligation: Obligation,
) -> VerifyFailure {
    check(problem, domain, answer, before, after, obligation)
        .expect("expected a verification failure")
}

macro_rules! passes {
    ($name:ident, $problem:expr, $domain:expr, $answer:expr, $before:expr, $after:expr, $obligation:expr) => {
        #[test]
        fn $name() {
            pass(&$problem, &$domain, $answer, $before, $after, $obligation);
        }
    };
}
macro_rules! rejects {
    ($name:ident, $problem:expr, $domain:expr, $answer:expr, $before:expr, $after:expr, $obligation:expr, $expected:expr) => {
        #[test]
        fn $name() {
            assert_eq!(
                fail(&$problem, &$domain, $answer, $before, $after, $obligation),
                $expected
            );
        }
    };
}

#[rustfmt::skip]
mod cases {
    use super::*;

    // Accepted obligations.
    passes!(accepts_expr_identity_like_terms, linear(), d0(), None, add(vec![x(), x()]), mul(vec![i(2), x()]), Obligation::ExprIdentity);
    passes!(accepts_expr_identity_distribute, linear(), d0(), None, mul(vec![i(2), add(vec![x(), i(1)])]), add(vec![mul(vec![i(2), x()]), i(2)]), Obligation::ExprIdentity);
    passes!(accepts_guarded_cancellation, linear(), d_with(vec![nz(x())]), None, mul(vec![x(), pow(x(), i(-1))]), i(1), Obligation::ExprIdentity);
    passes!(accepts_eq_add_sub_both_sides, eq(add(vec![x(), i(1)]), i(3)), d0(), None, eq(add(vec![x(), i(1)]), i(3)), eq(x(), i(2)), Obligation::EqAddSub);
    passes!(accepts_eq_add_sub_move_constant, linear(), d0(), None, linear(), eq(mul(vec![i(2), x()]), i(4)), Obligation::EqAddSub);
    passes!(accepts_eq_scale_constant, eq(mul(vec![i(2), x()]), i(6)), d0(), None, eq(mul(vec![i(2), x()]), i(6)), eq(x(), i(3)), Obligation::EqScale { factor: i(2) });
    passes!(accepts_eq_scale_negative, eq(mul(vec![i(-2), x()]), i(6)), d0(), None, eq(mul(vec![i(-2), x()]), i(6)), eq(x(), i(-3)), Obligation::EqScale { factor: i(-2) });
    passes!(accepts_eq_scale_guarded_symbol, eq(mul(vec![s("a"), x()]), mul(vec![i(2), s("a")])), d_with(vec![nz(s("a"))]), None, eq(mul(vec![s("a"), x()]), mul(vec![i(2), s("a")])), eq(x(), i(2)), Obligation::EqScale { factor: s("a") });
    passes!(accepts_substitution_linear, linear(), d0(), Some(&roots2()), linear(), eq(x(), i(2)), Obligation::Substitution);
    passes!(accepts_substitution_root_satisfies_domain, linear(), d_with(vec![nz(x())]), Some(&roots2()), linear(), eq(x(), i(2)), Obligation::Substitution);
    passes!(accepts_substitution_sqrt2, quad_minus2(), d0(), Some(&roots_sqrt2()), quad_minus2(), eq(x(), sqrt(2)), Obligation::Substitution);
    passes!(accepts_substitution_sqrt5_fraction, quad_fraction(), d0(), Some(&roots_frac_sqrt5()), quad_fraction(), eq(x(), surd(1, 2, 1, 2, 5)), Obligation::Substitution);
    passes!(accepts_root_isolation_linear, linear(), d0(), Some(&roots2()), linear(), linear(), Obligation::RootIsolation { degree: 1 });
    passes!(accepts_root_isolation_quadratic, quadratic(), d0(), Some(&roots23()), quadratic(), quadratic(), Obligation::RootIsolation { degree: 2 });
    passes!(accepts_root_isolation_sqrt2, quad_minus2(), d0(), Some(&roots_sqrt2()), quad_minus2(), quad_minus2(), Obligation::RootIsolation { degree: 2 });
    passes!(accepts_root_isolation_sqrt5, quad_minus5(), d0(), Some(&roots_sqrt5()), quad_minus5(), quad_minus5(), Obligation::RootIsolation { degree: 2 });
    passes!(accepts_root_isolation_fraction_sqrt5, quad_fraction(), d0(), Some(&roots_frac_sqrt5()), quad_fraction(), quad_fraction(), Obligation::RootIsolation { degree: 2 });
    passes!(accepts_root_isolation_double_root, quad_double(), d0(), Some(&roots_double()), quad_double(), quad_double(), Obligation::RootIsolation { degree: 2 });
    passes!(accepts_root_isolation_negative_roots, quad_minus9(), d0(), Some(&roots_pm3()), quad_minus9(), quad_minus9(), Obligation::RootIsolation { degree: 2 });
    passes!(accepts_no_solution_constant, constant_problem(), d0(), Some(&no_solution()), constant_problem(), constant_problem(), Obligation::NoSolutionProof);
    passes!(accepts_no_solution_quadratic, quad_plus1(), d0(), Some(&no_solution()), quad_plus1(), quad_plus1(), Obligation::NoSolutionProof);
    passes!(accepts_no_solution_shifted, quad_shifted(), d0(), Some(&no_solution()), quad_shifted(), quad_shifted(), Obligation::NoSolutionProof);
    passes!(accepts_identity_proof, eq(x(), x()), d0(), None, eq(x(), x()), eq(x(), x()), Obligation::IdentityProof);
    passes!(accepts_identity_proof_expanded, eq(mul(vec![i(2), add(vec![x(), i(1)])]), add(vec![mul(vec![i(2), x()]), i(2)])), d0(), None, eq(mul(vec![i(2), add(vec![x(), i(1)])]), add(vec![mul(vec![i(2), x()]), i(2)])), eq(mul(vec![i(2), add(vec![x(), i(1)])]), add(vec![mul(vec![i(2), x()]), i(2)])), Obligation::IdentityProof);
    passes!(accepts_identity_proof_zero, eq(i(0), i(0)), d0(), None, eq(i(0), i(0)), eq(i(0), i(0)), Obligation::IdentityProof);

    // Rejected sabotage.
    rejects!(rejects_flipped_sign, linear(), d0(), None, linear(), eq(mul(vec![i(2), x()]), add(vec![i(7), i(3)])), Obligation::EqAddSub, VerifyFailure::NonZeroResidual);
    rejects!(rejects_divide_by_zero, eq(mul(vec![i(0), x()]), i(0)), d0(), None, eq(mul(vec![i(0), x()]), i(0)), eq(x(), i(1)), Obligation::EqScale { factor: i(0) }, VerifyFailure::FactorNotProvablyNonZero(i(0)));
    rejects!(rejects_unguarded_symbol_factor, eq(mul(vec![s("a"), x()]), mul(vec![i(2), s("a")])), d0(), None, eq(mul(vec![s("a"), x()]), mul(vec![i(2), s("a")])), eq(x(), i(2)), Obligation::EqScale { factor: s("a") }, VerifyFailure::FactorNotProvablyNonZero(s("a")));
    rejects!(rejects_missing_domain_guard, linear(), d0(), None, mul(vec![x(), pow(x(), i(-1))]), i(1), Obligation::ExprIdentity, VerifyFailure::MissingDomainGuard(nz(x())));
    rejects!(rejects_lost_root, quadratic(), d0(), Some(&roots2()), quadratic(), quadratic(), Obligation::RootIsolation { degree: 2 }, VerifyFailure::VietaMismatch);
    rejects!(rejects_extraneous_root, quadratic(), d0(), Some(&rs(vec![r(i(2), 1), r(i(4), 1)])), quadratic(), quadratic(), Obligation::RootIsolation { degree: 2 }, VerifyFailure::InvalidRoot(i(4)));
    rejects!(rejects_wrong_double_multiplicity, quad_double(), d0(), Some(&rs(vec![r(i(1), 1)])), quad_double(), quad_double(), Obligation::RootIsolation { degree: 2 }, VerifyFailure::VietaMismatch);
    rejects!(rejects_false_no_solution_positive_discriminant, eq(add(vec![pow(x(), i(2)), i(-1)]), i(0)), d0(), None, eq(add(vec![pow(x(), i(2)), i(-1)]), i(0)), eq(add(vec![pow(x(), i(2)), i(-1)]), i(0)), Obligation::NoSolutionProof, VerifyFailure::NoSolutionUnproved);
    rejects!(rejects_false_no_solution_zero_discriminant, quad_double(), d0(), None, quad_double(), quad_double(), Obligation::NoSolutionProof, VerifyFailure::NoSolutionUnproved);
    rejects!(rejects_false_no_solution_identity, eq(x(), x()), d0(), None, eq(x(), x()), eq(x(), x()), Obligation::NoSolutionProof, VerifyFailure::NoSolutionUnproved);
    rejects!(rejects_false_no_solution_complex, quad_plus1(), d_complex(), None, quad_plus1(), quad_plus1(), Obligation::NoSolutionProof, VerifyFailure::NoSolutionUnproved);
    rejects!(rejects_false_identity, eq(mul(vec![i(2), x()]), i(4)), d0(), None, eq(mul(vec![i(2), x()]), i(4)), eq(mul(vec![i(2), x()]), i(4)), Obligation::IdentityProof, VerifyFailure::IdentityUnproved);
    rejects!(rejects_opaque_before, linear(), d0(), None, Expr::opaque(CoreNode::leaf(CoreNodeType::Constant, "1+1")), i(1), Obligation::ExprIdentity, VerifyFailure::OpaqueNotVerifiable);
    rejects!(rejects_opaque_after, linear(), d0(), None, i(1), Expr::opaque(CoreNode::leaf(CoreNodeType::Constant, "1+1")), Obligation::ExprIdentity, VerifyFailure::OpaqueNotVerifiable);
    rejects!(rejects_opaque_untouched, linear(), d0(), None, Expr::opaque(CoreNode::leaf(CoreNodeType::Constant, "1+1")), Expr::opaque(CoreNode::leaf(CoreNodeType::Constant, "1+1")), Obligation::ExprIdentity, VerifyFailure::OpaqueNotVerifiable);
    rejects!(rejects_expr_identity_wrong, linear(), d0(), None, add(vec![x(), i(1)]), add(vec![x(), i(2)]), Obligation::ExprIdentity, VerifyFailure::NonZeroResidual);
    rejects!(rejects_eq_add_sub_wrong, linear(), d0(), None, linear(), eq(mul(vec![i(2), x()]), i(10)), Obligation::EqAddSub, VerifyFailure::NonZeroResidual);
    rejects!(rejects_eq_scale_wrong, eq(mul(vec![i(2), x()]), i(6)), d0(), None, eq(mul(vec![i(2), x()]), i(6)), eq(x(), i(4)), Obligation::EqScale { factor: i(2) }, VerifyFailure::NonZeroResidual);
    rejects!(rejects_substitution_wrong_root, linear(), d0(), Some(&rs(vec![r(i(3), 1)])), linear(), eq(x(), i(3)), Obligation::Substitution, VerifyFailure::InvalidRoot(i(3)));
    rejects!(rejects_substitution_domain_violation, eq(x(), i(0)), d_with(vec![nz(x())]), Some(&rs(vec![r(i(0), 1)])), eq(x(), i(0)), eq(x(), i(0)), Obligation::Substitution, VerifyFailure::MissingDomainGuard(nz(x())));
    rejects!(rejects_substitution_excluded_root, linear(), d_with(vec![nz(add(vec![x(), i(-2)]))]), Some(&roots2()), linear(), eq(x(), i(2)), Obligation::Substitution, VerifyFailure::MissingDomainGuard(nz(add(vec![x(), i(-2)]))));
    rejects!(rejects_substitution_without_roots, linear(), d0(), None, linear(), i(0), Obligation::Substitution, VerifyFailure::InvalidRoot(i(0)));
    rejects!(rejects_linear_vieta_extra_root, linear(), d0(), Some(&rs(vec![r(i(2), 1), r(i(3), 1)])), linear(), linear(), Obligation::RootIsolation { degree: 1 }, VerifyFailure::InvalidRoot(i(3)));
    rejects!(rejects_linear_vieta_wrong_multiplicity, linear(), d0(), Some(&rs(vec![r(i(2), 2)])), linear(), linear(), Obligation::RootIsolation { degree: 1 }, VerifyFailure::VietaMismatch);
    rejects!(rejects_linear_vieta_missing_root, linear(), d0(), Some(&roots_empty()), linear(), linear(), Obligation::RootIsolation { degree: 1 }, VerifyFailure::VietaMismatch);
    rejects!(rejects_irrational_wrong_root, quad_minus2(), d0(), Some(&rs(vec![r(sqrt(2), 1), r(sqrt(3), 1)])), quad_minus2(), quad_minus2(), Obligation::RootIsolation { degree: 2 }, VerifyFailure::InvalidRoot(sqrt(3)));
    rejects!(rejects_irrational_lost_root, quad_minus2(), d0(), Some(&rs(vec![r(sqrt(2), 1)])), quad_minus2(), quad_minus2(), Obligation::RootIsolation { degree: 2 }, VerifyFailure::VietaMismatch);
    rejects!(rejects_quadratic_total_multiplicity, quad_double(), d0(), Some(&rs(vec![r(i(1), 1), r(i(1), 2)])), quad_double(), quad_double(), Obligation::RootIsolation { degree: 2 }, VerifyFailure::VietaMismatch);
    rejects!(rejects_quadratic_missing_roots, quadratic(), d0(), Some(&roots_empty()), quadratic(), quadratic(), Obligation::RootIsolation { degree: 2 }, VerifyFailure::VietaMismatch);
    rejects!(rejects_unsupported_degree, quadratic(), d0(), Some(&roots23()), quadratic(), quadratic(), Obligation::RootIsolation { degree: 3 }, VerifyFailure::VietaMismatch);
    rejects!(rejects_degree_mismatch, quadratic(), d0(), Some(&roots2()), quadratic(), quadratic(), Obligation::RootIsolation { degree: 1 }, VerifyFailure::VietaMismatch);
    rejects!(rejects_non_relation_eq_add_sub, linear(), d0(), None, add(vec![x(), i(1)]), add(vec![x(), i(2)]), Obligation::EqAddSub, VerifyFailure::NonZeroResidual);
    rejects!(rejects_relation_expr_identity, linear(), d0(), None, eq(x(), i(1)), eq(x(), i(1)), Obligation::ExprIdentity, VerifyFailure::NonZeroResidual);
    rejects!(rejects_root_isolation_without_root_set, quadratic(), d0(), Some(&fixtures::expression_answer(i(2))), quadratic(), quadratic(), Obligation::RootIsolation { degree: 2 }, VerifyFailure::VietaMismatch);

    // Whole-solution audit.
    fn linear_steps() -> Vec<Step> {
        let problem = linear();
        let moved = eq(mul(vec![i(2), x()]), i(4));
        let solved = eq(x(), i(2));
        vec![
            fixtures::step("move", problem, moved.clone(), Obligation::EqAddSub),
            fixtures::step("scale", moved, solved.clone(), Obligation::EqScale { factor: i(2) }),
            fixtures::step("isolate", solved.clone(), solved, Obligation::RootIsolation { degree: 1 }),
        ]
    }

    #[test]
    fn accepts_complete_solution() {
        let solution = fixtures::solution(linear(), MethodId::LinearStandard, linear_steps(), roots2(), Vec::new(), d0());
        assert!(verify(&solution).passed());
    }

    #[test]
    fn rejects_broken_step_chain() {
        let first = fixtures::step("move", linear(), eq(mul(vec![i(2), x()]), i(4)), Obligation::EqAddSub);
        let second = fixtures::step("scale", eq(mul(vec![i(2), x()]), i(8)), eq(x(), i(4)), Obligation::EqScale { factor: i(2) });
        let solution = fixtures::solution(linear(), MethodId::LinearStandard, vec![first, second], rs(vec![r(i(4), 1)]), Vec::new(), d0());
        let report = verify(&solution);
        assert!(!report.passed());
        assert!(report.cross_step_failures.contains(&VerifyFailure::StepChainBroken { index: 1 }));
    }

    #[test]
    fn rejects_failing_alternative() {
        let alternative = fixtures::alternative(MethodId::QuadraticFormula, linear_steps(), rs(vec![r(i(3), 1)]), d0());
        let solution = fixtures::solution(linear(), MethodId::LinearStandard, linear_steps(), roots2(), vec![alternative], d0());
        let report = verify(&solution);
        assert!(!report.passed());
        assert!(!report.alternative_reports[0].passed());
    }

    #[test]
    fn accepts_valid_alternative() {
        let alternative = fixtures::alternative(MethodId::QuadraticFactoring, linear_steps(), roots2(), d0());
        let solution = fixtures::solution(linear(), MethodId::LinearStandard, linear_steps(), roots2(), vec![alternative], d0());
        assert!(verify(&solution).passed());
    }

    #[test]
    fn rejects_final_answer_shape_mismatch() {
        let solution = fixtures::solution(linear(), MethodId::LinearStandard, linear_steps(), fixtures::expression_answer(i(2)), Vec::new(), d0());
        assert!(!verify(&solution).passed());
    }

    #[test]
    fn rejects_solution_without_terminating_obligation() {
        let step = fixtures::step("scale", eq(mul(vec![i(2), x()]), i(4)), eq(x(), i(2)), Obligation::EqScale { factor: i(2) });
        let solution = fixtures::solution(linear(), MethodId::LinearStandard, vec![step], roots2(), Vec::new(), d0());
        assert!(!verify(&solution).passed());
    }

    #[test]
    fn records_failing_step_report() {
        let step = fixtures::step("move", linear(), eq(mul(vec![i(2), x()]), i(1)), Obligation::EqAddSub);
        let solution = fixtures::solution(linear(), MethodId::LinearStandard, vec![step], roots2(), Vec::new(), d0());
        let report = verify(&solution);
        assert_eq!(report.step_reports[0].failure, Some(VerifyFailure::NonZeroResidual));
    }

    #[test]
    fn sound_only_root_set_is_still_checked() {
        let solution = fixtures::solution(quadratic(), MethodId::QuadraticFormula, vec![fixtures::step("isolate", quadratic(), quadratic(), Obligation::RootIsolation { degree: 2 })], fixtures::root_set_sound(vec![r(i(2), 1), r(i(3), 1)]), Vec::new(), d0());
        assert!(verify(&solution).passed());
    }

    #[test]
    fn complete_root_set_is_accepted() {
        let solution = fixtures::solution(quadratic(), MethodId::QuadraticFormula, vec![fixtures::step("isolate", quadratic(), quadratic(), Obligation::RootIsolation { degree: 2 })], roots23(), Vec::new(), d0());
        assert!(verify(&solution).passed());
    }

    #[test]
    fn rejects_zero_multiplicity_entry_in_quadratic_vieta() {
        let forged = rs(vec![r(i(2), 1), r(i(3), 1), r(i(2), 0)]);
        let solution = fixtures::solution(quadratic(), MethodId::QuadraticFormula, vec![fixtures::step("isolate", quadratic(), quadratic(), Obligation::RootIsolation { degree: 2 })], forged, Vec::new(), d0());
        let report = verify(&solution);
        assert!(!report.passed());
        assert_eq!(report.step_reports[0].failure, Some(VerifyFailure::VietaMismatch));
    }
}
