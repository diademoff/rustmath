use super::ineq::sign_proof;
use super::support::*;

// ---- M2-05a soundness regressions --------------------------------------

#[test]
fn domain_filter_rejects_empty_complete_root_set() {
    let problem = eq(pow(x(), i(2)), i(1));
    let answer = answer_set(Vec::new());
    let failure = fail(
        &problem,
        &d0(),
        Some(&answer),
        problem.clone(),
        problem.clone(),
        Obligation::DomainFilter {
            discarded: Vec::new(),
        },
    );
    assert!(matches!(
        failure,
        VerifyFailure::NoSolutionUnproved | VerifyFailure::InvalidRoot(_)
    ));
}

#[test]
fn domain_filter_rejects_incomplete_complete_root_set() {
    let problem = eq(pow(x(), i(2)), i(1));
    let answer = answer_set(vec![r(i(1), 1)]);
    assert_eq!(
        fail(
            &problem,
            &d0(),
            Some(&answer),
            problem.clone(),
            problem.clone(),
            Obligation::DomainFilter {
                discarded: Vec::new(),
            },
        ),
        VerifyFailure::VietaMismatch
    );
}

#[test]
fn domain_filter_accepts_log10_evaluated_root() {
    let problem = eq(x(), i(3));
    let answer = answer_set(vec![r(Expr::log10(i(1000)), 1)]);
    pass(
        &problem,
        &d0(),
        Some(&answer),
        problem.clone(),
        problem.clone(),
        Obligation::DomainFilter {
            discarded: Vec::new(),
        },
    );
}

#[test]
fn domain_filter_accepts_half_power_evaluated_root() {
    let problem = eq(x(), i(2));
    let answer = answer_set(vec![r(pow(i(4), Expr::rat(1, 2)), 1)]);
    pass(
        &problem,
        &d0(),
        Some(&answer),
        problem.clone(),
        problem.clone(),
        Obligation::DomainFilter {
            discarded: Vec::new(),
        },
    );
}

#[test]
fn domain_filter_rejects_log_of_one_base_one() {
    let problem = eq(x(), i(0));
    let answer = answer_set(vec![r(log(i(1), i(1)), 1)]);
    let failure = fail(
        &problem,
        &d0(),
        Some(&answer),
        problem.clone(),
        problem.clone(),
        Obligation::DomainFilter {
            discarded: Vec::new(),
        },
    );
    assert!(matches!(
        failure,
        VerifyFailure::InvalidRoot(_) | VerifyFailure::ExtraneousRootKept(_)
    ));
}

#[test]
fn domain_filter_rejects_log_of_negative_base() {
    let problem = eq(x(), i(0));
    let answer = answer_set(vec![r(log(i(-2), i(-2)), 1)]);
    let failure = fail(
        &problem,
        &d0(),
        Some(&answer),
        problem.clone(),
        problem.clone(),
        Obligation::DomainFilter {
            discarded: Vec::new(),
        },
    );
    assert!(matches!(
        failure,
        VerifyFailure::InvalidRoot(_) | VerifyFailure::ExtraneousRootKept(_)
    ));
}

#[test]
fn implication_rejects_squaring_sqrt_greater_than_negative() {
    let before = gt(sqrt(x()), i(-5));
    let after = gt(x(), i(25));
    assert_eq!(
        fail(
            &before,
            &d_with(vec![non_negative(x())]),
            None,
            before.clone(),
            after,
            Obligation::ImplicationStep,
        ),
        VerifyFailure::NonZeroResidual
    );
}

#[test]
fn implication_accepts_squaring_sqrt_greater_than_zero() {
    let before = gt(sqrt(x()), i(0));
    let after = gt(x(), i(0));
    pass(
        &before,
        &d_with(vec![non_negative(x())]),
        None,
        before.clone(),
        after,
        Obligation::ImplicationStep,
    );
}

#[test]
fn solution_chains_rational_equations_by_cleared_numerator() {
    let problem = eq(
        mul(vec![
            add(vec![pow(x(), i(2)), i(-1)]),
            pow(add(vec![x(), i(1)]), i(-1)),
        ]),
        i(0),
    );
    let cleared = eq(add(vec![x(), i(-1)]), i(0));
    let first = fixtures::conclusion(
        "clear",
        problem.clone(),
        problem.clone(),
        Obligation::EqAddSub,
    );
    let second = fixtures::step(
        "filter",
        cleared.clone(),
        cleared,
        Obligation::DomainFilter {
            discarded: vec![i(-1)],
        },
    );
    let solution = fixtures::solution(
        problem,
        MethodId::RadicalEqIsolateSquare,
        vec![first, second],
        answer_set(vec![r(i(1), 1)]),
        Vec::new(),
        d_with(vec![non_zero(add(vec![x(), i(1)]))]),
    );
    assert!(verify(&solution).passed());
}

#[test]
fn substitution_rejects_derived_guard_violation() {
    let problem = eq(sqrt(x()), i(1));
    let answer = answer_set(vec![r(i(-1), 1)]);
    let failure = fail(
        &problem,
        &d0(),
        Some(&answer),
        problem.clone(),
        eq(x(), i(-1)),
        Obligation::Substitution,
    );
    assert!(matches!(
        failure,
        VerifyFailure::InvalidRoot(_) | VerifyFailure::MissingDomainGuard(_)
    ));
}

#[test]
fn interval_rejects_high_degree_omitted_root() {
    let problem = gt(pow(x(), i(9)), i(1));
    let answer = fixtures::interval_set("x", vec![interval(closed(i(2)), Bound::pos_inf())]);
    assert_eq!(
        sign_proof(&problem, &d0(), &answer),
        Some(VerifyFailure::IntervalSignMismatch)
    );
}

#[test]
fn interval_rejects_unprovable_logarithm() {
    let problem = gt(ln(x()), i(1));
    let answer =
        fixtures::interval_set("x", vec![interval(open(Expr::rat(5, 2)), Bound::pos_inf())]);
    assert_eq!(
        sign_proof(&problem, &d_with(vec![positive(x())]), &answer),
        Some(VerifyFailure::IntervalSignMismatch)
    );
}

#[test]
fn interval_rejects_sqrt_branch_omitted_root() {
    let problem = gt(sqrt(add(vec![pow(x(), i(4)), i(-1)])), i(0));
    let answer = fixtures::interval_set("x", vec![interval(open(i(1)), Bound::pos_inf())]);
    assert_eq!(
        sign_proof(&problem, &d0(), &answer),
        Some(VerifyFailure::IntervalSignMismatch)
    );
}

#[test]
fn interval_rejects_answer_for_wrong_variable() {
    let problem = gt(x(), i(0));
    let answer = fixtures::interval_set("y", vec![interval(open(i(0)), Bound::pos_inf())]);
    assert_eq!(
        sign_proof(&problem, &d0(), &answer),
        Some(VerifyFailure::IntervalSignMismatch)
    );
}

#[test]
fn interval_accepts_sqrt_sign_chart() {
    let problem = gt(sqrt(x()), i(1));
    let answer = fixtures::interval_set("x", vec![interval(open(i(1)), Bound::pos_inf())]);
    assert_eq!(
        sign_proof(&problem, &d_with(vec![non_negative(x())]), &answer),
        None
    );
}

#[test]
fn interval_accepts_exponential_sign_chart() {
    let problem = gt(pow(i(2), x()), i(8));
    let answer = fixtures::interval_set("x", vec![interval(open(i(3)), Bound::pos_inf())]);
    assert_eq!(sign_proof(&problem, &d0(), &answer), None);
}

#[test]
fn interval_accepts_absolute_sign_chart() {
    let problem = gt(abs(x()), i(2));
    let answer = fixtures::interval_set(
        "x",
        vec![
            interval(Bound::neg_inf(), open(i(-2))),
            interval(open(i(2)), Bound::pos_inf()),
        ],
    );
    assert_eq!(sign_proof(&problem, &d0(), &answer), None);
}

#[test]
fn injective_rejects_logarithm_with_wrong_base() {
    let before = eq(pow(i(2), x()), i(8));
    let after = eq(x(), ln(i(8)));
    assert_eq!(
        fail(
            &before,
            &d0(),
            None,
            before.clone(),
            after,
            Obligation::ApplyInjective {
                kind: InjectiveKind::ExpTakeLog,
            },
        ),
        VerifyFailure::NonZeroResidual
    );
}

#[test]
fn injective_accepts_log10_solution() {
    let before = eq(pow(i(10), x()), i(1000));
    let after = eq(x(), Expr::log10(i(1000)));
    pass(
        &before,
        &d0(),
        None,
        before.clone(),
        after,
        Obligation::ApplyInjective {
            kind: InjectiveKind::ExpTakeLog,
        },
    );
}

#[test]
fn no_solution_rejects_complex_domain() {
    let problem = eq(pow(i(2), x()), i(-1));
    let mut domain = d0();
    domain.base_set = BaseSet::Complex;
    assert_eq!(
        fail(
            &problem,
            &domain,
            Some(&no_solution()),
            problem.clone(),
            problem.clone(),
            Obligation::NoSolutionProof,
        ),
        VerifyFailure::NoSolutionUnproved
    );
}

#[test]
fn no_solution_rejects_base_set_mismatch() {
    let problem = eq(add(vec![pow(x(), i(2)), i(1)]), i(0));
    let complex_answer = fixtures::no_solution(BaseSet::Complex);
    assert_eq!(
        fail(
            &problem,
            &d0(),
            Some(&complex_answer),
            problem.clone(),
            problem.clone(),
            Obligation::NoSolutionProof,
        ),
        VerifyFailure::NoSolutionUnproved
    );
}
