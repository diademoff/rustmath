use super::support::*;

// ---- DomainFilter and implication closure ------------------------------

fn sqrt_equation() -> Expr {
    eq(sqrt(add(vec![x(), i(1)])), add(vec![x(), i(-1)]))
}
fn sqrt_domain() -> Domain {
    d_with(vec![non_negative(add(vec![x(), i(1)]))])
}

#[test]
fn domain_filter_accepts_irrational_odd_root() {
    let problem = eq(pow(x(), i(3)), i(2));
    let answer = answer_set(vec![r(root(3, i(2)), 1)]);
    pass(
        &problem,
        &d0(),
        Some(&answer),
        problem.clone(),
        problem.clone(),
        Obligation::DomainFilter {
            discarded: vec![i(0)],
        },
    );
}

#[test]
fn domain_filter_accepts_valid_root_and_discard() {
    let problem = sqrt_equation();
    let answer = answer_set(vec![r(i(3), 1)]);
    pass(
        &problem,
        &d0(),
        Some(&answer),
        problem.clone(),
        problem.clone(),
        Obligation::DomainFilter {
            discarded: vec![i(0)],
        },
    );
}

#[test]
fn domain_filter_rejects_extraneous_kept_root() {
    let problem = sqrt_equation();
    let answer = answer_set(vec![r(i(0), 1)]);
    assert_eq!(
        fail(
            &problem,
            &sqrt_domain(),
            Some(&answer),
            problem.clone(),
            problem.clone(),
            Obligation::DomainFilter {
                discarded: Vec::new(),
            },
        ),
        VerifyFailure::ExtraneousRootKept(i(0))
    );
}

#[test]
fn domain_filter_rejects_discarded_valid_root() {
    let problem = sqrt_equation();
    let answer = answer_set(vec![r(i(3), 1)]);
    assert_eq!(
        fail(
            &problem,
            &sqrt_domain(),
            Some(&answer),
            problem.clone(),
            problem.clone(),
            Obligation::DomainFilter {
                discarded: vec![i(3)],
            },
        ),
        VerifyFailure::ValidRootDiscarded(i(3))
    );
}

#[test]
fn domain_filter_rejects_pole_root() {
    let problem = eq(
        mul(vec![
            add(vec![pow(x(), i(2)), i(-1)]),
            pow(add(vec![x(), i(-1)]), i(-1)),
        ]),
        i(0),
    );
    let answer = answer_set(vec![r(i(1), 1)]);
    let domain = d_with(vec![non_zero(add(vec![x(), i(-1)]))]);
    let failure = fail(
        &problem,
        &domain,
        Some(&answer),
        problem.clone(),
        problem.clone(),
        Obligation::DomainFilter {
            discarded: Vec::new(),
        },
    );
    assert!(matches!(
        failure,
        VerifyFailure::MissingDomainGuard(_) | VerifyFailure::ExtraneousRootKept(_)
    ));
}

#[test]
fn implication_accepts_denominator_clearing() {
    let before = eq(
        mul(vec![
            add(vec![x(), i(-1)]),
            pow(add(vec![x(), i(1)]), i(-1)),
        ]),
        i(0),
    );
    let after = eq(add(vec![x(), i(-1)]), i(0));
    let domain = d_with(vec![non_zero(add(vec![x(), i(1)]))]);
    pass(
        &before,
        &domain,
        None,
        before.clone(),
        after,
        Obligation::ImplicationStep,
    );
}

#[test]
fn implication_accepts_squaring() {
    let before = sqrt_equation();
    let after = eq(add(vec![x(), i(1)]), pow(add(vec![x(), i(-1)]), i(2)));
    pass(
        &before,
        &sqrt_domain(),
        None,
        before.clone(),
        after,
        Obligation::ImplicationStep,
    );
}

#[test]
fn implication_accepts_absolute_case_split() {
    let before = eq(abs(x()), i(2));
    let after = eq(mul(vec![add(vec![x(), i(-2)]), add(vec![x(), i(2)])]), i(0));
    pass(
        &before,
        &d0(),
        None,
        before.clone(),
        after,
        Obligation::ImplicationStep,
    );
}

#[test]
fn implication_accepts_sqrt_inequality_squaring() {
    let before = lt(sqrt(add(vec![x(), i(1)])), i(3));
    let after = lt(add(vec![x(), i(1)]), i(9));
    pass(
        &before,
        &sqrt_domain(),
        None,
        before.clone(),
        after,
        Obligation::ImplicationStep,
    );
}

#[test]
fn implication_rejects_bogus_step() {
    let before = sqrt_equation();
    let after = eq(add(vec![x(), i(1)]), add(vec![pow(x(), i(2)), i(1)]));
    assert_eq!(
        fail(
            &before,
            &sqrt_domain(),
            None,
            before.clone(),
            after,
            Obligation::ImplicationStep,
        ),
        VerifyFailure::NonZeroResidual
    );
}

#[test]
fn solution_accepts_closed_implication() {
    let problem = sqrt_equation();
    let squared = eq(add(vec![x(), i(1)]), pow(add(vec![x(), i(-1)]), i(2)));
    let first = fixtures::step(
        "square",
        problem.clone(),
        squared.clone(),
        Obligation::ImplicationStep,
    );
    let second = fixtures::step(
        "filter",
        squared.clone(),
        squared,
        Obligation::DomainFilter {
            discarded: vec![i(0)],
        },
    );
    let solution = fixtures::solution(
        problem,
        MethodId::RadicalEqIsolateSquare,
        vec![first, second],
        answer_set(vec![r(i(3), 1)]),
        Vec::new(),
        d0(),
    );
    assert!(verify(&solution).passed());
}

#[test]
fn solution_rejects_unfiltered_implication() {
    let problem = sqrt_equation();
    let squared = eq(add(vec![x(), i(1)]), pow(add(vec![x(), i(-1)]), i(2)));
    let first = fixtures::step(
        "square",
        problem.clone(),
        squared,
        Obligation::ImplicationStep,
    );
    let solution = fixtures::solution(
        problem,
        MethodId::RadicalEqIsolateSquare,
        vec![first],
        answer_set(vec![r(i(3), 1)]),
        Vec::new(),
        sqrt_domain(),
    );
    let report = verify(&solution);
    assert!(!report.passed());
    assert!(
        report
            .cross_step_failures
            .contains(&VerifyFailure::UnfilteredImplication)
    );
}
