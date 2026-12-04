use super::support::*;

// ---- ApplyInjective ----------------------------------------------------

#[test]
fn injective_accepts_same_exponential_base() {
    let before = eq(pow(i(2), x()), pow(i(2), i(3)));
    let after = eq(x(), i(3));
    pass(
        &before,
        &d0(),
        None,
        before.clone(),
        after,
        Obligation::ApplyInjective {
            kind: InjectiveKind::ExpSameBase,
        },
    );
}

#[test]
fn injective_accepts_exponential_log_form() {
    let before = eq(pow(i(2), x()), i(5));
    let after = eq(x(), log(i(5), i(2)));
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
fn injective_accepts_exact_exponential_solution() {
    let before = eq(pow(i(2), x()), i(8));
    let after = eq(x(), i(3));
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
fn injective_rejects_exponential_base_one() {
    let before = eq(pow(i(1), x()), pow(i(1), i(3)));
    let after = eq(x(), i(3));
    assert_eq!(
        fail(
            &before,
            &d0(),
            None,
            before.clone(),
            after,
            Obligation::ApplyInjective {
                kind: InjectiveKind::ExpSameBase,
            },
        ),
        VerifyFailure::FactorNotProvablyNonZero(i(1))
    );
}

#[test]
fn injective_accepts_log_same_base() {
    let before = eq(log(x(), i(2)), log(i(3), i(2)));
    let after = eq(x(), i(3));
    pass(
        &before,
        &d_with(vec![positive(x())]),
        None,
        before.clone(),
        after,
        Obligation::ApplyInjective {
            kind: InjectiveKind::LogSameBase,
        },
    );
}

#[test]
fn injective_rejects_log_without_positive_guard() {
    let before = eq(log(x(), i(2)), log(i(3), i(2)));
    let after = eq(x(), i(3));
    assert_eq!(
        fail(
            &before,
            &d0(),
            None,
            before.clone(),
            after,
            Obligation::ApplyInjective {
                kind: InjectiveKind::LogSameBase,
            },
        ),
        VerifyFailure::MissingDomainGuard(positive(x()))
    );
}

#[test]
fn injective_accepts_log_lift() {
    let before = eq(log(x(), i(2)), i(3));
    let after = eq(x(), pow(i(2), i(3)));
    pass(
        &before,
        &d_with(vec![positive(x())]),
        None,
        before.clone(),
        after,
        Obligation::ApplyInjective {
            kind: InjectiveKind::LogLift,
        },
    );
}

#[test]
fn injective_accepts_odd_root() {
    let before = eq(pow(x(), i(3)), i(2));
    let after = eq(x(), root(3, i(2)));
    pass(
        &before,
        &d0(),
        None,
        before.clone(),
        after,
        Obligation::ApplyInjective {
            kind: InjectiveKind::OddRoot,
        },
    );
}

#[test]
fn injective_rejects_even_root_rewrite() {
    let before = eq(pow(x(), i(2)), i(4));
    let after = eq(x(), root(2, i(4)));
    assert_eq!(
        fail(
            &before,
            &d0(),
            None,
            before.clone(),
            after,
            Obligation::ApplyInjective {
                kind: InjectiveKind::OddRoot,
            },
        ),
        VerifyFailure::NonZeroResidual
    );
}

// ---- NoSolutionProof ---------------------------------------------------

#[test]
fn no_solution_accepts_positive_exponential() {
    let problem = eq(pow(i(2), x()), i(-1));
    pass(
        &problem,
        &d0(),
        Some(&no_solution()),
        problem.clone(),
        problem.clone(),
        Obligation::NoSolutionProof,
    );
}

#[test]
fn no_solution_accepts_negative_absolute_value() {
    let problem = eq(abs(x()), i(-1));
    pass(
        &problem,
        &d0(),
        Some(&no_solution()),
        problem.clone(),
        problem.clone(),
        Obligation::NoSolutionProof,
    );
}

#[test]
fn no_solution_accepts_negative_square_root() {
    let problem = eq(sqrt(x()), i(-1));
    pass(
        &problem,
        &d0(),
        Some(&no_solution()),
        problem.clone(),
        problem.clone(),
        Obligation::NoSolutionProof,
    );
}

#[test]
fn no_solution_accepts_negative_even_root() {
    let problem = eq(root(4, x()), i(-1));
    pass(
        &problem,
        &d0(),
        Some(&no_solution()),
        problem.clone(),
        problem.clone(),
        Obligation::NoSolutionProof,
    );
}

#[test]
fn no_solution_accepts_always_false_polynomial_inequality() {
    let problem = lt(add(vec![pow(x(), i(2)), i(1)]), i(0));
    pass(
        &problem,
        &d0(),
        Some(&no_solution()),
        problem.clone(),
        problem.clone(),
        Obligation::NoSolutionProof,
    );
}

#[test]
fn no_solution_accepts_always_false_absolute_inequality() {
    let problem = lt(abs(x()), i(-1));
    pass(
        &problem,
        &d0(),
        Some(&no_solution()),
        problem.clone(),
        problem.clone(),
        Obligation::NoSolutionProof,
    );
}

#[test]
fn no_solution_rejects_solvable_exponential() {
    let problem = eq(pow(i(2), x()), i(4));
    assert_eq!(
        fail(
            &problem,
            &d0(),
            Some(&no_solution()),
            problem.clone(),
            problem.clone(),
            Obligation::NoSolutionProof,
        ),
        VerifyFailure::NoSolutionUnproved
    );
}

#[test]
fn no_solution_rejects_true_inequality() {
    let problem = gt(add(vec![pow(x(), i(2)), i(1)]), i(0));
    assert_eq!(
        fail(
            &problem,
            &d0(),
            Some(&no_solution()),
            problem.clone(),
            problem.clone(),
            Obligation::NoSolutionProof,
        ),
        VerifyFailure::NoSolutionUnproved
    );
}

#[test]
fn no_solution_rejects_polynomial_with_real_roots() {
    let problem = lt(add(vec![pow(x(), i(2)), i(-1)]), i(0));
    assert_eq!(
        fail(
            &problem,
            &d0(),
            Some(&no_solution()),
            problem.clone(),
            problem.clone(),
            Obligation::NoSolutionProof,
        ),
        VerifyFailure::NoSolutionUnproved
    );
}

#[test]
fn no_solution_rejects_identity() {
    let problem = eq(x(), x());
    assert_eq!(
        fail(
            &problem,
            &d0(),
            Some(&no_solution()),
            problem.clone(),
            problem.clone(),
            Obligation::NoSolutionProof,
        ),
        VerifyFailure::NoSolutionUnproved
    );
}
