use super::support::*;

// ---- InequalityPreserved ----------------------------------------------

#[test]
fn inequality_accepts_unscaled_equivalent_forms() {
    let problem = lt(x(), i(3));
    pass(
        &problem,
        &d0(),
        None,
        problem.clone(),
        lt(add(vec![x(), i(-3)]), i(0)),
        Obligation::InequalityPreserved {
            scale: None,
            flipped: false,
        },
    );
}

#[test]
fn inequality_accepts_positive_scale() {
    let before = lt(mul(vec![i(2), x()]), i(4));
    let after = lt(x(), i(2));
    pass(
        &before,
        &d0(),
        None,
        before.clone(),
        after,
        Obligation::InequalityPreserved {
            scale: Some(i(2)),
            flipped: false,
        },
    );
}

#[test]
fn inequality_accepts_negative_scale_with_flip() {
    let before = lt(mul(vec![i(-1), x()]), i(0));
    let after = gt(x(), i(0));
    pass(
        &before,
        &d0(),
        None,
        before.clone(),
        after,
        Obligation::InequalityPreserved {
            scale: Some(i(-1)),
            flipped: true,
        },
    );
}

#[test]
fn inequality_rejects_negative_scale_without_flip() {
    let before = lt(mul(vec![i(-1), x()]), i(0));
    let after = gt(x(), i(0));
    assert_eq!(
        fail(
            &before,
            &d0(),
            None,
            before.clone(),
            after,
            Obligation::InequalityPreserved {
                scale: Some(i(-1)),
                flipped: false,
            },
        ),
        VerifyFailure::InequalityDirectionInvalid
    );
}

#[test]
fn inequality_rejects_positive_scale_with_flip() {
    let before = lt(mul(vec![i(2), x()]), i(4));
    let after = gt(x(), i(2));
    assert_eq!(
        fail(
            &before,
            &d0(),
            None,
            before.clone(),
            after,
            Obligation::InequalityPreserved {
                scale: Some(i(2)),
                flipped: true,
            },
        ),
        VerifyFailure::InequalityDirectionInvalid
    );
}

#[test]
fn inequality_rejects_unguarded_symbolic_scale() {
    let before = lt(mul(vec![s("a"), x()]), i(0));
    let after = lt(x(), i(0));
    assert_eq!(
        fail(
            &before,
            &d0(),
            None,
            before.clone(),
            after,
            Obligation::InequalityPreserved {
                scale: Some(s("a")),
                flipped: false,
            },
        ),
        VerifyFailure::FactorNotProvablyNonZero(s("a"))
    );
}

#[test]
fn inequality_accepts_guarded_negative_symbolic_scale() {
    let before = lt(mul(vec![s("a"), x()]), i(0));
    let after = gt(x(), i(0));
    pass(
        &before,
        &d_with(vec![negative(s("a"))]),
        None,
        before.clone(),
        after,
        Obligation::InequalityPreserved {
            scale: Some(s("a")),
            flipped: true,
        },
    );
}

#[test]
fn inequality_accepts_guarded_positive_symbolic_scale() {
    let before = lt(mul(vec![s("a"), x()]), i(0));
    let after = lt(x(), i(0));
    pass(
        &before,
        &d_with(vec![positive(s("a"))]),
        None,
        before.clone(),
        after,
        Obligation::InequalityPreserved {
            scale: Some(s("a")),
            flipped: false,
        },
    );
}

#[test]
fn inequality_rejects_wrong_scaled_algebra() {
    let before = lt(mul(vec![i(2), x()]), i(4));
    let after = lt(x(), i(3));
    assert_eq!(
        fail(
            &before,
            &d0(),
            None,
            before.clone(),
            after,
            Obligation::InequalityPreserved {
                scale: Some(i(2)),
                flipped: false,
            },
        ),
        VerifyFailure::NonZeroResidual
    );
}

// ---- IntervalSignProof -------------------------------------------------

fn quadratic_inequality() -> Expr {
    lt(add(vec![pow(x(), i(2)), mul(vec![i(-5), x()]), i(6)]), i(0))
}
fn rational_inequality() -> Expr {
    ge(
        mul(vec![
            add(vec![x(), i(-1)]),
            pow(add(vec![x(), i(1)]), i(-1)),
        ]),
        i(0),
    )
}
fn surd_inequality() -> Expr {
    lt(
        add(vec![pow(x(), i(2)), mul(vec![i(-2), x()]), i(-1)]),
        i(0),
    )
}
pub(crate) fn sign_proof(
    problem: &Expr,
    domain: &Domain,
    answer: &Answer,
) -> Option<VerifyFailure> {
    check(
        problem,
        domain,
        Some(answer),
        problem.clone(),
        problem.clone(),
        Obligation::IntervalSignProof,
    )
}

#[test]
fn interval_accepts_polynomial_sign_chart() {
    let answer = fixtures::interval_set("x", vec![interval(open(i(2)), open(i(3)))]);
    assert_eq!(sign_proof(&quadratic_inequality(), &d0(), &answer), None);
}

#[test]
fn interval_accepts_rational_sign_chart() {
    let answer = fixtures::interval_set(
        "x",
        vec![
            interval(Bound::neg_inf(), open(i(-1))),
            interval(closed(i(1)), Bound::pos_inf()),
        ],
    );
    let domain = d_with(vec![non_zero(add(vec![x(), i(1)]))]);
    assert_eq!(sign_proof(&rational_inequality(), &domain, &answer), None);
}

#[test]
fn interval_accepts_not_equal_split() {
    let problem = neq(x(), i(3));
    let answer = fixtures::interval_set(
        "x",
        vec![
            interval(Bound::neg_inf(), open(i(3))),
            interval(open(i(3)), Bound::pos_inf()),
        ],
    );
    assert_eq!(sign_proof(&problem, &d0(), &answer), None);
}

#[test]
fn interval_accepts_surd_endpoints() {
    let root = sqrt(i(2));
    let low = add(vec![i(1), mul(vec![i(-1), root.clone()])]);
    let high = add(vec![i(1), root]);
    let answer = fixtures::interval_set("x", vec![interval(open(low), open(high))]);
    assert_eq!(sign_proof(&surd_inequality(), &d0(), &answer), None);
}

#[test]
fn interval_accepts_always_true_inequality() {
    let problem = gt(add(vec![pow(x(), i(2)), i(1)]), i(0));
    let answer = fixtures::interval_set("x", vec![Interval::all_reals()]);
    assert_eq!(sign_proof(&problem, &d0(), &answer), None);
}

#[test]
fn interval_accepts_isolated_point() {
    let problem = le(pow(x(), i(2)), i(0));
    let answer = fixtures::interval_set("x", vec![interval(closed(i(0)), closed(i(0)))]);
    assert_eq!(sign_proof(&problem, &d0(), &answer), None);
}

#[test]
fn interval_rejects_closed_pole() {
    let answer = fixtures::interval_set("x", vec![interval(closed(i(-1)), closed(i(1)))]);
    let domain = d_with(vec![non_zero(add(vec![x(), i(1)]))]);
    assert_eq!(
        sign_proof(&rational_inequality(), &domain, &answer),
        Some(VerifyFailure::IntervalSignMismatch)
    );
}

#[test]
fn interval_rejects_wrong_sign_cells() {
    let answer = fixtures::interval_set(
        "x",
        vec![
            interval(Bound::neg_inf(), open(i(2))),
            interval(open(i(3)), Bound::pos_inf()),
        ],
    );
    assert_eq!(
        sign_proof(&quadratic_inequality(), &d0(), &answer),
        Some(VerifyFailure::IntervalSignMismatch)
    );
}

#[test]
fn interval_rejects_missing_root() {
    let problem = gt(
        mul(vec![
            add(vec![x(), i(-1)]),
            add(vec![x(), i(-2)]),
            add(vec![x(), i(-3)]),
        ]),
        i(0),
    );
    let answer = fixtures::interval_set(
        "x",
        vec![
            interval(open(i(1)), open(i(3))),
            interval(open(i(3)), Bound::pos_inf()),
        ],
    );
    assert_eq!(
        sign_proof(&problem, &d0(), &answer),
        Some(VerifyFailure::IntervalSignMismatch)
    );
}

#[test]
fn interval_rejects_empty_answer() {
    let answer = fixtures::interval_set("x", Vec::new());
    assert_eq!(
        sign_proof(&quadratic_inequality(), &d0(), &answer),
        Some(VerifyFailure::IntervalSignMismatch)
    );
}

#[test]
fn interval_rejects_all_reals_for_not_equal() {
    let problem = neq(x(), i(3));
    let answer = fixtures::interval_set("x", vec![Interval::all_reals()]);
    assert_eq!(
        sign_proof(&problem, &d0(), &answer),
        Some(VerifyFailure::IntervalSignMismatch)
    );
}
