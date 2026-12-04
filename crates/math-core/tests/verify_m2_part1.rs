//! Adversarial coverage for M2 verification part 1.
#![allow(
    dead_code,
    unused_imports,
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::panic
)]

#[path = "verify_m2_part1/filter.rs"]
mod filter;
#[path = "verify_m2_part1/ineq.rs"]
mod ineq;
#[path = "verify_m2_part1/injective.rs"]
mod injective;
#[path = "verify_m2_part1/soundness.rs"]
mod soundness;
#[path = "verify_m2_part1/support.rs"]
mod support;

use support::*;

// ---- Domain derivation -------------------------------------------------

#[test]
fn domain_rejects_missing_ln_guard() {
    let expr = eq(ln(x()), i(0));
    assert_eq!(
        identity_step(expr, &d0()),
        Some(VerifyFailure::MissingDomainGuard(positive(x())))
    );
}

#[test]
fn domain_accepts_ln_positive_guard() {
    let expr = eq(ln(x()), i(0));
    assert_eq!(identity_step(expr, &d_with(vec![positive(x())])), None);
}

#[test]
fn domain_positive_covers_non_negative() {
    let expr = eq(sqrt(x()), i(0));
    assert_eq!(identity_step(expr, &d_with(vec![positive(x())])), None);
}

#[test]
fn domain_rejects_missing_log_base_guard() {
    let expr = eq(log(x(), s("b")), i(0));
    let failure = identity_step(expr, &d_with(vec![positive(x())])).unwrap();
    assert!(matches!(failure, VerifyFailure::MissingDomainGuard(_)));
}

#[test]
fn domain_accepts_log_with_full_guards() {
    let expr = eq(log(x(), s("b")), i(0));
    let domain = d_with(vec![
        positive(x()),
        positive(s("b")),
        non_zero(add(vec![s("b"), i(-1)])),
    ]);
    assert_eq!(identity_step(expr, &domain), None);
}

#[test]
fn domain_rejects_even_root_without_guard() {
    let expr = eq(root(4, x()), i(0));
    assert_eq!(
        identity_step(expr, &d0()),
        Some(VerifyFailure::MissingDomainGuard(non_negative(x())))
    );
}

#[test]
fn domain_accepts_even_root_with_guard() {
    let expr = eq(root(4, x()), i(0));
    assert_eq!(identity_step(expr, &d_with(vec![non_negative(x())])), None);
}

#[test]
fn domain_accepts_odd_root_without_guard() {
    let expr = eq(root(3, x()), i(0));
    assert_eq!(identity_step(expr, &d0()), None);
}

#[test]
fn domain_rejects_half_power_without_guard() {
    let expr = eq(pow(x(), Expr::rat(1, 2)), i(0));
    assert_eq!(
        identity_step(expr, &d0()),
        Some(VerifyFailure::MissingDomainGuard(non_negative(x())))
    );
}

#[test]
fn domain_accepts_half_power_with_guard() {
    let expr = eq(pow(x(), Expr::rat(1, 2)), i(0));
    assert_eq!(identity_step(expr, &d_with(vec![non_negative(x())])), None);
}

#[test]
fn domain_rejects_negative_half_power_without_nonzero() {
    let expr = eq(pow(x(), Expr::rat(-1, 2)), i(0));
    let failure = identity_step(expr, &d_with(vec![non_negative(x())])).unwrap();
    assert_eq!(failure, VerifyFailure::MissingDomainGuard(non_zero(x())));
}

#[test]
fn domain_rejects_ln_of_non_positive_constant() {
    let expr = eq(ln(i(-1)), i(0));
    assert_eq!(
        identity_step(expr, &d0()),
        Some(VerifyFailure::MissingDomainGuard(positive(i(-1))))
    );
}

#[test]
fn domain_rejects_log_base_one() {
    let expr = eq(log(x(), i(1)), i(0));
    let failure = identity_step(expr, &d_with(vec![positive(x())])).unwrap();
    assert!(matches!(failure, VerifyFailure::MissingDomainGuard(_)));
}

// ---- Integer base set and symbolic root degree -------------------------

#[test]
fn domain_integer_requires_sqrt_guard() {
    let expr = eq(sqrt(x()), i(0));
    let mut domain = d0();
    domain.base_set = BaseSet::Integer;
    assert_eq!(
        identity_step(expr, &domain),
        Some(VerifyFailure::MissingDomainGuard(non_negative(x())))
    );
}

#[test]
fn domain_integer_accepts_sqrt_guard() {
    let expr = eq(sqrt(x()), i(0));
    let mut domain = d_with(vec![non_negative(x())]);
    domain.base_set = BaseSet::Integer;
    assert_eq!(identity_step(expr, &domain), None);
}

#[test]
fn domain_symbolic_root_degree_requires_guard() {
    let expr = eq(Expr::root(s("n"), x()), i(0));
    assert_eq!(
        identity_step(expr, &d0()),
        Some(VerifyFailure::MissingDomainGuard(non_negative(x())))
    );
}

// ---- Independent Sturm counter -----------------------------------------

#[test]
fn sturm_counts_two_simple_roots() {
    assert_eq!(fixtures::sturm_real_root_count(&poly(&[6, -5, 1])), Ok(2));
}

#[test]
fn sturm_counts_double_root_once() {
    assert_eq!(fixtures::sturm_real_root_count(&poly(&[1, -2, 1])), Ok(1));
}

#[test]
fn sturm_counts_no_real_roots() {
    assert_eq!(fixtures::sturm_real_root_count(&poly(&[1, 0, 1])), Ok(0));
}

#[test]
fn sturm_counts_three_roots() {
    assert_eq!(
        fixtures::sturm_real_root_count(&poly(&[-6, 11, -6, 1])),
        Ok(3)
    );
}

#[test]
fn sturm_counts_four_roots() {
    assert_eq!(
        fixtures::sturm_real_root_count(&poly(&[4, 0, -5, 0, 1])),
        Ok(4)
    );
}

#[test]
fn sturm_counts_cubic_irrational_root() {
    assert_eq!(
        fixtures::sturm_real_root_count(&poly(&[-2, 0, 0, 1])),
        Ok(1)
    );
}

#[test]
fn sturm_counts_roots_in_rational_interval() {
    let low = Rat::new(Int::from_i64(5), Int::from_i64(2)).unwrap();
    let high = Rat::new(Int::from_i64(7), Int::from_i64(2)).unwrap();
    assert_eq!(
        fixtures::sturm_real_root_count_in(&poly(&[6, -5, 1]), &low, &high),
        Ok(1)
    );
}
