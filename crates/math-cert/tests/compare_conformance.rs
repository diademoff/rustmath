//! Micro-TCB conformance and rejection tests for certified real comparisons
//! (exact rational intervals and positive rational-power ordering).

#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_cert::{Budget, ClosedRatInterval, ExactRat};

fn rat(n: i64, d: i64) -> ExactRat {
    ExactRat::from_decimal_pair(&n.to_string(), &d.to_string(), 4096).expect("valid rat")
}

#[test]
fn closed_rat_interval_certifies_strict_ordering_and_rejects_overlap() {
    let budget = Budget::default();

    // 2 vs sqrt(3): [2, 2]^2 = [4, 4] > [3, 3]
    let lhs_sq = ClosedRatInterval::point(rat(2, 1))
        .checked_pow(2, &budget)
        .expect("pow");
    let rhs_sq = ClosedRatInterval::point(rat(3, 1));
    let diff = lhs_sq.checked_sub(&rhs_sq, &budget).expect("sub");
    assert!(diff.is_disjoint_from_zero() && diff.lo().sign_i8() > 0);

    // root(4, 26) vs sqrt(5): raise both to 4th power -> 26 vs 25
    let p4_lhs = ClosedRatInterval::point(rat(26, 1));
    let p4_rhs = ClosedRatInterval::point(rat(5, 1))
        .checked_pow(2, &budget)
        .expect("pow");
    let p4_diff = p4_lhs.checked_sub(&p4_rhs, &budget).expect("sub");
    assert!(p4_diff.is_disjoint_from_zero() && p4_diff.lo().sign_i8() > 0);

    // Overlapping enclosure must NEVER certify a strict inequality (fail closed).
    let a = ClosedRatInterval::new(rat(17, 10), rat(9, 5)).expect("a");
    let b = ClosedRatInterval::new(rat(7, 4), rat(37, 20)).expect("b");
    let overlap_diff = a.checked_sub(&b, &budget).expect("sub");
    assert!(!overlap_diff.is_disjoint_from_zero());
    // Non-canonical rational input is rejected fail-closed.
    assert!(ExactRat::from_decimal_pair("18", "10", 4096).is_err());
}
