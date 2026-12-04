//! Property and unit coverage for `math_core::num`.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use std::collections::HashSet;

use math_core::num::{Int, MAX_INT_BITS, NumError, Rat};
use proptest::prelude::*;
use proptest::test_runner::{Config as ProptestConfig, RngSeed};

fn i(value: i64) -> Int {
    Int::from_i64(value)
}

fn rat(num: i64, den: i64) -> Rat {
    Rat::new(i(num), i(den)).unwrap()
}

fn ints() -> impl Strategy<Value = Int> {
    (-500i64..=500).prop_map(Int::from_i64)
}

fn rats() -> impl Strategy<Value = Rat> {
    (-100i64..=100, -100i64..=100).prop_filter_map("non-zero denominator", |(num, den)| {
        (den != 0).then(|| rat(num, den))
    })
}

#[test]
fn constants_and_defaults() {
    assert_eq!(MAX_INT_BITS, 65_536);
    assert!(Int::default().is_zero());
    assert!(Rat::default().is_zero());
}

#[test]
fn int_construction_and_conversion() {
    assert_eq!(Int::zero(), i(0));
    assert_eq!(Int::one(), i(1));
    assert_eq!(Int::from_u64(7), i(7));
    assert_eq!(i(-42).to_i64(), Some(-42));
    assert_eq!(Int::from_u64(u64::MAX).to_i64(), None);
}

#[test]
fn int_parsing() {
    assert_eq!(Int::parse_decimal("-123").unwrap(), i(-123));
    assert_eq!(Int::parse_decimal("0").unwrap(), Int::zero());
    for bad in ["", "-", "+1", "1 ", "1a", "1_0"] {
        assert!(matches!(
            Int::parse_decimal(bad),
            Err(NumError::InvalidLiteral(_))
        ));
    }
}

#[test]
fn int_sign_queries() {
    assert!(i(-3).is_negative());
    assert!(i(3).is_positive());
    assert_eq!(i(-3).signum(), -1);
    assert_eq!(i(0).signum(), 0);
    assert!(Int::one().is_one());
    assert!(!Int::zero().is_one());
}

#[test]
fn int_abs_neg_and_bit_len() {
    assert_eq!(i(-9).abs(), i(9));
    assert_eq!(i(9).neg_val(), i(-9));
    assert_eq!(i(0).bit_len(), 0);
    assert_eq!(i(1).bit_len(), 1);
    assert_eq!(i(65_536).bit_len(), 17);
}

#[test]
fn int_add_and_sub() {
    assert_eq!(i(2).checked_add(&i(3)).unwrap(), i(5));
    assert_eq!(i(2).checked_sub(&i(5)).unwrap(), i(-3));
}

#[test]
fn int_mul_rejects_budget_by_precheck() {
    let big = i(2)
        .checked_pow(40_000)
        .unwrap()
        .checked_add(&Int::one())
        .unwrap();
    let err = big.checked_mul(&big).unwrap_err();
    assert!(matches!(err, NumError::BitBudgetExceeded { .. }));
}

#[test]
fn int_euclidean_division() {
    assert_eq!(i(23).checked_div_euclid(&i(10)).unwrap(), i(2));
    assert_eq!(i(23).checked_rem_euclid(&i(10)).unwrap(), i(3));
    assert_eq!(i(-23).checked_div_euclid(&i(10)).unwrap(), i(-3));
    assert_eq!(i(-23).checked_rem_euclid(&i(10)).unwrap(), i(7));
    assert_eq!(i(23).checked_rem_euclid(&i(-10)).unwrap(), i(3));
}

#[test]
fn int_division_by_zero_errors() {
    let zero = Int::zero();
    assert_eq!(
        i(1).checked_div_euclid(&zero),
        Err(NumError::DivisionByZero)
    );
    assert_eq!(
        i(1).checked_rem_euclid(&zero),
        Err(NumError::DivisionByZero)
    );
    assert_eq!(i(1).checked_div_exact(&zero), Err(NumError::DivisionByZero));
}

#[test]
fn int_exact_division() {
    assert_eq!(i(12).checked_div_exact(&i(3)).unwrap(), Some(i(4)));
    assert_eq!(i(13).checked_div_exact(&i(3)).unwrap(), None);
}

#[test]
fn int_pow_edge_cases() {
    assert_eq!(i(-2).checked_pow(3).unwrap(), i(-8));
    assert_eq!(i(2).checked_pow(10).unwrap(), i(1024));
    assert_eq!(i(0).checked_pow(0).unwrap(), Int::one());
    assert_eq!(i(0).checked_pow(5).unwrap(), Int::zero());
    assert_eq!(i(-1).checked_pow(9).unwrap(), i(-1));
    assert_eq!(i(1).checked_pow(u32::MAX).unwrap(), Int::one());
}

#[test]
fn int_pow_rejects_huge_without_allocating() {
    let huge = i(2).checked_pow(9_999).unwrap();
    let err = huge.checked_pow(9_999).unwrap_err();
    assert!(matches!(err, NumError::BitBudgetExceeded { .. }));
}

#[test]
fn int_gcd() {
    assert_eq!(i(-12).gcd(&i(18)), i(6));
    assert_eq!(i(0).gcd(&i(5)), i(5));
    assert_eq!(i(0).gcd(&i(0)), i(0));
}

#[test]
fn int_exact_sqrt() {
    assert_eq!(i(144).checked_exact_sqrt().unwrap(), Some(i(12)));
    assert_eq!(i(2).checked_exact_sqrt().unwrap(), None);
    assert_eq!(i(-4).checked_exact_sqrt(), Err(NumError::NegativeRadicand));
}

#[test]
fn int_square_free_part() {
    assert_eq!(i(360).square_free_part().unwrap(), (i(6), i(10)));
    assert_eq!(i(72).square_free_part().unwrap(), (i(6), i(2)));
    assert_eq!(i(2).square_free_part().unwrap(), (i(1), i(2)));
    assert_eq!(i(0).square_free_part().unwrap(), (i(0), i(1)));
    assert_eq!(i(-1).square_free_part(), Err(NumError::NegativeRadicand));
}

#[test]
fn int_ord_and_hash_are_consistent() {
    let values = [i(-3), i(0), i(3)];
    assert!(values[0] < values[1] && values[1] < values[2]);
    let mut set = HashSet::new();
    assert!(set.insert(i(5)));
    assert!(!set.insert(i(5)));
    assert_eq!(set.len(), 1);
}

#[test]
fn int_display_is_decimal() {
    assert_eq!(i(-123).to_string(), "-123");
}

#[test]
fn rat_construction_normalizes() {
    assert_eq!(rat(2, 4).numer(), i(1));
    assert_eq!(rat(2, 4).denom(), i(2));
    assert_eq!(rat(1, -2).numer(), i(-1));
    assert_eq!(rat(1, -2).denom(), i(2));
    assert_eq!(Rat::from_int(i(7)).numer(), i(7));
    assert_eq!(Rat::from_i64(-7).numer(), i(-7));
}

#[test]
fn rat_new_rejects_zero_denominator() {
    assert_eq!(Rat::new(i(1), i(0)), Err(NumError::DivisionByZero));
}

#[test]
fn rat_queries() {
    assert!(rat(0, 1).is_zero());
    assert!(rat(5, 5).is_one());
    assert!(rat(6, 3).is_integer());
    assert!(rat(-1, 2).is_negative());
    assert!(rat(1, 2).is_positive());
    assert_eq!(rat(-3, 4).abs(), rat(3, 4));
    assert_eq!(rat(3, 4).neg_val(), rat(-3, 4));
    assert_eq!(rat(2, 1).bit_len(), 2);
    assert!(rat(1, 65_536).bit_len() > 1);
}

#[test]
fn rat_parse_decimal_exact() {
    assert_eq!(Rat::parse_decimal("1.5").unwrap(), rat(3, 2));
    assert_eq!(Rat::parse_decimal("-0.25").unwrap(), rat(-1, 4));
    assert_eq!(Rat::parse_decimal("12").unwrap(), rat(12, 1));
    assert!(Rat::parse_decimal("1.2.3").is_err());
    assert!(Rat::parse_decimal("abc").is_err());
    assert!(Rat::parse_decimal("-").is_err());
}

#[test]
fn rat_parse_repeating_decimal() {
    assert_eq!(
        Rat::from_repeating_decimal("0", "", "3", false).unwrap(),
        rat(1, 3)
    );
    assert_eq!(
        Rat::from_repeating_decimal("0", "1", "6", false).unwrap(),
        rat(1, 6)
    );
    assert_eq!(
        Rat::from_repeating_decimal("0", "", "3", true).unwrap(),
        rat(-1, 3)
    );
    assert!(Rat::from_repeating_decimal("0", "", "", false).is_err());
}

#[test]
fn rat_add_sub() {
    assert_eq!(rat(1, 2).checked_add(&rat(1, 3)).unwrap(), rat(5, 6));
    assert_eq!(rat(1, 2).checked_sub(&rat(1, 3)).unwrap(), rat(1, 6));
}

#[test]
fn rat_mul_div_recip() {
    assert_eq!(rat(2, 3).checked_mul(&rat(3, 4)).unwrap(), rat(1, 2));
    assert_eq!(rat(1, 2).checked_div(&rat(3, 4)).unwrap(), rat(2, 3));
    assert_eq!(rat(3, 4).checked_recip().unwrap(), rat(4, 3));
}

#[test]
fn rat_div_and_recip_reject_zero() {
    assert_eq!(
        rat(1, 2).checked_div(&Rat::zero()),
        Err(NumError::DivisionByZero)
    );
    assert_eq!(Rat::zero().checked_recip(), Err(NumError::DivisionByZero));
}

#[test]
fn rat_pow_variants() {
    assert_eq!(rat(2, 3).checked_pow(2).unwrap(), rat(4, 9));
    assert_eq!(rat(2, 3).checked_pow(-2).unwrap(), rat(9, 4));
    assert_eq!(rat(2, 3).checked_pow(0).unwrap(), Rat::one());
    assert_eq!(Rat::zero().checked_pow(-1), Err(NumError::NegativeExponent));
}

#[test]
fn rat_exact_sqrt() {
    assert_eq!(rat(25, 9).checked_exact_sqrt().unwrap(), Some(rat(5, 3)));
    assert_eq!(rat(2, 3).checked_exact_sqrt().unwrap(), None);
    assert_eq!(
        rat(-1, 4).checked_exact_sqrt(),
        Err(NumError::NegativeRadicand)
    );
}

#[test]
fn rat_display_is_deterministic() {
    assert_eq!(rat(6, 3).to_string(), "2");
    assert_eq!(rat(-1, 4).to_string(), "-1/4");
    assert_eq!(rat(3, 2).to_string(), "3/2");
}

#[test]
fn rat_ord_matches_value() {
    assert!(rat(1, 3) < rat(1, 2));
    assert!(rat(-1, 2) < rat(1, 3));
    assert_eq!(rat(2, 1).bit_len(), 2);
    assert!(rat(1, 65_536).bit_len() > 1);
}

proptest! {
    #![proptest_config(ProptestConfig { cases: 32, rng_seed: RngSeed::Fixed(0x5EED_0001), ..ProptestConfig::default() })]

    #[test]
    fn prop_int_add_commutes(a in ints(), b in ints()) {
        prop_assert_eq!(a.checked_add(&b).unwrap(), b.checked_add(&a).unwrap());
    }

    #[test]
    fn prop_int_mul_commutes(a in ints(), b in ints()) {
        prop_assert_eq!(a.checked_mul(&b).unwrap(), b.checked_mul(&a).unwrap());
    }

    #[test]
    fn prop_int_add_associates(a in ints(), b in ints(), c in ints()) {
        let left = a.checked_add(&b).unwrap().checked_add(&c).unwrap();
        let right = a.checked_add(&b.checked_add(&c).unwrap()).unwrap();
        prop_assert_eq!(left, right);
    }

    #[test]
    fn prop_int_mul_associates(a in ints(), b in ints(), c in ints()) {
        let left = a.checked_mul(&b).unwrap().checked_mul(&c).unwrap();
        let right = a.checked_mul(&b.checked_mul(&c).unwrap()).unwrap();
        prop_assert_eq!(left, right);
    }

    #[test]
    fn prop_int_distributes(a in ints(), b in ints(), c in ints()) {
        let left = a.checked_mul(&b.checked_add(&c).unwrap()).unwrap();
        let right = a.checked_mul(&b).unwrap().checked_add(&a.checked_mul(&c).unwrap()).unwrap();
        prop_assert_eq!(left, right);
    }

    #[test]
    fn prop_int_ord_is_total(a in ints(), b in ints()) {
        prop_assert_eq!(a.cmp(&b), b.cmp(&a).reverse());
    }

    #[test]
    fn prop_rat_is_normalized(r in rats()) {
        prop_assert!(r.denom().is_positive());
        prop_assert_eq!(r.numer().gcd(&r.denom()), Int::one());
    }

    #[test]
    fn prop_rat_add_commutes(a in rats(), b in rats()) {
        prop_assert_eq!(a.checked_add(&b).unwrap(), b.checked_add(&a).unwrap());
    }

    #[test]
    fn prop_rat_mul_associates(a in rats(), b in rats(), c in rats()) {
        let left = a.checked_mul(&b).unwrap().checked_mul(&c).unwrap();
        let right = a.checked_mul(&b.checked_mul(&c).unwrap()).unwrap();
        prop_assert_eq!(left, right);
    }
}
