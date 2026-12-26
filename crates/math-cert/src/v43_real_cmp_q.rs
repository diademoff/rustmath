//! Independent Micro-TCB checker for `v4.3.0` extended real comparison (`RealCompareQ`).

use core::cmp::Ordering;

use crate::rat::ExactRat;
use crate::rat_interval::ClosedRatInterval;
use crate::schema_v43::{RatPowExpr, RealCompareOrder, RealCompareSpec, RealCompareWitness};
use crate::{Budget, CertError};

fn gcd_u32(mut a: u32, mut b: u32) -> u32 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}

fn normalize_rat_pow(expr: &RatPowExpr, bits: u64) -> Result<(ExactRat, u32, u32), CertError> {
    if expr.exp_den == 0 {
        return Err(CertError::NonCanonicalWitness);
    }
    let base = expr.base.to_exact(bits)?;
    if base.sign_i8() < 0 {
        return Err(CertError::NonCanonicalWitness);
    }
    if base.is_zero() {
        if expr.exp_num <= 0 {
            return Err(CertError::NonCanonicalWitness);
        }
        return Ok((ExactRat::zero(), expr.exp_num.unsigned_abs(), expr.exp_den));
    }
    if expr.exp_num < 0 {
        let inv = ExactRat::one().checked_div(&base, bits)?;
        return Ok((inv, expr.exp_num.unsigned_abs(), expr.exp_den));
    }
    Ok((base, expr.exp_num.unsigned_abs(), expr.exp_den))
}

fn ord_matches(ord: Ordering, expected: RealCompareOrder) -> bool {
    matches!(
        (ord, expected),
        (Ordering::Less, RealCompareOrder::Less)
            | (Ordering::Equal, RealCompareOrder::Equal)
            | (Ordering::Greater, RealCompareOrder::Greater)
    )
}

fn check_interval_order(
    lhs: &ClosedRatInterval,
    rhs: &ClosedRatInterval,
    order: RealCompareOrder,
    budget: &Budget,
) -> Result<(), CertError> {
    let diff = lhs.checked_sub(rhs, budget)?;
    let ok = match order {
        RealCompareOrder::Less => diff.hi().sign_i8() < 0,
        RealCompareOrder::Greater => diff.lo().sign_i8() > 0,
        RealCompareOrder::Equal => {
            lhs.lo() == lhs.hi() && rhs.lo() == rhs.hi() && lhs.lo() == rhs.lo()
        }
    };
    if !ok {
        return Err(CertError::ConclusionMismatch);
    }
    Ok(())
}

/// Verifies exact real ordering (`<`, `=`, `>`) via common-denominator integer power lifting
/// `a^(p*s/g) ? b^(r*q/g)` or certified disjoint rational intervals `[lo_1, hi_1]` vs `[lo_2, hi_2]`.
pub fn check_real_compare_q(
    spec: &RealCompareSpec,
    order: RealCompareOrder,
    witness: &RealCompareWitness,
    budget: &Budget,
) -> Result<(), CertError> {
    let bits = budget.max_int_bits;
    match (spec, witness) {
        (
            RealCompareSpec::RatPowPair { lhs, rhs },
            RealCompareWitness::PowerLift { lhs_exp, rhs_exp },
        ) => check_power_lift(lhs, rhs, (*lhs_exp, *rhs_exp), order, budget),
        (
            RealCompareSpec::RatPowPair { lhs, rhs },
            RealCompareWitness::DisjointIntervals {
                lhs_lo,
                lhs_hi,
                rhs_lo,
                rhs_hi,
            },
        ) => {
            let lhs_iv = ClosedRatInterval::new(lhs_lo.to_exact(bits)?, lhs_hi.to_exact(bits)?)?;
            let rhs_iv = ClosedRatInterval::new(rhs_lo.to_exact(bits)?, rhs_hi.to_exact(bits)?)?;
            verify_pow_enclosure(lhs, &lhs_iv, budget)?;
            verify_pow_enclosure(rhs, &rhs_iv, budget)?;
            check_interval_order(&lhs_iv, &rhs_iv, order, budget)
        }
        (
            RealCompareSpec::IntervalPair {
                lhs_lo,
                lhs_hi,
                rhs_lo,
                rhs_hi,
            },
            RealCompareWitness::DisjointIntervals {
                lhs_lo: wl_lo,
                lhs_hi: wl_hi,
                rhs_lo: wr_lo,
                rhs_hi: wr_hi,
            },
        ) => {
            if lhs_lo != wl_lo || lhs_hi != wl_hi || rhs_lo != wr_lo || rhs_hi != wr_hi {
                return Err(CertError::ConclusionMismatch);
            }
            let lhs_iv = ClosedRatInterval::new(lhs_lo.to_exact(bits)?, lhs_hi.to_exact(bits)?)?;
            let rhs_iv = ClosedRatInterval::new(rhs_lo.to_exact(bits)?, rhs_hi.to_exact(bits)?)?;
            check_interval_order(&lhs_iv, &rhs_iv, order, budget)
        }
        (RealCompareSpec::IntervalPair { .. }, RealCompareWitness::PowerLift { .. }) => {
            Err(CertError::RouteMismatch)
        }
    }
}

fn check_power_lift(
    lhs: &RatPowExpr,
    rhs: &RatPowExpr,
    exps: (u32, u32),
    order: RealCompareOrder,
    budget: &Budget,
) -> Result<(), CertError> {
    let bits = budget.max_int_bits;
    let (a, p, q) = normalize_rat_pow(lhs, bits)?;
    let (b, r, s) = normalize_rat_pow(rhs, bits)?;
    let g = gcd_u32(q, s);
    let e_lhs_u64 = u64::from(p).saturating_mul(u64::from(s / g));
    let e_rhs_u64 = u64::from(r).saturating_mul(u64::from(q / g));
    let max_e = u64::from(budget.max_exponent);
    if e_lhs_u64 > max_e || e_rhs_u64 > max_e {
        return Err(CertError::BudgetExceeded("exponent"));
    }
    let e_lhs = u32::try_from(e_lhs_u64).map_err(|_| CertError::BudgetExceeded("exponent"))?;
    let e_rhs = u32::try_from(e_rhs_u64).map_err(|_| CertError::BudgetExceeded("exponent"))?;
    if exps != (e_lhs, e_rhs) {
        return Err(CertError::ConclusionMismatch);
    }
    let v_lhs = a.checked_pow(e_lhs, bits)?;
    let v_rhs = b.checked_pow(e_rhs, bits)?;
    if !ord_matches(v_lhs.cmp_exact(&v_rhs), order) {
        return Err(CertError::ConclusionMismatch);
    }
    Ok(())
}

fn verify_pow_enclosure(
    expr: &RatPowExpr,
    iv: &ClosedRatInterval,
    budget: &Budget,
) -> Result<(), CertError> {
    let bits = budget.max_int_bits;
    let (base, p, q) = normalize_rat_pow(expr, bits)?;
    if p > budget.max_exponent || q > budget.max_exponent {
        return Err(CertError::BudgetExceeded("exponent"));
    }
    if iv.lo().sign_i8() < 0 {
        return Err(CertError::NonCanonicalWitness);
    }
    let target = base.checked_pow(p, bits)?;
    let lifted = iv.checked_pow(q, budget)?;
    if !lifted.contains(&target) {
        return Err(CertError::ConclusionMismatch);
    }
    Ok(())
}
