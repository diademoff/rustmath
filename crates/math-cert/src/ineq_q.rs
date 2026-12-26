//! Independent Micro-TCB sign-interval checker for split rational polynomial inequalities.
//!
//! Certifies `lhs op rhs` (`<`, `<=`, `>`, `>=`) by replaying the exact split factorization
//! `lhs - rhs = leading * prod_i (x - root_i)^multiplicity_i` with strictly increasing
//! rational roots `r_1 < r_2 < ... < r_k`, then deterministically computing and coalescing
//! the exact canonical solution intervals from the sign of `leading` and root multiplicities.

use crate::poly_q::{normalize_poly_q, poly_mul, poly_pow, poly_sub};
use crate::rat::{CertRat, ExactRat};
use crate::schema::{CertBound, CertExpr, CertInterval, CertRelOp, RootFactor};
use crate::{Budget, CertError};

/// Verifies that `claimed` is the exact canonical coalesced solution interval set of
/// `lhs op rhs` over `Q` / `R`, certified by the strictly sorted split factorization.
#[allow(clippy::too_many_arguments)]
pub fn check_poly_ineq_q(
    op: CertRelOp,
    lhs: &CertExpr,
    rhs: &CertExpr,
    var: &str,
    claimed: &[CertInterval],
    leading: &CertRat,
    factors: &[RootFactor],
    budget: &Budget,
) -> Result<(), CertError> {
    let lead_exact = leading.to_exact(budget.max_int_bits)?;
    if lead_exact.is_zero() {
        return Err(CertError::NonCanonicalWitness);
    }
    validate_claimed_intervals(claimed, budget.max_int_bits)?;
    let (factored, parsed) = expand_sorted_factors(&lead_exact, factors, budget)?;
    let left_vec = normalize_poly_q(lhs, var, budget)?;
    let right_vec = normalize_poly_q(rhs, var, budget)?;
    let diff = poly_sub(&left_vec, &right_vec, budget.max_int_bits)?;
    if diff != factored {
        return Err(CertError::ConclusionMismatch);
    }
    let expected = build_canonical_intervals(op, lead_exact.sign_i8(), &parsed);
    if claimed != expected.as_slice() {
        return Err(CertError::ConclusionMismatch);
    }
    Ok(())
}

type ExpandedFactors = (Vec<ExactRat>, Vec<(CertRat, u32)>);

pub(crate) fn expand_sorted_factors(
    lead_exact: &ExactRat,
    factors: &[RootFactor],
    budget: &Budget,
) -> Result<ExpandedFactors, CertError> {
    let mut factored = vec![lead_exact.clone()];
    let mut prev_exact: Option<ExactRat> = None;
    let mut parsed = Vec::with_capacity(factors.len());
    for factor in factors {
        if factor.multiplicity == 0 {
            return Err(CertError::NonCanonicalWitness);
        }
        if factor.multiplicity > budget.max_exponent {
            return Err(CertError::BudgetExceeded("exponent"));
        }
        let r_exact = factor.root.to_exact(budget.max_int_bits)?;
        if let Some(prev) = &prev_exact
            && prev.cmp_exact(&r_exact) != core::cmp::Ordering::Less
        {
            return Err(CertError::NonCanonicalWitness);
        }
        let linear = vec![r_exact.neg(), ExactRat::one()];
        let powered = poly_pow(&linear, factor.multiplicity, budget)?;
        factored = poly_mul(&factored, &powered, budget)?;
        prev_exact = Some(r_exact);
        parsed.push((factor.root.clone(), factor.multiplicity));
    }
    Ok((factored, parsed))
}

pub(crate) fn validate_claimed_intervals(
    claimed: &[CertInterval],
    max_bits: u64,
) -> Result<(), CertError> {
    for iv in claimed {
        for bound in [&iv.lower, &iv.upper] {
            match &bound.value {
                Some(r) => {
                    r.to_exact(max_bits)?;
                }
                None if bound.closed => return Err(CertError::NonCanonicalWitness),
                None => {}
            }
        }
    }
    Ok(())
}

pub(crate) fn build_canonical_intervals(
    op: CertRelOp,
    lead_sign: i8,
    factors: &[(CertRat, u32)],
) -> Vec<CertInterval> {
    let k = factors.len();
    let include_zero = matches!(op, CertRelOp::Le | CertRelOp::Ge);
    let mut raw: Vec<CertInterval> = Vec::new();
    for cell in 0..=k {
        let sign = cell_sign(lead_sign, factors, cell);
        if sign_matches(op, sign) {
            let lower = if cell == 0 {
                CertBound {
                    value: None,
                    closed: false,
                }
            } else {
                CertBound {
                    value: Some(factors[cell - 1].0.clone()),
                    closed: false,
                }
            };
            let upper = if cell == k {
                CertBound {
                    value: None,
                    closed: false,
                }
            } else {
                CertBound {
                    value: Some(factors[cell].0.clone()),
                    closed: false,
                }
            };
            push_coalesced(&mut raw, CertInterval { lower, upper });
        }
        if cell < k && include_zero {
            let pt = factors[cell].0.clone();
            push_coalesced(
                &mut raw,
                CertInterval {
                    lower: CertBound {
                        value: Some(pt.clone()),
                        closed: true,
                    },
                    upper: CertBound {
                        value: Some(pt),
                        closed: true,
                    },
                },
            );
        }
    }
    raw
}

pub(crate) fn push_coalesced(out: &mut Vec<CertInterval>, next: CertInterval) {
    if let Some(prev) = out.last_mut()
        && prev.upper.value.is_some()
        && prev.upper.value == next.lower.value
        && (prev.upper.closed || next.lower.closed)
    {
        prev.upper = next.upper;
        return;
    }
    out.push(next);
}

fn cell_sign(lead_sign: i8, factors: &[(CertRat, u32)], cell: usize) -> i8 {
    let mut sign = lead_sign;
    for (_, mult) in &factors[cell..] {
        if mult % 2 == 1 {
            sign = -sign;
        }
    }
    sign
}

pub(crate) fn sign_matches(op: CertRelOp, sign: i8) -> bool {
    match op {
        CertRelOp::Lt => sign < 0,
        CertRelOp::Le => sign <= 0,
        CertRelOp::Gt => sign > 0,
        CertRelOp::Ge => sign >= 0,
    }
}
