//! Independent Micro-TCB checker for univariate polynomial degree and
//! Euclidean remainder over `Q[x]`.
//!
//! - Degree(`P`) = `d`: `P` is a canonical nonzero polynomial with `deg(P) = d`
//!   (no trailing zero coefficient, `len(P) = d + 1`).
//! - Remainder(`A`, `B`) = `R`: explicit quotient `Q` satisfies
//!   `A == B * Q + R` with `B != 0` and either `R == 0` or `deg(R) < deg(B)`.

use crate::rat::{CertRat, ExactRat};
use crate::{Budget, CertError};

/// Verifies a univariate polynomial degree claim `deg(poly) = degree`.
pub fn check_poly_deg_q(poly: &[CertRat], degree: u32, budget: &Budget) -> Result<(), CertError> {
    let decoded = decode_poly(poly, budget)?;
    if decoded.is_empty() {
        return Err(CertError::NonCanonicalWitness);
    }
    let actual =
        u32::try_from(decoded.len() - 1).map_err(|_| CertError::BudgetExceeded("degree"))?;
    if actual != degree {
        return Err(CertError::ConclusionMismatch);
    }
    Ok(())
}

/// Verifies a univariate polynomial remainder claim `rem(dividend, divisor) = remainder`
/// using explicit quotient witness `quotient`.
pub fn check_poly_rem_q(
    dividend: &[CertRat],
    divisor: &[CertRat],
    remainder: &[CertRat],
    quotient: &[CertRat],
    budget: &Budget,
) -> Result<(), CertError> {
    let a = decode_poly(dividend, budget)?;
    let b = decode_poly(divisor, budget)?;
    let r = decode_poly(remainder, budget)?;
    let q = decode_poly(quotient, budget)?;
    if b.is_empty() {
        return Err(CertError::NonCanonicalWitness);
    }
    // Canonical remainder bound: R == 0 or deg(R) < deg(B).
    if !r.is_empty() && r.len() >= b.len() {
        return Err(CertError::ConclusionMismatch);
    }
    let bq = poly_mul(&b, &q, budget)?;
    let recon = poly_add(&bq, &r, budget)?;
    if recon != a {
        return Err(CertError::ConclusionMismatch);
    }
    Ok(())
}

fn decode_poly(coeffs: &[CertRat], budget: &Budget) -> Result<Vec<ExactRat>, CertError> {
    if coeffs.len() > budget.max_degree.saturating_add(1) {
        return Err(CertError::BudgetExceeded("degree"));
    }
    let mut out = Vec::with_capacity(coeffs.len());
    for c in coeffs {
        out.push(c.to_exact(budget.max_int_bits)?);
    }
    if out.last().is_some_and(ExactRat::is_zero) {
        return Err(CertError::NonCanonicalWitness);
    }
    Ok(out)
}

fn poly_add(a: &[ExactRat], b: &[ExactRat], budget: &Budget) -> Result<Vec<ExactRat>, CertError> {
    let len = a.len().max(b.len());
    let mut out = Vec::with_capacity(len);
    for i in 0..len {
        let x = a.get(i).cloned().unwrap_or_else(ExactRat::zero);
        let y = b.get(i).cloned().unwrap_or_else(ExactRat::zero);
        out.push(x.checked_add(&y, budget.max_int_bits)?);
    }
    while out.last().is_some_and(ExactRat::is_zero) {
        out.pop();
    }
    Ok(out)
}

fn poly_mul(a: &[ExactRat], b: &[ExactRat], budget: &Budget) -> Result<Vec<ExactRat>, CertError> {
    if a.is_empty() || b.is_empty() {
        return Ok(Vec::new());
    }
    let deg = (a.len() - 1).saturating_add(b.len() - 1);
    if deg > budget.max_degree {
        return Err(CertError::BudgetExceeded("degree"));
    }
    let mut out = vec![ExactRat::zero(); deg + 1];
    for (i, ai) in a.iter().enumerate() {
        if ai.is_zero() {
            continue;
        }
        for (j, bj) in b.iter().enumerate() {
            if bj.is_zero() {
                continue;
            }
            let prod = ai.checked_mul(bj, budget.max_int_bits)?;
            out[i + j] = out[i + j].checked_add(&prod, budget.max_int_bits)?;
        }
    }
    while out.last().is_some_and(ExactRat::is_zero) {
        out.pop();
    }
    Ok(out)
}
