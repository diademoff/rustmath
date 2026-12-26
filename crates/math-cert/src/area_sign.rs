//! Exact sign-change detection for polynomial area certificates.
use crate::CertError;
use crate::ode_poly_q::{poly_deriv, poly_eval, trim_poly};
use crate::rat::ExactRat;

type Poly = Vec<ExactRat>;

/// All sign-changing roots must be partition nodes. Each Sturm chain counts
/// distinct roots. Its last member is gcd(p,p'), lowering every multiplicity
/// by one, so alternating the counts retains exactly the odd multiplicities.
pub(super) fn check_partition(
    p: &[ExactRat],
    nodes: &[ExactRat],
    bits: u64,
) -> Result<(), CertError> {
    let [lower, interior @ .., upper] = nodes else {
        return Err(CertError::ProblemConclusionMismatch);
    };
    if nodes.windows(2).any(|w| !w[0].cmp_exact(&w[1]).is_lt()) {
        return Err(CertError::NonCanonicalWitness);
    }
    let mut current = p.to_vec();
    let mut odd = 0;
    let mut add = true;
    while current.len() > 1 {
        let (mut count, gcd) = count_open(&current, lower, upper, bits)?;
        for node in interior {
            if poly_eval(&current, node, bits)?.is_zero() {
                count -= 1;
            }
        }
        odd += if add { count } else { -count };
        add = !add;
        current = gcd;
    }
    if odd != 0 {
        return Err(CertError::ConclusionMismatch);
    }
    Ok(())
}

pub(crate) fn count_open(
    p: &[ExactRat],
    a: &ExactRat,
    b: &ExactRat,
    bits: u64,
) -> Result<(i64, Poly), CertError> {
    let mut prev = p.to_vec();
    let mut next = poly_deriv(p, bits)?;
    let mut left = side_sign(&prev, a, false, bits)?;
    let mut right = side_sign(&prev, b, true, bits)?;
    let mut count = 0;
    while !next.is_empty() {
        let l = side_sign(&next, a, false, bits)?;
        let r = side_sign(&next, b, true, bits)?;
        count += i64::from(l != left) - i64::from(r != right);
        left = l;
        right = r;
        let remainder = negative_remainder(prev, &next, bits)?;
        prev = next;
        next = remainder;
    }
    Ok((count, prev))
}

/// Evaluate just inside the interval. At a repeated endpoint root the
/// entire chain can vanish, so simply skipping zero entries would be wrong.
pub(crate) fn side_sign(
    p: &[ExactRat],
    x: &ExactRat,
    from_left: bool,
    bits: u64,
) -> Result<i8, CertError> {
    let mut sign = poly_eval(p, x, bits)?.sign_i8();
    if sign != 0 {
        return Ok(sign);
    }
    let mut deriv = poly_deriv(p, bits)?;
    let mut negate = from_left;
    while !deriv.is_empty() {
        sign = poly_eval(&deriv, x, bits)?.sign_i8();
        if sign != 0 {
            return Ok(if negate { -sign } else { sign });
        }
        deriv = poly_deriv(&deriv, bits)?;
        negate ^= from_left;
    }
    Err(CertError::NonCanonicalWitness)
}

fn negative_remainder(
    mut dividend: Poly,
    divisor: &[ExactRat],
    bits: u64,
) -> Result<Poly, CertError> {
    let leading = divisor.last().ok_or(CertError::NonCanonicalWitness)?;
    while dividend.len() >= divisor.len() {
        let shift = dividend.len() - divisor.len();
        let factor = dividend[dividend.len() - 1].checked_div(leading, bits)?;
        for (c, d) in dividend[shift..].iter_mut().zip(divisor) {
            *c = c.checked_sub(&factor.checked_mul(d, bits)?, bits)?;
        }
        dividend = trim_poly(dividend);
    }
    Ok(dividend.iter().map(ExactRat::neg).collect())
}

/// Strict Cauchy upper bound `B > 0` such that every real root `r` of `p` satisfies `|r| < B`.
pub(crate) fn cauchy_root_bound(p: &[ExactRat], bits: u64) -> Result<ExactRat, CertError> {
    let lc = p.last().ok_or(CertError::NonCanonicalWitness)?;
    if lc.is_zero() {
        return Err(CertError::NonCanonicalWitness);
    }
    let mut max_ratio = ExactRat::zero();
    for c in &p[..p.len().saturating_sub(1)] {
        let ratio = c.checked_div(lc, bits)?.abs();
        if ratio.cmp_exact(&max_ratio).is_gt() {
            max_ratio = ratio;
        }
    }
    let two = crate::rat::CertRat::from_int(2).to_exact(bits)?;
    max_ratio.checked_add(&two, bits)
}

fn extended_root_bound(
    p: &[ExactRat],
    listed: &[ExactRat],
    bits: u64,
) -> Result<ExactRat, CertError> {
    let mut bound = cauchy_root_bound(p, bits)?;
    let one = ExactRat::one();
    for r in listed {
        let needed = r.abs().checked_add(&one, bits)?;
        if needed.cmp_exact(&bound).is_gt() {
            bound = needed;
        }
    }
    Ok(bound)
}

/// Verifies every sign-changing (odd-multiplicity) real root of `p` appears in strictly sorted `listed`.
pub(crate) fn check_all_sign_changes_listed(
    p: &[ExactRat],
    listed: &[ExactRat],
    bits: u64,
) -> Result<(), CertError> {
    if p.len() <= 1 {
        return Ok(());
    }
    let bound = extended_root_bound(p, listed, bits)?;
    let mut nodes = Vec::with_capacity(listed.len() + 2);
    nodes.push(bound.neg());
    nodes.extend(listed.iter().cloned());
    nodes.push(bound);
    check_partition(p, &nodes, bits)
}

/// Verifies EVERY distinct real root of `p` (odd OR even multiplicity) appears in strictly sorted `listed`.
pub(crate) fn check_all_real_roots_listed(
    p: &[ExactRat],
    listed: &[ExactRat],
    bits: u64,
) -> Result<(), CertError> {
    if p.len() <= 1 {
        return Ok(());
    }
    let bound = extended_root_bound(p, listed, bits)?;
    let (distinct, _) = count_open(p, &bound.neg(), &bound, bits)?;
    let mut hits = 0i64;
    for r in listed {
        if poly_eval(p, r, bits)?.is_zero() {
            hits += 1;
        }
    }
    if distinct != hits {
        return Err(CertError::ConclusionMismatch);
    }
    Ok(())
}
