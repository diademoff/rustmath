//! Metered dynamic-evaluation field arithmetic over `Q(alpha)` defined by
//! square-free `M(a) = 0` with unique root `alpha in (lo, hi)`.
#![forbid(unsafe_code)]

use crate::real::{
    Meter, Result,
    arithmetic::{Interval, P, tarski},
};
use crate::{CertError, ExactRat as Q, poly_q};

pub(super) struct AlgField {
    min_poly: P,
    lo: Q,
    hi: Q,
}

impl AlgField {
    pub(super) fn new(min_poly: P, lo: Q, hi: Q) -> Self {
        Self { min_poly, lo, hi }
    }

    pub(super) fn reduce(&self, p: &[Q], m: &mut Meter<'_>) -> Result<P> {
        Ok(m.divide(p, &self.min_poly)?.1)
    }

    pub(super) fn sign(&self, p: &[Q], m: &mut Meter<'_>) -> Result<i8> {
        let r = self.reduce(p, m)?;
        if r.is_empty() {
            return Ok(0);
        }
        if r.len() == 1 {
            return Ok(r[0].sign_i8());
        }
        match tarski(
            &self.min_poly,
            Some(&r),
            Interval::Open(&self.lo, &self.hi),
            m,
        )? {
            -1 => Ok(-1),
            0 => Ok(0),
            1 => Ok(1),
            _ => Err(CertError::CompletenessUnproved),
        }
    }

    pub(super) fn mul(&self, a: &[Q], b: &[Q], m: &mut Meter<'_>) -> Result<P> {
        let prod = m.product(a, b)?;
        self.reduce(&prod, m)
    }

    pub(super) fn inv(&mut self, c: &[Q], m: &mut Meter<'_>) -> Result<P> {
        if self.sign(c, m)? == 0 {
            return Err(CertError::NonCanonicalWitness);
        }
        let mut r = self.reduce(c, m)?;
        let (g, u) = ext_gcd_u(&r, &self.min_poly, m)?;
        if g.is_empty() {
            return Err(CertError::NonCanonicalWitness);
        }
        if g.len() > 1 {
            let (next_m, rem) = m.divide(&self.min_poly, &g)?;
            if !rem.is_empty()
                || next_m.len() <= 1
                || tarski(&next_m, None, Interval::Open(&self.lo, &self.hi), m)? != 1
            {
                return Err(CertError::NonCanonicalWitness);
            }
            self.min_poly = next_m;
            r = self.reduce(&r, m)?;
            let (g2, u2) = ext_gcd_u(&r, &self.min_poly, m)?;
            if g2.len() != 1 {
                return Err(CertError::NonCanonicalWitness);
            }
            m.coefficients(u2.len())?;
            let scale = Q::one().checked_div(&g2[0], m.bits())?;
            let scaled = poly_q::poly_scale(&scale, &u2, m.bits())?;
            return self.reduce(&scaled, m);
        }
        m.coefficients(u.len())?;
        let scale = Q::one().checked_div(&g[0], m.bits())?;
        let scaled = poly_q::poly_scale(&scale, &u, m.bits())?;
        self.reduce(&scaled, m)
    }
}

fn ext_gcd_u(a: &[Q], b: &[Q], m: &mut Meter<'_>) -> Result<(P, P)> {
    let (mut r0, mut r1) = (a.to_vec(), b.to_vec());
    let (mut u0, mut u1) = (vec![Q::one()], Vec::new());
    while !r1.is_empty() {
        let (q, r2) = m.divide(&r0, &r1)?;
        let qu1 = m.product(&q, &u1)?;
        let u2 = m.combine(&u0, &qu1, true)?;
        r0 = r1;
        r1 = r2;
        u0 = u1;
        u1 = u2;
    }
    Ok((r0, u0))
}
