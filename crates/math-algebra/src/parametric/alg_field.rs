//! Exact dynamic-evaluation arithmetic over a simple real algebraic extension
//! `Q(alpha)` defined by square-free `M(a) = 0` with unique root `alpha in (lo, hi)`.
#![forbid(unsafe_code)]

use crate::{Budget, Error, Poly, Q, Result};
use std::cmp::Ordering;

pub(super) struct AlgField {
    min_poly: Poly,
    lo: Q,
    hi: Q,
}

impl AlgField {
    pub(super) fn new(min_poly: Poly, lo: Q, hi: Q) -> Self {
        Self { min_poly, lo, hi }
    }

    pub(super) fn reduce(&self, p: &Poly, b: &mut Budget) -> Result<Poly> {
        Ok(p.div_rem(&self.min_poly, b)?.1)
    }

    pub(super) fn sign(&self, p: &Poly, b: &mut Budget) -> Result<i8> {
        let r = self.reduce(p, b)?;
        if r.is_zero() {
            return Ok(0);
        }
        if r.is_constant() {
            return Ok(q_sign(r.leading().ok_or(Error::Invariant("const"))?));
        }
        let s = tarski_open(&self.min_poly, Some(&r), &self.lo, &self.hi, b)?;
        match s {
            -1 => Ok(-1),
            0 => Ok(0),
            1 => Ok(1),
            _ => Err(Error::Invariant("non-unique root in isolator")),
        }
    }

    pub(super) fn mul(&self, a: &Poly, c: &Poly, b: &mut Budget) -> Result<Poly> {
        self.reduce(&a.mul(c, b)?, b)
    }

    /// Invert `c` in `Q[a]/(M(a))` assuming `c(alpha) != 0`.
    /// Splits `M` dynamically if `gcd(c, M)` is nontrivial.
    pub(super) fn inv(&mut self, c: &Poly, b: &mut Budget) -> Result<Poly> {
        if self.sign(c, b)? == 0 {
            return Err(Error::DivisionByZero);
        }
        let mut r = self.reduce(c, b)?;
        let (g, u) = ext_gcd_poly(&r, &self.min_poly, b)?;
        if g.is_zero() {
            return Err(Error::DivisionByZero);
        }
        if g.degree().unwrap_or(0) >= 1 {
            self.min_poly = self.min_poly.exact_div(&g, b)?.monic(b)?;
            r = self.reduce(&r, b)?;
            let (g2, u2) = ext_gcd_poly(&r, &self.min_poly, b)?;
            if g2.degree().unwrap_or(0) != 0 {
                return Err(Error::Invariant("dynamic split failed"));
            }
            let inv_g = Q::one().div(g2.leading().ok_or(Error::DivisionByZero)?, b)?;
            return self.reduce(&u2.scale(&inv_g, b)?, b);
        }
        let inv_g = Q::one().div(g.leading().ok_or(Error::DivisionByZero)?, b)?;
        self.reduce(&u.scale(&inv_g, b)?, b)
    }
}

fn q_sign(q: &Q) -> i8 {
    match q.cmp(&Q::zero()) {
        Ordering::Less => -1,
        Ordering::Equal => 0,
        Ordering::Greater => 1,
    }
}

fn ext_gcd_poly(a: &Poly, c: &Poly, b: &mut Budget) -> Result<(Poly, Poly)> {
    let (mut r0, mut r1) = (a.clone(), c.clone());
    let (mut u0, mut u1) = (Poly::one(), Poly::zero());
    while !r1.is_zero() {
        b.work(1)?;
        let (q, r2) = r0.div_rem(&r1, b)?;
        let u2 = u0.sub(&q.mul(&u1, b)?, b)?;
        r0 = r1;
        r1 = r2;
        u0 = u1;
        u1 = u2;
    }
    Ok((r0, u0))
}

/// Exact Sylvester-Tarski query on `(lo, hi)` where `p(lo) != 0` and `p(hi) != 0`.
fn tarski_open(p: &Poly, h: Option<&Poly>, lo: &Q, hi: &Q, b: &mut Budget) -> Result<isize> {
    let mut a = p.clone();
    let mut d = p.derivative(b)?;
    if let Some(h) = h {
        let r = h.div_rem(p, b)?.1;
        d = d.mul(&r, b)?.div_rem(p, b)?.1;
    }
    let mut total = 0isize;
    let mut prev = [0i8; 2];
    loop {
        let pair = [q_sign(&a.eval(lo, b)?), q_sign(&a.eval(hi, b)?)];
        for ((last, sign), weight) in prev.iter_mut().zip(pair).zip([1isize, -1]) {
            if *last * sign < 0 {
                total += weight;
            }
            if sign != 0 {
                *last = sign;
            }
        }
        if d.is_zero() {
            return Ok(total);
        }
        let rem = a.div_rem(&d, b)?.1;
        a = d;
        d = if let Some(lead) = rem.leading() {
            let abs_l = if *lead < Q::zero() {
                lead.neg()
            } else {
                lead.clone()
            };
            let scale = Q::one().neg().div(&abs_l, b)?;
            rem.scale(&scale, b)?
        } else {
            Poly::zero()
        };
    }
}
