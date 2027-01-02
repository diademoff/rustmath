//! Exact comparison of real algebraic numbers with arbitrary defining
//! polynomials. Mathematical equality requires computation and a budget.
//! It is deliberately separate from structural equality of certificates.

mod arith;
mod compose;

use crate::{Boundary, Budget, Enclosure, Error, Poly, Q, Result};
use std::cmp::Ordering;

#[derive(Clone, Debug)]
pub struct ExactReal(Value);

#[derive(Clone, Debug)]
pub(super) enum Value {
    Rational(Q),
    Root(Root),
}

#[derive(Clone, Debug)]
pub(super) struct Root {
    pub(super) polynomial: Poly,
    pub(super) range: Enclosure,
    pub(super) before: Ordering,
}

impl ExactReal {
    pub fn rational(q: Q) -> Self {
        Self(Value::Rational(q))
    }

    /// Check uniqueness in a strict isolator, remove repeated factors and
    /// recognize rational values. The defining polynomial can be reducible.
    pub fn isolated(p: &Poly, range: Enclosure, b: &mut Budget) -> Result<Self> {
        b.work(1)?;
        let p = p.square_free(b)?;
        let before = crate::real::unique_sign(&p, &range, b)?;
        if let Some(q) = crate::real::on_grid(&p, range.lower(), range.upper(), b)? {
            return Ok(Self::rational(q));
        }
        Ok(Self(Value::Root(Root {
            polynomial: p,
            range,
            before,
        })))
    }

    pub fn as_rational(&self) -> Option<&Q> {
        match &self.0 {
            Value::Rational(q) => Some(q),
            Value::Root(_) => None,
        }
    }

    pub fn defining_polynomial(&self) -> Option<&Poly> {
        match &self.0 {
            Value::Rational(_) => None,
            Value::Root(root) => Some(&root.polynomial),
        }
    }

    pub fn isolator(&self) -> Enclosure {
        match &self.0 {
            Value::Rational(q) => Enclosure::point(q.clone()),
            Value::Root(root) => root.range.clone(),
        }
    }

    pub fn sign(&self, b: &mut Budget) -> Result<Ordering> {
        b.work(1)?;
        match &self.0 {
            Value::Rational(q) => Ok(q.sign()),
            Value::Root(root) => root.compare_q(&Q::zero(), b),
        }
    }

    pub fn try_cmp(&self, other: &Self, b: &mut Budget) -> Result<Ordering> {
        b.work(1)?;
        match (&self.0, &other.0) {
            (Value::Rational(q), Value::Rational(r)) => {
                b.bits(q.bits().max(r.bits()))?;
                Ok(q.cmp(r))
            }
            (Value::Root(a), Value::Rational(q)) => a.compare_q(q, b),
            (Value::Rational(q), Value::Root(a)) => Ok(a.compare_q(q, b)?.reverse()),
            (Value::Root(a), Value::Root(d)) => a.compare(d, b),
        }
    }

    pub fn sign_of(&self, poly: &Poly, b: &mut Budget) -> Result<Ordering> {
        b.work(1)?;
        match &self.0 {
            Value::Rational(q) => Ok(poly.eval(q, b)?.sign()),
            Value::Root(root) => root.sign_of(poly, b),
        }
    }

    /// Enclose the chosen root in a closed interval of width at most 2^-bits.
    pub fn enclose(&self, bits: u32, b: &mut Budget) -> Result<Enclosure> {
        b.work(1)?;
        let Value::Root(root) = &self.0 else {
            return Ok(self.isolator());
        };
        b.bits((bits as usize).saturating_add(1))?;
        let tolerance = Q::from(2).pow(-i64::from(bits), b)?;
        let mut range = root.range.clone();
        while range.width(b)? > tolerance {
            range = root.narrow(&range, b)?;
        }
        Ok(range)
    }
}

impl Boundary {
    pub fn exact_value(&self, b: &mut Budget) -> Result<ExactReal> {
        b.check()?;
        match self {
            Self::Exact(q) => Ok(ExactReal::rational(q.clone())),
            Self::Isolated {
                lower,
                upper,
                polynomial,
            } => ExactReal::isolated(polynomial, Enclosure::new(lower.clone(), upper.clone())?, b),
        }
    }
}

impl Root {
    pub(super) fn degree(&self) -> Result<usize> {
        self.polynomial
            .degree()
            .filter(|&d| d >= 2)
            .ok_or(Error::Invariant("invalid algebraic degree"))
    }

    pub(super) fn compare_q(&self, q: &Q, b: &mut Budget) -> Result<Ordering> {
        b.bits(q.bits())?;
        if q <= self.range.lower() {
            return Ok(Ordering::Greater);
        }
        if q >= self.range.upper() {
            return Ok(Ordering::Less);
        }
        let s = self.polynomial.eval(q, b)?.sign();
        if s == Ordering::Equal {
            return Ok(Ordering::Equal);
        }
        Ok(if s == self.before {
            Ordering::Greater
        } else {
            Ordering::Less
        })
    }

    pub(super) fn narrow(&self, range: &Enclosure, b: &mut Budget) -> Result<Enclosure> {
        let mid = range.midpoint(b)?;
        match self.compare_q(&mid, b)? {
            Ordering::Less => Enclosure::new(range.lower().clone(), mid),
            Ordering::Greater => Enclosure::new(mid, range.upper().clone()),
            Ordering::Equal => Ok(Enclosure::point(mid)),
        }
    }

    pub(super) fn compare(&self, other: &Self, b: &mut Budget) -> Result<Ordering> {
        if self.range.upper() <= other.range.lower() {
            return Ok(Ordering::Less);
        }
        if other.range.upper() <= self.range.lower() {
            return Ok(Ordering::Greater);
        }
        let mut lo = self.range.lower().max(other.range.lower()).clone();
        let mut hi = self.range.upper().min(other.range.upper()).clone();
        // One endpoint can coincide with the other number. Only roots
        // strictly inside the intersection can possibly be equal.
        if !self.compare_q(&lo, b)?.is_gt() || !other.compare_q(&hi, b)?.is_lt() {
            return Ok(Ordering::Less);
        }
        if !other.compare_q(&lo, b)?.is_gt() || !self.compare_q(&hi, b)?.is_lt() {
            return Ok(Ordering::Greater);
        }
        // The gcd divides the square-free first polynomial. It has at
        // most one root here and neither endpoint can be that root.
        let common = self.polynomial.gcd(&other.polynomial, b)?;
        if common.eval(&lo, b)?.sign() != common.eval(&hi, b)?.sign() {
            return Ok(Ordering::Equal);
        }
        // Distinct real roots have positive separation. Bisect only the
        // common part until a rational point separates the two values.
        loop {
            let mid = lo.midpoint(&hi, b)?;
            let side = self.compare_q(&mid, b)?;
            let other_side = other.compare_q(&mid, b)?;
            if side != other_side {
                return Ok(side.cmp(&other_side));
            }
            match side {
                Ordering::Less => hi = mid,
                Ordering::Greater => lo = mid,
                Ordering::Equal => return Err(Error::Invariant("unexpected common root")),
            }
        }
    }

    pub(super) fn sign_of(&self, poly: &Poly, b: &mut Budget) -> Result<Ordering> {
        let (_, rem) = poly.div_rem(&self.polynomial, b)?;
        if rem.is_constant() {
            return Ok(rem.coefficient(0).sign());
        }
        let common = self.polynomial.gcd(&rem, b)?;
        let mut range = self.range.clone();
        if common.eval(range.lower(), b)?.sign() != common.eval(range.upper(), b)?.sign() {
            return Ok(Ordering::Equal);
        }
        // The remainder is nonzero at this root. Enclosures converge to
        // its value. Equal signs at the two endpoints alone are insufficient.
        loop {
            if let Some(sign) = rem.range(&range, b)?.sign() {
                return Ok(sign);
            }
            range = self.narrow(&range, b)?;
        }
    }
}
