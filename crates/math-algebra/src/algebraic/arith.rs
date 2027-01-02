//! Exact field operations, integer powers and real roots on algebraic numbers.
//!
//! Unary and rational-mixed operations transform the defining polynomial in
//! place without increasing degree. Binary operations between irrationals form
//! a composed polynomial via companion matrices, eliminate rational collapse
//! exactly, and isolate the resulting irrational root with a precomputed Sturm
//! sequence.

use super::compose::{
    MAX_COMPOSED_DEGREE, SturmIsolator, charpoly_faddeev, check_composed_degree, kronecker_product,
    kronecker_sum, mult_matrix_rows, pow_mod_poly,
};
use super::{ExactReal, Root, Value};
use crate::{Budget, Enclosure, Error, Poly, Q, Result};
use std::cmp::Ordering;

impl ExactReal {
    pub fn neg(&self, b: &mut Budget) -> Result<Self> {
        b.work(1)?;
        match &self.0 {
            Value::Rational(q) => {
                b.bits(q.bits())?;
                Ok(Self::rational(q.neg()))
            }
            Value::Root(root) => Ok(Self(Value::Root(neg_root(root, b)?))),
        }
    }

    pub fn abs(&self, b: &mut Budget) -> Result<Self> {
        if self.sign(b)?.is_lt() {
            self.neg(b)
        } else {
            Ok(self.clone())
        }
    }

    pub fn inv(&self, b: &mut Budget) -> Result<Self> {
        b.work(1)?;
        match &self.0 {
            Value::Rational(q) => Ok(Self::rational(Q::one().div(q, b)?)),
            Value::Root(root) => Ok(Self(Value::Root(inv_root(root, b)?))),
        }
    }

    pub fn add(&self, other: &Self, b: &mut Budget) -> Result<Self> {
        b.work(1)?;
        match (&self.0, &other.0) {
            (Value::Rational(a), Value::Rational(c)) => Ok(Self::rational(a.add(c, b)?)),
            (Value::Root(r), Value::Rational(q)) | (Value::Rational(q), Value::Root(r)) => {
                Ok(Self(Value::Root(shift_root(r, q, b)?)))
            }
            (Value::Root(a), Value::Root(c)) => add_roots(a, c, b),
        }
    }

    pub fn sub(&self, other: &Self, b: &mut Budget) -> Result<Self> {
        b.work(1)?;
        if let (Value::Rational(a), Value::Rational(c)) = (&self.0, &other.0) {
            return Ok(Self::rational(a.sub(c, b)?));
        }
        let neg_other = other.neg(b)?;
        self.add(&neg_other, b)
    }

    pub fn mul(&self, other: &Self, b: &mut Budget) -> Result<Self> {
        b.work(1)?;
        match (&self.0, &other.0) {
            (Value::Rational(a), Value::Rational(c)) => Ok(Self::rational(a.mul(c, b)?)),
            (Value::Root(r), Value::Rational(q)) | (Value::Rational(q), Value::Root(r)) => {
                scale_exact(r, q, b)
            }
            (Value::Root(a), Value::Root(c)) => mul_roots(a, c, b),
        }
    }

    pub fn div(&self, other: &Self, b: &mut Budget) -> Result<Self> {
        b.work(1)?;
        if let (Value::Rational(a), Value::Rational(c)) = (&self.0, &other.0) {
            return Ok(Self::rational(a.div(c, b)?));
        }
        let inv_other = other.inv(b)?;
        self.mul(&inv_other, b)
    }

    pub fn pow(&self, exponent: i64, b: &mut Budget) -> Result<Self> {
        b.work(1)?;
        match &self.0 {
            Value::Rational(q) => Ok(Self::rational(q.pow(exponent, b)?)),
            Value::Root(root) => {
                if exponent == 0 {
                    return Ok(Self::rational(Q::one()));
                }
                let base = if exponent < 0 {
                    inv_root(root, b)?
                } else {
                    root.clone()
                };
                let n = exponent.unsigned_abs();
                if n == 1 {
                    return Ok(Self(Value::Root(base)));
                }
                pow_root(&base, n, b)
            }
        }
    }

    pub fn sqrt(&self, b: &mut Budget) -> Result<Self> {
        self.nth_root(2, b)
    }

    pub fn nth_root(&self, degree: u64, b: &mut Budget) -> Result<Self> {
        b.work(1)?;
        if degree == 0 {
            return Err(Error::Unsupported("root degree must be positive"));
        }
        if degree == 1 {
            return Ok(self.clone());
        }
        let sign = self.sign(b)?;
        if degree.is_multiple_of(2) && sign.is_lt() {
            return Err(Error::Unsupported("even root requires a nonnegative value"));
        }
        if sign.is_eq() {
            return Ok(Self::rational(Q::zero()));
        }
        if sign.is_lt() {
            return self.neg(b)?.nth_root(degree, b)?.neg(b);
        }
        match &self.0 {
            Value::Rational(q) => rational_nth_root(q, degree, b),
            Value::Root(root) => root_nth_root(root, degree, b),
        }
    }
}

fn neg_root(root: &Root, b: &mut Budget) -> Result<Root> {
    let d = root.degree()?;
    let coeffs = root.polynomial.coefficients();
    b.reserve(coeffs.len().saturating_mul(size_of::<Q>()))?;
    let mut out = Vec::with_capacity(coeffs.len());
    for (i, c) in coeffs.iter().enumerate() {
        b.bits(c.bits())?;
        if (d - i) % 2 == 1 {
            out.push(c.neg());
        } else {
            out.push(c.clone());
        }
    }
    let range = Enclosure::new(root.range.upper().neg(), root.range.lower().neg())?;
    let before = if d % 2 == 1 {
        root.before
    } else {
        root.before.reverse()
    };
    Ok(Root {
        polynomial: Poly::from_coefficients(out),
        range,
        before,
    })
}

fn inv_root(root: &Root, b: &mut Budget) -> Result<Root> {
    let mut range = root.range.clone();
    while range.contains(&Q::zero()) {
        range = root.narrow(&range, b)?;
    }
    let coeffs = root.polynomial.coefficients();
    let lead_zeros = coeffs.iter().take_while(|c| c.is_zero()).count();
    let tail = &coeffs[lead_zeros..];
    b.reserve(tail.len().saturating_mul(size_of::<Q>()))?;
    let reversed = tail.iter().rev().cloned().collect();
    let polynomial = Poly::from_coefficients(reversed).monic(b)?;
    let inv_range = Enclosure::new(
        Q::one().div(range.upper(), b)?,
        Q::one().div(range.lower(), b)?,
    )?;
    let before = polynomial.eval(inv_range.lower(), b)?.sign();
    let after = polynomial.eval(inv_range.upper(), b)?.sign();
    if before.is_eq() || after != before.reverse() {
        return Err(Error::Invariant("reciprocal isolator failed sign check"));
    }
    Ok(Root {
        polynomial,
        range: inv_range,
        before,
    })
}

fn shift_root(root: &Root, shift: &Q, b: &mut Budget) -> Result<Root> {
    if shift.is_zero() {
        return Ok(root.clone());
    }
    let linear = Poly::from_coefficients(vec![shift.neg(), Q::one()]);
    let mut shifted = Poly::zero();
    for c in root.polynomial.coefficients().iter().rev() {
        shifted = shifted
            .mul(&linear, b)?
            .add(&Poly::constant(c.clone()), b)?;
    }
    let range = Enclosure::new(
        root.range.lower().add(shift, b)?,
        root.range.upper().add(shift, b)?,
    )?;
    Ok(Root {
        polynomial: shifted,
        range,
        before: root.before,
    })
}

fn scale_root(root: &Root, factor: &Q, b: &mut Budget) -> Result<Root> {
    if factor.is_one() {
        return Ok(root.clone());
    }
    if factor == &Q::from(-1) {
        return neg_root(root, b);
    }
    let d = root.degree()?;
    let coeffs = root.polynomial.coefficients();
    b.reserve(coeffs.len().saturating_mul(size_of::<Q>()))?;
    let mut out = vec![Q::zero(); coeffs.len()];
    let mut q_pow = Q::one();
    for i in (0..=d).rev() {
        out[i] = coeffs[i].mul(&q_pow, b)?;
        if i > 0 {
            q_pow = q_pow.mul(factor, b)?;
        }
    }
    let (range, before) = if factor.sign().is_gt() {
        let lo = root.range.lower().mul(factor, b)?;
        let hi = root.range.upper().mul(factor, b)?;
        (Enclosure::new(lo, hi)?, root.before)
    } else {
        let lo = root.range.upper().mul(factor, b)?;
        let hi = root.range.lower().mul(factor, b)?;
        let sign = if d % 2 == 1 {
            root.before
        } else {
            root.before.reverse()
        };
        (Enclosure::new(lo, hi)?, sign)
    };
    Ok(Root {
        polynomial: Poly::from_coefficients(out),
        range,
        before,
    })
}

fn scale_exact(root: &Root, factor: &Q, b: &mut Budget) -> Result<ExactReal> {
    if factor.is_zero() {
        return Ok(ExactReal::rational(Q::zero()));
    }
    Ok(ExactReal(Value::Root(scale_root(root, factor, b)?)))
}

fn add_roots(a: &Root, c: &Root, b: &mut Budget) -> Result<ExactReal> {
    if a.polynomial == c.polynomial && a.range == c.range {
        return scale_exact(a, &Q::from(2), b);
    }
    let rows = kronecker_sum(&a.polynomial, &c.polynomial, b)?;
    let sq = charpoly_faddeev(&rows, b)?.square_free(b)?;
    let factors = sq.split_rational(b)?;
    if !factors.roots.is_empty() {
        let neg_c = neg_root(c, b)?;
        for (q, _) in &factors.roots {
            let target = shift_root(&neg_c, q, b)?;
            if a.compare(&target, b)?.is_eq() {
                return Ok(ExactReal::rational(q.clone()));
            }
        }
    }
    let poly = factors.cofactor.monic(b)?;
    if poly.is_constant() {
        return Err(Error::Invariant("sum missing from composed polynomial"));
    }
    isolate_pair(&poly, a, c, |u, v, b| u.add(v, b), b)
}

fn mul_roots(a: &Root, c: &Root, b: &mut Budget) -> Result<ExactReal> {
    if a.polynomial == c.polynomial && a.range == c.range {
        return pow_root(a, 2, b);
    }
    let rows = kronecker_product(&a.polynomial, &c.polynomial, b)?;
    let sq = charpoly_faddeev(&rows, b)?.square_free(b)?;
    let factors = sq.split_rational(b)?;
    if factors.roots.iter().any(|(q, _)| !q.is_zero()) {
        let inv_c = inv_root(c, b)?;
        for (q, _) in &factors.roots {
            if q.is_zero() {
                continue;
            }
            let target = scale_root(&inv_c, q, b)?;
            if a.compare(&target, b)?.is_eq() {
                return Ok(ExactReal::rational(q.clone()));
            }
        }
    }
    let poly = factors.cofactor.monic(b)?;
    if poly.is_constant() {
        return Err(Error::Invariant("product missing from composed polynomial"));
    }
    isolate_pair(&poly, a, c, |u, v, b| u.mul(v, b), b)
}

fn isolate_pair(
    poly: &Poly,
    a: &Root,
    c: &Root,
    combine: impl Fn(&Enclosure, &Enclosure, &mut Budget) -> Result<Enclosure>,
    b: &mut Budget,
) -> Result<ExactReal> {
    let isolator = SturmIsolator::new(poly, b)?;
    let mut box_a = a.range.clone();
    let mut box_c = c.range.clone();
    loop {
        b.work(1)?;
        let candidate = combine(&box_a, &box_c, b)?;
        if let Some(before) = isolator.unique_sign(&candidate, b)? {
            return Ok(ExactReal(Value::Root(Root {
                polynomial: poly.clone(),
                range: candidate,
                before,
            })));
        }
        if box_a.width(b)? >= box_c.width(b)? {
            box_a = a.narrow(&box_a, b)?;
        } else {
            box_c = c.narrow(&box_c, b)?;
        }
    }
}

fn pow_root(root: &Root, n: u64, b: &mut Budget) -> Result<ExactReal> {
    let m = root.degree()?;
    check_composed_degree(m, 1)?;
    let rem = pow_mod_poly(&root.polynomial, n, b)?;
    if rem.is_constant() {
        return Ok(ExactReal::rational(rem.coefficient(0)));
    }
    if rem.degree() == Some(1) {
        let scaled = scale_root(root, &rem.coefficient(1), b)?;
        return Ok(ExactReal(Value::Root(shift_root(
            &scaled,
            &rem.coefficient(0),
            b,
        )?)));
    }
    let rows = mult_matrix_rows(&rem, &root.polynomial, b)?;
    let sq = charpoly_faddeev(&rows, b)?.square_free(b)?;
    let factors = sq.split_rational(b)?;
    for (q, _) in &factors.roots {
        let diff = rem.sub(&Poly::constant(q.clone()), b)?;
        if root.sign_of(&diff, b)?.is_eq() {
            return Ok(ExactReal::rational(q.clone()));
        }
    }
    let poly = factors.cofactor.monic(b)?;
    if poly.is_constant() {
        return Err(Error::Invariant("power missing from composed polynomial"));
    }
    isolate_power(&poly, root, n, b)
}

fn isolate_power(poly: &Poly, root: &Root, n: u64, b: &mut Budget) -> Result<ExactReal> {
    let exp = i64::try_from(n).map_err(|_| math_kernel::Resource::IntegerBits)?;
    let isolator = SturmIsolator::new(poly, b)?;
    let mut box_a = root.range.clone();
    while box_a.contains(&Q::zero()) {
        box_a = root.narrow(&box_a, b)?;
    }
    loop {
        b.work(1)?;
        let candidate = box_a.pow(exp, b)?;
        if let Some(before) = isolator.unique_sign(&candidate, b)? {
            return Ok(ExactReal(Value::Root(Root {
                polynomial: poly.clone(),
                range: candidate,
                before,
            })));
        }
        box_a = root.narrow(&box_a, b)?;
    }
}

fn dyadic(power: i128, b: &mut Budget) -> Result<Q> {
    let power = i64::try_from(power).map_err(|_| math_kernel::Resource::IntegerBits)?;
    Q::from(2).pow(power, b)
}

/// For `0 < lo_x <= hi_x`, returns `(lo, hi)` with `0 < lo^d < lo_x <= hi_x < hi^d`.
fn dyadic_root_bounds(lo_x: &Q, hi_x: &Q, degree: u64, b: &mut Budget) -> Result<(Q, Q)> {
    let d = i128::from(degree);
    let lo_exp = (lo_x.upper_exponent() - 2).div_euclid(d);
    let hi_exp = (hi_x.upper_exponent() + d - 1).div_euclid(d);
    Ok((dyadic(lo_exp, b)?, dyadic(hi_exp, b)?))
}

fn rational_nth_root(q: &Q, degree: u64, b: &mut Budget) -> Result<ExactReal> {
    if let Some(exact) = q.exact_root(degree, b)? {
        return Ok(ExactReal::rational(exact));
    }
    let d = usize::try_from(degree)
        .map_err(|_| Error::Unsupported("composed algebraic degree exceeds limit"))?;
    if d > MAX_COMPOSED_DEGREE {
        return Err(Error::Unsupported(
            "composed algebraic degree exceeds limit",
        ));
    }
    b.reserve((d + 1).saturating_mul(size_of::<Q>()))?;
    let mut coeffs = vec![Q::zero(); d + 1];
    coeffs[0] = q.neg();
    coeffs[d] = Q::one();
    let (lo, hi) = dyadic_root_bounds(q, q, degree, b)?;
    Ok(ExactReal(Value::Root(Root {
        polynomial: Poly::from_coefficients(coeffs),
        range: Enclosure::new(lo, hi)?,
        before: Ordering::Less,
    })))
}

fn compose_poly_pow(poly: &Poly, d: usize, b: &mut Budget) -> Result<Poly> {
    let m = poly
        .degree()
        .filter(|&deg| deg >= 2)
        .ok_or(Error::Invariant("invalid algebraic degree"))?;
    let total = check_composed_degree(m, d)?;
    b.reserve((total + 1).saturating_mul(size_of::<Q>()))?;
    let mut coeffs = vec![Q::zero(); total + 1];
    for (i, c) in poly.coefficients().iter().enumerate() {
        coeffs[i * d] = c.clone();
    }
    Ok(Poly::from_coefficients(coeffs))
}

fn root_nth_root(root: &Root, degree: u64, b: &mut Budget) -> Result<ExactReal> {
    let d = usize::try_from(degree)
        .map_err(|_| Error::Unsupported("composed algebraic degree exceeds limit"))?;
    let exp = i64::try_from(degree).map_err(|_| math_kernel::Resource::IntegerBits)?;
    let composed = compose_poly_pow(&root.polynomial, d, b)?;
    let sq = composed.square_free(b)?;
    let poly = sq.split_rational(b)?.cofactor.monic(b)?;
    if poly.is_constant() {
        return Err(Error::Invariant("root missing from composed polynomial"));
    }
    let mut box_a = root.range.clone();
    while !box_a.lower().sign().is_gt() {
        box_a = root.narrow(&box_a, b)?;
    }
    let (mut lo, mut hi) = dyadic_root_bounds(box_a.lower(), box_a.upper(), degree, b)?;
    let isolator = SturmIsolator::new(&poly, b)?;
    loop {
        b.work(1)?;
        let candidate = Enclosure::new(lo.clone(), hi.clone())?;
        if let Some(before) = isolator.unique_sign(&candidate, b)? {
            return Ok(ExactReal(Value::Root(Root {
                polynomial: poly,
                range: candidate,
                before,
            })));
        }
        let mid = lo.midpoint(&hi, b)?;
        let mid_pow = mid.pow(exp, b)?;
        match root.compare_q(&mid_pow, b)? {
            Ordering::Less => hi = mid,
            Ordering::Greater => lo = mid,
            Ordering::Equal => return Err(Error::Invariant("unexpected rational power of root")),
        }
    }
}
