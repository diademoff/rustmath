//! Closed rational enclosures with outward error bounds and certified
//! interval Newton contraction for univariate polynomials.
//!
//! Every operation requires its operands to be defined throughout their
//! boxes. No rounding through a binary floating-point type occurs here.

use crate::{Budget, Error, Poly, Q, Result};
use math_kernel::Resource;
use std::cmp::Ordering;

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Enclosure {
    lower: Q,
    upper: Q,
}

/// Outcome of a certified interval Newton step or refinement on a closed
/// rational box `X` for a polynomial `P`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum NewtonOutcome {
    /// `0 ∉ P'(X)` and `N(X) ⊆ X`: proves a unique real root lies in the box.
    UniqueRoot(Enclosure),
    /// `0 ∉ P'(X)` and `X ∩ N(X) = ∅`: proves `P` has no real root in `X`.
    NoRoot,
    /// `0 ∉ P'(X)` and `X ∩ N(X)` is nonempty without proving `N(X) ⊆ X`:
    /// any root in `X` must lie inside the contracted box.
    Contracted(Enclosure),
    /// The regularity precondition `0 ∉ P'(X)` was not certified on `X`.
    Indeterminate,
}

impl Enclosure {
    pub fn new(lower: Q, upper: Q) -> Result<Self> {
        if lower > upper {
            return Err(Error::Unsupported("reversed interval endpoints"));
        }
        Ok(Self { lower, upper })
    }

    pub fn point(value: Q) -> Self {
        Self {
            lower: value.clone(),
            upper: value,
        }
    }

    /// Construct `[center - radius, center + radius]` from a rational ball.
    pub fn from_ball(center: Q, radius: Q, b: &mut Budget) -> Result<Self> {
        if radius.sign().is_lt() {
            return Err(Error::Unsupported("ball radius must be nonnegative"));
        }
        Self::new(center.sub(&radius, b)?, center.add(&radius, b)?)
    }

    pub fn lower(&self) -> &Q {
        &self.lower
    }
    pub fn upper(&self) -> &Q {
        &self.upper
    }
    pub fn is_point(&self) -> bool {
        self.lower == self.upper
    }
    pub fn contains(&self, x: &Q) -> bool {
        &self.lower <= x && x <= &self.upper
    }
    pub fn subset_of(&self, other: &Self) -> bool {
        other.lower <= self.lower && self.upper <= other.upper
    }

    /// A box that straddles or only touches zero gives no exact sign,
    /// unless it is the singleton zero.
    pub fn sign(&self) -> Option<Ordering> {
        let s = self.lower.sign();
        (s == self.upper.sign()).then_some(s)
    }

    pub fn width(&self, b: &mut Budget) -> Result<Q> {
        self.upper.sub(&self.lower, b)
    }
    pub fn radius(&self, b: &mut Budget) -> Result<Q> {
        self.width(b)?.div(&Q::from(2), b)
    }
    pub fn midpoint(&self, b: &mut Budget) -> Result<Q> {
        self.lower.midpoint(&self.upper, b)
    }
    pub fn neg(&self) -> Self {
        Self {
            lower: self.upper.neg(),
            upper: self.lower.neg(),
        }
    }
    pub fn abs(&self) -> Self {
        if !self.lower.sign().is_lt() {
            self.clone()
        } else if !self.upper.sign().is_gt() {
            self.neg()
        } else {
            Self {
                lower: Q::zero(),
                upper: self.lower.abs().max(self.upper.abs()),
            }
        }
    }
    pub fn hull(&self, other: &Self) -> Self {
        Self {
            lower: self.lower().min(other.lower()).clone(),
            upper: self.upper().max(other.upper()).clone(),
        }
    }
    pub fn intersection(&self, other: &Self) -> Option<Self> {
        let lower = self.lower().max(other.lower());
        let upper = self.upper().min(other.upper());
        (lower <= upper).then(|| Self {
            lower: lower.clone(),
            upper: upper.clone(),
        })
    }

    /// Round endpoints outward to multiples of `2^(-bits)`, preserving inclusion.
    pub fn round_outward(&self, bits: u32, b: &mut Budget) -> Result<Self> {
        b.check()?;
        if bits == 0 {
            return Self::new(self.lower.floor(b)?, self.upper.ceil(b)?);
        }
        b.bits((bits as usize).saturating_add(1))?;
        let scale = Q::from(2).pow(i64::from(bits), b)?;
        let lo = self.lower.mul(&scale, b)?.floor(b)?.div(&scale, b)?;
        let hi = self.upper.mul(&scale, b)?.ceil(b)?.div(&scale, b)?;
        Self::new(lo, hi)
    }

    pub fn add(&self, other: &Self, b: &mut Budget) -> Result<Self> {
        Self::new(
            self.lower.add(&other.lower, b)?,
            self.upper.add(&other.upper, b)?,
        )
    }
    pub fn sub(&self, other: &Self, b: &mut Budget) -> Result<Self> {
        Self::new(
            self.lower.sub(&other.upper, b)?,
            self.upper.sub(&other.lower, b)?,
        )
    }
    pub fn mul(&self, other: &Self, b: &mut Budget) -> Result<Self> {
        let products = [
            self.lower.mul(&other.lower, b)?,
            self.lower.mul(&other.upper, b)?,
            self.upper.mul(&other.lower, b)?,
            self.upper.mul(&other.upper, b)?,
        ];
        let [a, u, c, d] = products;
        let lo = (&a).min(&u).min(&c).min(&d).clone();
        Self::new(lo, a.max(u).max(c).max(d))
    }
    pub fn div(&self, other: &Self, b: &mut Budget) -> Result<Self> {
        b.check()?;
        if other.contains(&Q::zero()) {
            return Err(Error::DivisionByZero);
        }
        let inv = Self::new(
            Q::one().div(&other.upper, b)?,
            Q::one().div(&other.lower, b)?,
        )?;
        self.mul(&inv, b)
    }

    /// Integer powers on the full box. Even positive powers attain their
    /// minimum at zero if the input crosses zero.
    pub fn pow(&self, exponent: i64, b: &mut Budget) -> Result<Self> {
        b.check()?;
        let zero = self.contains(&Q::zero());
        if zero && exponent <= 0 {
            return Err(Error::DivisionByZero);
        }
        let left = self.lower.pow(exponent, b)?;
        let right = self.upper.pow(exponent, b)?;
        let lower = if zero && exponent % 2 == 0 {
            Q::zero()
        } else {
            (&left).min(&right).clone()
        };
        Self::new(lower, left.max(right))
    }

    /// Principal square root. Each nonexact endpoint is rounded outward
    /// by less than `2^(-bits)`. The input can itself have positive width.
    pub fn sqrt(&self, bits: u32, b: &mut Budget) -> Result<Self> {
        self.nth_root(2, bits, b)
    }

    /// Principal real `degree`-th root. Even degrees require a nonnegative
    /// interval; odd degrees accept arbitrary real boxes. Exact rational roots
    /// remain exact, and nonexact endpoints round outward by less than `2^(-bits)`.
    pub fn nth_root(&self, degree: u64, bits: u32, b: &mut Budget) -> Result<Self> {
        b.check()?;
        if degree == 0 {
            return Err(Error::Unsupported("root degree must be positive"));
        }
        if degree == 1 {
            return Ok(self.clone());
        }
        if degree.is_multiple_of(2) && self.lower.sign().is_lt() {
            return Err(Error::Unsupported(
                "even root requires a nonnegative interval",
            ));
        }
        let left = Self::root_point(&self.lower, degree, bits, b)?;
        if self.lower == self.upper {
            return Ok(left);
        }
        let right = Self::root_point(&self.upper, degree, bits, b)?;
        Self::new(left.lower, right.upper)
    }

    fn root_point(x: &Q, degree: u64, bits: u32, b: &mut Budget) -> Result<Self> {
        if let Some(q) = x.exact_root(degree, b)? {
            return Ok(Self::point(q));
        }
        if x.sign().is_lt() {
            return Ok(Self::root_point(&x.neg(), degree, bits, b)?.neg());
        }
        if bits == 0 {
            let index = x.floor_root(degree, b)?;
            let hi = index.add(&Q::one(), b)?;
            return Self::new(index, hi);
        }
        let scaled_bits = (bits as u128)
            .saturating_mul(u128::from(degree))
            .saturating_add(1);
        if scaled_bits > b.limits().integer_bits as u128 {
            return Err(Error::Resource(Resource::IntegerBits));
        }
        b.bits(scaled_bits as usize)?;
        let scale = Q::from(2).pow(i64::from(bits), b)?;
        let exp = i64::try_from(degree).map_err(|_| Error::Resource(Resource::IntegerBits))?;
        let scaled = x.mul(&scale.pow(exp, b)?, b)?;
        let index = if degree == 2 {
            scaled.floor_sqrt(b)?
        } else {
            scaled.floor_root(degree, b)?
        };
        let lo = index.div(&scale, b)?;
        let hi = index.add(&Q::one(), b)?.div(&scale, b)?;
        Self::new(lo, hi)
    }
}

impl Poly {
    /// Horner evaluation by inclusion. A box containing zero does not
    /// prove that the polynomial has a root in the argument interval.
    pub fn range(&self, domain: &Enclosure, b: &mut Budget) -> Result<Enclosure> {
        b.check()?;
        self.coefficients()
            .iter()
            .rev()
            .try_fold(Enclosure::point(Q::zero()), |acc, c| {
                let product = acc.mul(domain, b)?;
                Enclosure::new(product.lower.add(c, b)?, product.upper.add(c, b)?)
            })
    }

    /// Mean-value enclosure `P(m) + P'(X) * (X - m)` intersected with Horner
    /// evaluation. Overestimation shrinks quadratically with box width.
    pub fn range_centered(&self, domain: &Enclosure, b: &mut Budget) -> Result<Enclosure> {
        let horner = self.range(domain, b)?;
        let mid = domain.midpoint(b)?;
        let value = Enclosure::point(self.eval(&mid, b)?);
        let offset = domain.sub(&Enclosure::point(mid), b)?;
        let slope = self.derivative(b)?.range(domain, b)?;
        let mean_value = value.add(&slope.mul(&offset, b)?, b)?;
        horner
            .intersection(&mean_value)
            .ok_or(Error::Invariant("disjoint polynomial enclosures"))
    }

    /// One certified interval Newton step on `domain`. Requires `0 ∉ P'(domain)`.
    pub fn newton_step(&self, domain: &Enclosure, b: &mut Budget) -> Result<NewtonOutcome> {
        let deriv = self.derivative(b)?;
        self.newton_with_derivative(&deriv, domain, b)
    }

    /// Repeated certified interval Newton contraction until `width <= 2^(-target_bits)`
    /// or `max_steps` iterations complete. Outward rounding bounds denominator
    /// growth without ever dropping a root or violating inclusion.
    pub fn newton_refine(
        &self,
        domain: &Enclosure,
        target_bits: u32,
        max_steps: usize,
        b: &mut Budget,
    ) -> Result<NewtonOutcome> {
        b.check()?;
        if max_steps == 0 {
            return Ok(NewtonOutcome::Indeterminate);
        }
        b.bits((target_bits as usize).saturating_add(1))?;
        let target_width = Q::from(2).pow(-i64::from(target_bits), b)?;
        let round_bits = target_bits.saturating_add(16);
        let bit_cap = (round_bits as usize).saturating_add(32);
        let deriv = self.derivative(b)?;
        let mut current = domain.clone();
        let mut proved_unique = false;
        let mut contracted = false;
        for _ in 0..max_steps {
            b.check()?;
            let next = match self.newton_with_derivative(&deriv, &current, b)? {
                NewtonOutcome::NoRoot => {
                    if proved_unique {
                        return Err(Error::Invariant("proved root vanished during refinement"));
                    }
                    return Ok(NewtonOutcome::NoRoot);
                }
                NewtonOutcome::Indeterminate => break,
                NewtonOutcome::UniqueRoot(box_next) => {
                    proved_unique = true;
                    contracted = true;
                    box_next
                }
                NewtonOutcome::Contracted(box_next) => {
                    contracted = true;
                    box_next
                }
            };
            let bounded = clamp_precision(&next, &current, round_bits, bit_cap, b)?;
            let unchanged = bounded == current;
            current = bounded;
            if current.is_point() || current.width(b)? <= target_width || unchanged {
                break;
            }
        }
        if proved_unique {
            Ok(NewtonOutcome::UniqueRoot(current))
        } else if contracted {
            Ok(NewtonOutcome::Contracted(current))
        } else {
            Ok(NewtonOutcome::Indeterminate)
        }
    }

    fn newton_with_derivative(
        &self,
        deriv: &Poly,
        domain: &Enclosure,
        b: &mut Budget,
    ) -> Result<NewtonOutcome> {
        b.check()?;
        let slope = deriv.range(domain, b)?;
        if slope.contains(&Q::zero()) {
            return Ok(NewtonOutcome::Indeterminate);
        }
        let mid = domain.midpoint(b)?;
        let val = self.eval(&mid, b)?;
        if val.is_zero() {
            return Ok(NewtonOutcome::UniqueRoot(Enclosure::point(mid)));
        }
        let step = Enclosure::point(val).div(&slope, b)?;
        let image = Enclosure::point(mid).sub(&step, b)?;
        let Some(next) = domain.intersection(&image) else {
            return Ok(NewtonOutcome::NoRoot);
        };
        if image.subset_of(domain) {
            Ok(NewtonOutcome::UniqueRoot(next))
        } else {
            Ok(NewtonOutcome::Contracted(next))
        }
    }
}

fn clamp_precision(
    next: &Enclosure,
    parent: &Enclosure,
    round_bits: u32,
    bit_cap: usize,
    b: &mut Budget,
) -> Result<Enclosure> {
    if next.is_point() || next.lower().bits().max(next.upper().bits()) <= bit_cap {
        return Ok(next.clone());
    }
    let rounded = next.round_outward(round_bits, b)?;
    Ok(rounded.intersection(parent).unwrap_or_else(|| next.clone()))
}
