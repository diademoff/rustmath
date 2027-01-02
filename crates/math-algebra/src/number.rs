//! The dependency's representation stays private. Decimal conversion is exact.

use crate::{Error, Result};
use malachite::base::num::{
    arithmetic::traits::{Abs, Ceiling, CheckedRoot, Floor, FloorRoot, FloorSqrt, Lcm, Pow, Sign},
    logic::traits::SignificantBits,
};
use malachite::rational::arithmetic::traits::SimplestRationalInInterval;
use malachite::{Integer, Natural, Rational};
use math_kernel::Budget;
use std::{cmp::Ordering, fmt, str::FromStr};

#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub struct Q(Rational);

impl fmt::Display for Q {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.0.fmt(f)
    }
}
impl From<i64> for Q {
    fn from(v: i64) -> Self {
        Self(Rational::from(v))
    }
}

impl Q {
    pub fn zero() -> Self {
        Self::from(0)
    }
    pub fn one() -> Self {
        Self::from(1)
    }
    pub fn ratio(n: i64, d: i64) -> Result<Self> {
        if d == 0 {
            return Err(Error::DivisionByZero);
        }
        Ok(Self(Rational::from_integers(
            Integer::from(n),
            Integer::from(d),
        )))
    }

    pub fn decimal(text: &str, b: &mut Budget) -> Result<Self> {
        b.work(text.len() as u64)?;
        let (negative, magnitude) = text.strip_prefix('-').map_or((false, text), |n| (true, n));
        let (whole, frac) = magnitude.split_once('.').unwrap_or((magnitude, ""));
        if whole.is_empty()
            || magnitude.ends_with('.')
            || !whole
                .bytes()
                .chain(frac.bytes())
                .all(|c| c.is_ascii_digit())
        {
            return Err(Error::InvalidNumber);
        }
        let whole = whole.trim_start_matches('0');
        let frac = frac.trim_end_matches('0');
        let significant = whole.len() + frac.len();
        // 10^n >= 2^(3n). Reject huge decimal exponents before allocation.
        b.bits(significant.saturating_sub(1).saturating_mul(3))?;
        b.reserve(significant.saturating_mul(8).saturating_add(32))?;
        let digits = format!("{whole}{frac}");
        let digits = digits.trim_start_matches('0');
        if digits.is_empty() {
            return Ok(Self::zero());
        }
        let mut num = Integer::from_str(digits).map_err(|_| Error::InvalidNumber)?;
        if negative {
            num = -num;
        }
        let den = Integer::from(10).pow(frac.len() as u64);
        Self::checked(Rational::from_integers(num, den), b)
    }

    pub fn numerator(&self) -> String {
        let n = self.0.numerator_ref();
        if self.sign() == Ordering::Less {
            format!("-{n}")
        } else {
            n.to_string()
        }
    }
    pub fn denominator(&self) -> String {
        self.0.denominator_ref().to_string()
    }
    pub fn is_zero(&self) -> bool {
        self.0 == 0
    }
    pub fn is_one(&self) -> bool {
        self.0 == 1
    }
    pub fn is_integer(&self) -> bool {
        self.0.denominator_ref() == &1u32
    }
    /// Approximate for display only. Round ties to even and reject values
    /// outside the target range before conversion.
    pub fn nearest_i64(&self, b: &mut Budget) -> Result<Option<i64>> {
        use malachite::base::{
            num::conversion::traits::RoundingFrom, rounding_modes::RoundingMode::Nearest,
        };
        self.charge(&Self::one(), b)?;
        if self.0 < i64::MIN || self.0 > i64::MAX {
            return Ok(None);
        }
        Ok(Some(i64::rounding_from(&self.0, Nearest).0))
    }
    pub(super) fn exponent(&self) -> Option<(i64, u32)> {
        let p = i64::from(u32::try_from(self.0.numerator_ref()).ok()?);
        let q = u32::try_from(self.0.denominator_ref()).ok()?;
        Some((if self.sign().is_lt() { -p } else { p }, q))
    }
    pub fn integer(&self) -> Option<i64> {
        i64::try_from(&self.0).ok()
    }
    pub fn sign(&self) -> Ordering {
        self.0.sign()
    }
    pub fn bits(&self) -> usize {
        self.0
            .numerator_ref()
            .significant_bits()
            .max(self.0.denominator_ref().significant_bits()) as usize
    }
    /// For nonzero q, |q| < 2^e. Use a signed difference so that tiny
    /// rationals retain a negative exponent even on narrow platforms.
    pub(crate) fn upper_exponent(&self) -> i128 {
        i128::from(self.0.numerator_ref().significant_bits())
            - i128::from(self.0.denominator_ref().significant_bits())
            + 1
    }
    pub fn neg(&self) -> Self {
        Self(-&self.0)
    }
    pub fn abs(&self) -> Self {
        Self((&self.0).abs())
    }

    fn checked(value: Rational, b: &mut Budget) -> Result<Self> {
        let q = Self(value);
        b.bits(q.bits())?;
        Ok(q)
    }
    fn charge(&self, rhs: &Self, b: &mut Budget) -> Result<()> {
        let bits = self.bits().saturating_add(rhs.bits());
        b.bits(self.bits().max(rhs.bits()))?;
        b.work(1 + bits as u64 / 64)?;
        b.reserve(bits.div_ceil(8).saturating_mul(4))?;
        Ok(())
    }
    pub fn add(&self, rhs: &Self, b: &mut Budget) -> Result<Self> {
        self.charge(rhs, b)?;
        Self::checked(&self.0 + &rhs.0, b)
    }
    pub fn sub(&self, rhs: &Self, b: &mut Budget) -> Result<Self> {
        self.charge(rhs, b)?;
        Self::checked(&self.0 - &rhs.0, b)
    }
    pub fn mul(&self, rhs: &Self, b: &mut Budget) -> Result<Self> {
        self.charge(rhs, b)?;
        Self::checked(&self.0 * &rhs.0, b)
    }
    pub fn div(&self, rhs: &Self, b: &mut Budget) -> Result<Self> {
        self.charge(rhs, b)?;
        if rhs.is_zero() {
            return Err(Error::DivisionByZero);
        }
        Self::checked(&self.0 / &rhs.0, b)
    }
    pub fn pow(&self, exponent: i64, b: &mut Budget) -> Result<Self> {
        if self.is_zero() && exponent <= 0 {
            return Err(Error::DivisionByZero);
        }
        let mut power = self.clone();
        let mut n = exponent.unsigned_abs();
        let mut result = Self::one();
        while n != 0 {
            if n & 1 == 1 {
                result = result.mul(&power, b)?;
            }
            n >>= 1;
            if n != 0 {
                power = power.mul(&power, b)?;
            }
        }
        if exponent < 0 {
            Self::one().div(&result, b)
        } else {
            Ok(result)
        }
    }
    pub fn exact_sqrt(&self, b: &mut Budget) -> Result<Option<Self>> {
        self.exact_root(2, b)
    }

    /// The unique rational real root, taking the principal value for
    /// even degrees. Non-perfect powers have no rational result.
    pub fn exact_root(&self, degree: u64, b: &mut Budget) -> Result<Option<Self>> {
        self.charge(self, b)?;
        if degree == 0 || (degree.is_multiple_of(2) && self.sign().is_lt()) {
            return Ok(None);
        }
        let bits = self.bits();
        if degree == 1 || bits <= 1 {
            return Ok(Some(self.clone()));
        }
        if degree >= bits as u64 {
            return Ok(None);
        }
        Ok((&self.0).checked_root(degree).map(Self))
    }
    pub(crate) fn floor_sqrt(&self, b: &mut Budget) -> Result<Self> {
        if self.sign().is_lt() {
            return Err(Error::InvalidNumber);
        }
        self.charge(self, b)?;
        Self::checked(Rational::from((&self.0).floor().floor_sqrt()), b)
    }
    pub(crate) fn floor_root(&self, degree: u64, b: &mut Budget) -> Result<Self> {
        if degree == 0 || self.sign().is_lt() {
            return Err(Error::InvalidNumber);
        }
        self.charge(self, b)?;
        Self::checked(Rational::from((&self.0).floor().floor_root(degree)), b)
    }
    pub(crate) fn common_denominator(values: &[Self], b: &mut Budget) -> Result<Self> {
        let mut d = Natural::from(1u8);
        for q in values {
            let bits = d
                .significant_bits()
                .saturating_add(q.0.denominator_ref().significant_bits());
            b.work(1 + bits / 64)?;
            b.reserve((bits as usize).div_ceil(8).saturating_mul(4))?;
            d = d.lcm(q.0.denominator_ref());
            b.bits(d.significant_bits() as usize)?;
        }
        Ok(Self(Rational::from(d)))
    }
    pub(crate) fn floor(&self, b: &mut Budget) -> Result<Self> {
        self.charge(&Self::one(), b)?;
        Self::checked(Rational::from((&self.0).floor()), b)
    }
    pub(crate) fn ceil(&self, b: &mut Budget) -> Result<Self> {
        self.charge(&Self::one(), b)?;
        Self::checked(Rational::from((&self.0).ceiling()), b)
    }
    /// The continued-fraction shortcut is optional. Skip it on large
    /// inputs when its quadratic cost would dominate the remaining work.
    pub(crate) fn simplest_inside(&self, hi: &Self, b: &mut Budget) -> Result<Option<Self>> {
        if self >= hi {
            return Err(Error::Invariant("empty rational interval"));
        }
        let bits = self.bits().max(hi.bits()) as u64;
        let work = 1 + bits.saturating_mul(bits) / 64;
        if work > (b.limits().operations - b.usage().operations) / 8 {
            return Ok(None);
        }
        b.work(work)?;
        self.charge(hi, b)?;
        let q = Rational::simplest_rational_in_open_interval(&self.0, &hi.0);
        Self::checked(q, b).map(Some)
    }
    pub fn midpoint(&self, other: &Self, b: &mut Budget) -> Result<Self> {
        self.add(other, b)?.div(&Self::from(2), b)
    }
}
