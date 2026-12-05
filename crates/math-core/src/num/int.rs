//! Exact arbitrary-precision signed integers.

use core::cmp::Ordering;
use core::fmt;
use core::hash::{Hash, Hasher};

use malachite::Integer;
use malachite::base::num::arithmetic::traits::{
    CheckedSqrt, DivEuclidean, DivExact, Gcd, Pow, Sign,
};
use malachite::base::num::logic::traits::SignificantBits;

use super::{MAX_INT_BITS, NumError};

/// Highest prime tried when decomposing the square-free part.
const TRIAL_LIMIT: u64 = 4_096;

/// An exact arbitrary-precision integer.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Default)]
pub struct Int(pub(super) Integer);

impl Int {
    /// Returns zero.
    #[must_use]
    pub fn zero() -> Self {
        Self(Integer::from(0u32))
    }

    /// Returns one.
    #[must_use]
    pub fn one() -> Self {
        Self(Integer::from(1u32))
    }

    /// Converts a signed 64-bit value.
    #[must_use]
    pub fn from_i64(value: i64) -> Self {
        Self(Integer::from(value))
    }

    /// Converts an unsigned 64-bit value.
    #[must_use]
    pub fn from_u64(value: u64) -> Self {
        Self(Integer::from(value))
    }

    /// Parses an optional `-` followed by ASCII digits, enforcing the bit budget.
    pub fn parse_decimal(text: &str) -> Result<Self, NumError> {
        let invalid = || NumError::InvalidLiteral(text.to_owned());
        let digits = text.strip_prefix('-').unwrap_or(text);
        if digits.is_empty() || !digits.bytes().all(|b| b.is_ascii_digit()) {
            return Err(invalid());
        }
        let value = text.parse::<Integer>().map_err(|()| invalid())?;
        Self::bounded(Self(value))
    }

    /// Returns true if the value is zero.
    #[must_use]
    pub fn is_zero(&self) -> bool {
        self.bit_len() == 0
    }

    /// Returns true if the value is one.
    #[must_use]
    pub fn is_one(&self) -> bool {
        self.0 == 1u32
    }

    /// Returns true if the value is negative.
    #[must_use]
    pub fn is_negative(&self) -> bool {
        self.signum() < 0
    }

    /// Returns true if the value is positive.
    #[must_use]
    pub fn is_positive(&self) -> bool {
        self.signum() > 0
    }

    /// Returns `-1`, `0`, or `1` according to the sign.
    #[must_use]
    pub fn signum(&self) -> i8 {
        match self.0.sign() {
            Ordering::Less => -1,
            Ordering::Equal => 0,
            Ordering::Greater => 1,
        }
    }

    /// Returns the number of significant bits of the absolute value.
    #[must_use]
    pub fn bit_len(&self) -> u64 {
        (&self.0).significant_bits()
    }

    /// Returns the absolute value.
    #[must_use]
    pub fn abs(&self) -> Self {
        Self(Integer::from(self.0.unsigned_abs_ref()))
    }

    /// Converts to `i64` when the value fits.
    #[must_use]
    pub fn to_i64(&self) -> Option<i64> {
        i64::try_from(&self.0).ok()
    }

    /// Adds two values, enforcing the bit budget.
    pub fn checked_add(&self, other: &Self) -> Result<Self, NumError> {
        Self::bounded(Self(&self.0 + &other.0))
    }

    /// Subtracts two values, enforcing the bit budget.
    pub fn checked_sub(&self, other: &Self) -> Result<Self, NumError> {
        Self::bounded(Self(&self.0 - &other.0))
    }

    /// Multiplies two values, pre-checking the bit budget.
    pub fn checked_mul(&self, other: &Self) -> Result<Self, NumError> {
        let bits = self.bit_len().saturating_add(other.bit_len());
        if bits > MAX_INT_BITS {
            return Err(NumError::BitBudgetExceeded {
                bits,
                max: MAX_INT_BITS,
            });
        }
        Ok(Self(&self.0 * &other.0))
    }

    /// Euclidean division: the remainder is always non-negative.
    pub fn checked_div_euclid(&self, other: &Self) -> Result<Self, NumError> {
        if other.is_zero() {
            return Err(NumError::DivisionByZero);
        }
        let (quotient, _) = (&self.0).div_euclidean(&other.0);
        Ok(Self(quotient))
    }

    /// Euclidean remainder, always non-negative.
    pub fn checked_rem_euclid(&self, other: &Self) -> Result<Self, NumError> {
        if other.is_zero() {
            return Err(NumError::DivisionByZero);
        }
        let (_, remainder) = (&self.0).div_euclidean(&other.0);
        Ok(Self(Integer::from(remainder)))
    }

    /// Exact division: `Ok(None)` when `other` does not divide `self`.
    pub fn checked_div_exact(&self, other: &Self) -> Result<Option<Self>, NumError> {
        if other.is_zero() {
            return Err(NumError::DivisionByZero);
        }
        if (&self.0 % &other.0) != 0 {
            return Ok(None);
        }
        Ok(Some(Self((&self.0).div_exact(&other.0))))
    }

    /// Raises to a non-negative power, rejecting oversized results before computing.
    pub fn checked_pow(&self, exp: u32) -> Result<Self, NumError> {
        if exp == 0 {
            return Ok(Self::one());
        }
        if self.is_zero() {
            return Ok(Self::zero());
        }
        let bit_len = self.bit_len();
        if bit_len <= 1 {
            let odd = exp % 2 == 1;
            return Ok(if self.is_one() || !odd {
                Self::one()
            } else {
                Self::from_i64(-1)
            });
        }
        let lower_bound = (bit_len - 1)
            .saturating_mul(u64::from(exp))
            .saturating_add(1);
        if lower_bound > MAX_INT_BITS {
            return Err(NumError::BitBudgetExceeded {
                bits: lower_bound,
                max: MAX_INT_BITS,
            });
        }
        Self::bounded(Self(self.0.clone().pow(u64::from(exp))))
    }

    /// Returns the additive inverse.
    #[must_use]
    pub fn neg_val(&self) -> Self {
        Self(-&self.0)
    }

    /// Returns the non-negative greatest common divisor.
    #[must_use]
    pub fn gcd(&self, other: &Self) -> Self {
        let gcd = self.0.unsigned_abs_ref().gcd(other.0.unsigned_abs_ref());
        Self(Integer::from(gcd))
    }

    /// Exact square root: `Err` for negatives, `Ok(None)` when not a perfect square.
    pub fn checked_exact_sqrt(&self) -> Result<Option<Self>, NumError> {
        if self.is_negative() {
            return Err(NumError::NegativeRadicand);
        }
        Ok(self.0.clone().checked_sqrt().map(Self))
    }

    /// Splits `n > 0` into `(k, d)` with `n == k^2 * d` and `d` square-free for small inputs.
    ///
    /// shortcut: trial division stops at [`TRIAL_LIMIT`]; a large squared prime factor in the
    /// leftover cofactor is missed. Upgrade to a real factorization when huge inputs matter.
    pub fn square_free_part(&self) -> Result<(Self, Self), NumError> {
        if self.is_negative() {
            return Err(NumError::NegativeRadicand);
        }
        if self.is_zero() {
            return Ok((Self::zero(), Self::one()));
        }
        let mut core = self.abs();
        let mut factor = Self::one();
        let mut square_free = Self::one();
        let mut prime = 2u64;
        while prime <= TRIAL_LIMIT && !core.is_one() {
            if let Some(rest) = core.to_i64()
                && u128::from(prime) * u128::from(prime) > u128::from(rest.unsigned_abs())
            {
                break;
            }
            let divisor = Self::from_u64(prime);
            let mut exponent = 0u32;
            while let Some(quotient) = core.checked_div_exact(&divisor)? {
                core = quotient;
                exponent += 1;
            }
            if exponent >= 2 {
                factor = factor.checked_mul(&divisor.checked_pow(exponent / 2)?)?;
            }
            if exponent % 2 == 1 {
                square_free = square_free.checked_mul(&divisor)?;
            }
            prime = if prime == 2 { 3 } else { prime + 2 };
        }
        if !core.is_one() {
            match core.checked_exact_sqrt()? {
                Some(root) => factor = factor.checked_mul(&root)?,
                None => square_free = square_free.checked_mul(&core)?,
            }
        }
        Ok((factor, square_free))
    }

    /// Wraps a backend value, enforcing the bit budget.
    fn bounded(value: Self) -> Result<Self, NumError> {
        let bits = value.bit_len();
        if bits > MAX_INT_BITS {
            Err(NumError::BitBudgetExceeded {
                bits,
                max: MAX_INT_BITS,
            })
        } else {
            Ok(value)
        }
    }
}

impl fmt::Display for Int {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.0)
    }
}

impl Hash for Int {
    fn hash<H: Hasher>(&self, state: &mut H) {
        // shortcut: hashing the decimal form is O(n); switch to limbs if Int becomes a hot key.
        self.0.to_string().hash(state);
    }
}

#[cfg(test)]
#[allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]
mod tests {
    use super::*;

    #[test]
    fn parse_rejects_junk() {
        assert!(Int::parse_decimal("+1").is_err());
        assert!(Int::parse_decimal("1 ").is_err());
        assert!(Int::parse_decimal("").is_err());
        assert!(Int::parse_decimal("--1").is_err());
        assert!(Int::parse_decimal("1_0").is_err());
    }

    #[test]
    fn pow_budget_is_prechecked() {
        let big = Int::from_u64(2).checked_pow(9_999).unwrap();
        let err = big.checked_pow(9_999).unwrap_err();
        assert!(matches!(err, NumError::BitBudgetExceeded { .. }));
    }

    #[test]
    fn square_free_part_small() {
        assert_eq!(
            Int::from_u64(360).square_free_part().unwrap(),
            (Int::from_u64(6), Int::from_u64(10))
        );
        assert_eq!(
            Int::from_u64(72).square_free_part().unwrap(),
            (Int::from_u64(6), Int::from_u64(2))
        );
        assert_eq!(
            Int::from_u64(1).square_free_part().unwrap(),
            (Int::one(), Int::one())
        );
    }

    #[test]
    fn factorial_basics() {
        assert_eq!(Int::factorial(0).unwrap(), Int::one());
        assert_eq!(Int::factorial(5).unwrap(), Int::from_u64(120));
        assert_eq!(Int::factorial(500).unwrap().bit_len(), 3768);
    }

    #[test]
    fn choose_basics() {
        assert_eq!(Int::choose(5, 2).unwrap(), Int::from_u64(10));
        assert_eq!(Int::choose(10, 0).unwrap(), Int::one());
        assert_eq!(Int::choose(10, 10).unwrap(), Int::one());
        assert_eq!(Int::choose(5, 9).unwrap(), Int::zero());
    }

    #[test]
    fn perm_basics() {
        assert_eq!(Int::perm(5, 2).unwrap(), Int::from_u64(20));
        assert_eq!(Int::perm(5, 0).unwrap(), Int::one());
        assert_eq!(Int::perm(5, 5).unwrap(), Int::from_u64(120));
        assert_eq!(Int::perm(5, 9).unwrap(), Int::zero());
    }
}
