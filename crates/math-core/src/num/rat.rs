//! Exact arbitrary-precision rationals.

use core::cmp::Ordering;
use core::fmt;
use core::hash::{Hash, Hasher};

use malachite::Rational;
use malachite::base::num::arithmetic::traits::{Abs, CheckedSqrt, Pow, Reciprocal, Sign};
use malachite::base::num::logic::traits::SignificantBits;

use super::{Int, MAX_INT_BITS, NumError};

/// An exact rational number, always normalized with a positive denominator.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Default)]
pub struct Rat(pub(super) Rational);

impl Rat {
    /// Returns zero.
    #[must_use]
    pub fn zero() -> Self {
        Self(Rational::from(0u32))
    }

    /// Returns one.
    #[must_use]
    pub fn one() -> Self {
        Self(Rational::from(1u32))
    }

    /// Converts an integer.
    #[must_use]
    pub fn from_int(value: Int) -> Self {
        Self(Rational::from(value.0))
    }

    /// Converts a signed 64-bit value.
    #[must_use]
    pub fn from_i64(value: i64) -> Self {
        Self(Rational::from(value))
    }

    /// Builds `num / denom`, normalizing and enforcing the bit budget.
    pub fn new(num: Int, denom: Int) -> Result<Self, NumError> {
        if denom.is_zero() {
            return Err(NumError::DivisionByZero);
        }
        Self::bounded(Rational::from_integers(num.0, denom.0))
    }

    /// Parses an exact decimal such as `"1.5"` or `"-0.25"` without floats.
    pub fn parse_decimal(text: &str) -> Result<Self, NumError> {
        let invalid = || NumError::InvalidLiteral(text.to_owned());
        let (negative, body) = match text.strip_prefix('-') {
            Some(rest) => (true, rest),
            None => (false, text),
        };
        if body.is_empty() {
            return Err(invalid());
        }
        let mut parts = body.split('.');
        let int_part = parts.next().unwrap_or_default();
        let frac_part = parts.next().unwrap_or_default();
        if parts.next().is_some() {
            return Err(invalid());
        }
        if int_part.is_empty() && frac_part.is_empty() {
            return Err(invalid());
        }
        let valid_digits = |part: &str| part.bytes().all(|b| b.is_ascii_digit());
        if !valid_digits(int_part) || !valid_digits(frac_part) {
            return Err(invalid());
        }
        let digits = format!("{int_part}{frac_part}");
        let denominator = Int::from_u64(10).checked_pow(frac_exponent(frac_part, invalid)?)?;
        let magnitude = Int::parse_decimal(&digits)?;
        let numerator = if negative {
            magnitude.neg_val()
        } else {
            magnitude
        };
        Self::new(numerator, denominator)
    }

    /// Builds a rational from `int_part.non_rep(rep...)`.
    ///
    /// For example `("0", "", "3", false)` is `1/3` and `("0", "1", "6", false)` is `1/6`.
    pub fn from_repeating_decimal(
        int_part: &str,
        non_rep: &str,
        rep: &str,
        negative: bool,
    ) -> Result<Self, NumError> {
        let invalid = || NumError::InvalidLiteral(format!("{int_part}.{non_rep}({rep})"));
        let digits = |part: &str| part.bytes().all(|b| b.is_ascii_digit());
        if rep.is_empty() || !digits(rep) || !digits(non_rep) || !digits(int_part) {
            return Err(invalid());
        }
        let head = format!("{int_part}{non_rep}");
        let tail = format!("{head}{rep}");
        let first = if head.is_empty() {
            Int::zero()
        } else {
            Int::parse_decimal(&head)?
        };
        let second = Int::parse_decimal(&tail)?;
        let tens = Int::from_u64(10);
        let scale = tens.checked_pow(frac_exponent(rep, invalid)?)?;
        let offset = tens.checked_pow(frac_exponent(non_rep, invalid)?)?;
        let denominator = scale.checked_sub(&Int::one())?.checked_mul(&offset)?;
        let numerator = second.checked_sub(&first)?;
        let signed = if negative {
            numerator.neg_val()
        } else {
            numerator
        };
        Self::new(signed, denominator)
    }

    /// Returns the signed numerator.
    #[must_use]
    pub fn numer(&self) -> Int {
        let magnitude = malachite::Integer::from(self.0.numerator_ref());
        if self.is_negative() {
            Int(-magnitude)
        } else {
            Int(magnitude)
        }
    }

    /// Returns the positive denominator.
    #[must_use]
    pub fn denom(&self) -> Int {
        Int(malachite::Integer::from(self.0.denominator_ref()))
    }

    /// Returns true if the value is zero.
    #[must_use]
    pub fn is_zero(&self) -> bool {
        self.0.sign() == Ordering::Equal
    }

    /// Returns true if the value is one.
    #[must_use]
    pub fn is_one(&self) -> bool {
        self.0.sign() == Ordering::Greater && self.numer().is_one() && self.denom().is_one()
    }

    /// Returns true if the denominator is one.
    #[must_use]
    pub fn is_integer(&self) -> bool {
        self.0.denominator_ref() == &1u32
    }

    /// Returns true if the value is negative.
    #[must_use]
    pub fn is_negative(&self) -> bool {
        self.0.sign() == Ordering::Less
    }

    /// Returns true if the value is positive.
    #[must_use]
    pub fn is_positive(&self) -> bool {
        self.0.sign() == Ordering::Greater
    }

    /// Returns the absolute value.
    #[must_use]
    pub fn abs(&self) -> Self {
        Self(self.0.clone().abs())
    }

    /// Returns the additive inverse.
    #[must_use]
    pub fn neg_val(&self) -> Self {
        Self(-&self.0)
    }

    /// Returns the larger of the numerator and denominator bit lengths.
    #[must_use]
    pub fn bit_len(&self) -> u64 {
        let numer = self.0.numerator_ref().significant_bits();
        let denom = self.0.denominator_ref().significant_bits();
        numer.max(denom)
    }

    /// Adds two rationals, enforcing the bit budget.
    pub fn checked_add(&self, other: &Self) -> Result<Self, NumError> {
        Self::bounded(&self.0 + &other.0)
    }

    /// Subtracts two rationals, enforcing the bit budget.
    pub fn checked_sub(&self, other: &Self) -> Result<Self, NumError> {
        Self::bounded(&self.0 - &other.0)
    }

    /// Multiplies two rationals, enforcing the bit budget.
    pub fn checked_mul(&self, other: &Self) -> Result<Self, NumError> {
        Self::bounded(&self.0 * &other.0)
    }

    /// Divides two rationals, rejecting a zero divisor.
    pub fn checked_div(&self, other: &Self) -> Result<Self, NumError> {
        if other.is_zero() {
            return Err(NumError::DivisionByZero);
        }
        Self::bounded(&self.0 / &other.0)
    }

    /// Returns the reciprocal, rejecting zero.
    pub fn checked_recip(&self) -> Result<Self, NumError> {
        if self.is_zero() {
            return Err(NumError::DivisionByZero);
        }
        Self::bounded((&self.0).reciprocal())
    }

    /// Raises to a signed power, rejecting oversized results before computing.
    pub fn checked_pow(&self, exp: i32) -> Result<Self, NumError> {
        if self.is_zero() {
            return match exp.cmp(&0) {
                Ordering::Less => Err(NumError::NegativeExponent),
                Ordering::Equal => Ok(Self::one()),
                Ordering::Greater => Ok(Self::zero()),
            };
        }
        let magnitude = u64::from(exp.unsigned_abs());
        let bits = self.bit_len();
        if magnitude > 0 && bits > 1 {
            let lower_bound = (bits - 1).saturating_mul(magnitude).saturating_add(1);
            if lower_bound > MAX_INT_BITS {
                return Err(NumError::BitBudgetExceeded {
                    bits: lower_bound,
                    max: MAX_INT_BITS,
                });
            }
        }
        Self::bounded((&self.0).pow(i64::from(exp)))
    }

    /// Exact square root: `Err` for negatives, `Ok(None)` when not a perfect square.
    pub fn checked_exact_sqrt(&self) -> Result<Option<Self>, NumError> {
        if self.is_negative() {
            return Err(NumError::NegativeRadicand);
        }
        Ok(self.0.clone().checked_sqrt().map(Self))
    }

    /// Wraps a backend value, enforcing the bit budget.
    fn bounded(value: Rational) -> Result<Self, NumError> {
        let candidate = Self(value);
        let bits = candidate.bit_len();
        if bits > MAX_INT_BITS {
            Err(NumError::BitBudgetExceeded {
                bits,
                max: MAX_INT_BITS,
            })
        } else {
            Ok(candidate)
        }
    }
}

/// Converts a fractional digit count into an exponent, rejecting absurd lengths.
fn frac_exponent(part: &str, invalid: impl Fn() -> NumError) -> Result<u32, NumError> {
    u32::try_from(part.len()).map_err(|_| invalid())
}

impl fmt::Display for Rat {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.0)
    }
}

impl Hash for Rat {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.numer().hash(state);
        self.denom().hash(state);
    }
}

#[cfg(test)]
#[allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]
mod tests {
    use super::*;

    #[test]
    fn decimal_parsing_is_exact() {
        assert_eq!(
            Rat::parse_decimal("1.5").unwrap(),
            Rat::new(Int::from_i64(3), Int::from_i64(2)).unwrap()
        );
        assert_eq!(
            Rat::parse_decimal("-0.25").unwrap(),
            Rat::new(Int::from_i64(-1), Int::from_i64(4)).unwrap()
        );
        assert!(Rat::parse_decimal("1.2.3").is_err());
    }

    #[test]
    fn repeating_decimal_parsing() {
        assert_eq!(
            Rat::from_repeating_decimal("0", "", "3", false).unwrap(),
            Rat::new(Int::one(), Int::from_i64(3)).unwrap()
        );
        assert_eq!(
            Rat::from_repeating_decimal("0", "1", "6", false).unwrap(),
            Rat::new(Int::one(), Int::from_i64(6)).unwrap()
        );
        assert_eq!(
            Rat::from_repeating_decimal("0", "", "3", true).unwrap(),
            Rat::new(Int::from_i64(-1), Int::from_i64(3)).unwrap()
        );
    }

    #[test]
    fn zero_reciprocal_is_rejected() {
        assert_eq!(Rat::zero().checked_recip(), Err(NumError::DivisionByZero));
    }
}
