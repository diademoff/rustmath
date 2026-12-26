//! Canonical arbitrary-precision rational numbers for v1 proof certificates.

use core::str::FromStr;

use malachite::Integer;
use malachite::Natural;
use malachite::base::num::arithmetic::traits::{Gcd, Sign, UnsignedAbs};
use malachite::base::num::basic::traits::{One, Zero};
use malachite::base::num::logic::traits::SignificantBits;
use serde::{Deserialize, Serialize};

use crate::CertError;

/// Exact reduced rational wire form `num / den` (`den > 0`, `gcd(|num|, den) == 1`, zero = `0/1`).
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CertRat {
    /// Exact decimal integer numerator.
    pub num: i64,
    /// Exact positive decimal integer denominator.
    pub den: i64,
}

impl CertRat {
    /// Constructs a canonical rational from small integers (caller validates or uses `from_int`).
    #[must_use]
    pub const fn new(num: i64, den: i64) -> Self {
        Self { num, den }
    }

    /// Constructs a canonical integer rational `n / 1`.
    #[must_use]
    pub const fn from_int(num: i64) -> Self {
        Self { num, den: 1 }
    }

    /// Validates canonical representation and converts into a bounded exact `ExactRat`.
    ///
    /// # Errors
    ///
    /// Returns [`CertError::NonCanonicalRational`] if `den <= 0`, `num == 0 && den != 1`,
    /// or `gcd(|num|, den) != 1`, or [`CertError::BudgetExceeded`] if bit limits are exceeded.
    pub fn to_exact(&self, max_bits: u64) -> Result<ExactRat, CertError> {
        if self.den <= 0 {
            return Err(CertError::NonCanonicalRational);
        }
        if self.num == 0 {
            return if self.den == 1 {
                Ok(ExactRat::zero())
            } else {
                Err(CertError::NonCanonicalRational)
            };
        }
        let num = Integer::from(self.num);
        let den = Natural::from(self.den.unsigned_abs());
        let g = (&num).unsigned_abs().gcd(&den);
        if g != Natural::ONE {
            return Err(CertError::NonCanonicalRational);
        }
        let exact = ExactRat { num, den };
        exact.check_bits(max_bits)?;
        Ok(exact)
    }
}

/// Internal canonical exact rational over arbitrary-precision `malachite` integers.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExactRat {
    num: Integer,
    den: Natural,
}

impl PartialOrd for ExactRat {
    fn partial_cmp(&self, other: &Self) -> Option<core::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for ExactRat {
    fn cmp(&self, other: &Self) -> core::cmp::Ordering {
        self.cmp_exact(other)
    }
}

impl ExactRat {
    /// Returns `0 / 1`.
    #[must_use]
    pub fn zero() -> Self {
        Self {
            num: Integer::ZERO,
            den: Natural::ONE,
        }
    }

    /// Returns `1 / 1`.
    #[must_use]
    pub fn one() -> Self {
        Self {
            num: Integer::ONE,
            den: Natural::ONE,
        }
    }

    /// Returns true iff the rational equals zero.
    #[must_use]
    pub fn is_zero(&self) -> bool {
        self.num == Integer::ZERO
    }

    /// Returns `-1`, `0`, or `1` according to the sign of this rational.
    #[must_use]
    pub fn sign_i8(&self) -> i8 {
        match self.num.sign() {
            core::cmp::Ordering::Less => -1,
            core::cmp::Ordering::Equal => 0,
            core::cmp::Ordering::Greater => 1,
        }
    }

    /// Exact mathematical comparison `self <=> rhs` in `Q`.
    #[must_use]
    pub fn cmp_exact(&self, rhs: &Self) -> core::cmp::Ordering {
        let lhs_cross = &self.num * Integer::from(&rhs.den);
        let rhs_cross = &rhs.num * Integer::from(&self.den);
        lhs_cross.cmp(&rhs_cross)
    }

    /// Checks that numerator and denominator stay within the bit budget.
    pub fn check_bits(&self, max_bits: u64) -> Result<(), CertError> {
        if self.num.significant_bits() > max_bits || self.den.significant_bits() > max_bits {
            return Err(CertError::BudgetExceeded("rational_bits"));
        }
        Ok(())
    }

    /// Canonical reduction enforcing `den > 0`, `gcd(|num|, den) == 1`, zero = `0/1`.
    fn reduced(num: Integer, den: Natural, max_bits: u64) -> Result<Self, CertError> {
        if den == Natural::ZERO {
            return Err(CertError::NonCanonicalRational);
        }
        if num == Integer::ZERO {
            return Ok(Self::zero());
        }
        let g = (&num).unsigned_abs().gcd(&den);
        let g_int = Integer::from(&g);
        let r_num = num / g_int;
        let r_den = den / g;
        let out = Self {
            num: r_num,
            den: r_den,
        };
        out.check_bits(max_bits)?;
        Ok(out)
    }

    /// Exact addition `self + rhs` under `max_bits`.
    pub fn checked_add(&self, rhs: &Self, max_bits: u64) -> Result<Self, CertError> {
        let num = &self.num * Integer::from(&rhs.den) + &rhs.num * Integer::from(&self.den);
        let den = &self.den * &rhs.den;
        Self::reduced(num, den, max_bits)
    }

    /// Exact subtraction `self - rhs` under `max_bits`.
    pub fn checked_sub(&self, rhs: &Self, max_bits: u64) -> Result<Self, CertError> {
        let num = &self.num * Integer::from(&rhs.den) - &rhs.num * Integer::from(&self.den);
        let den = &self.den * &rhs.den;
        Self::reduced(num, den, max_bits)
    }

    /// Exact multiplication `self * rhs` under `max_bits`.
    pub fn checked_mul(&self, rhs: &Self, max_bits: u64) -> Result<Self, CertError> {
        let num = &self.num * &rhs.num;
        let den = &self.den * &rhs.den;
        Self::reduced(num, den, max_bits)
    }

    /// Exact division `self / rhs` (`rhs != 0`) under `max_bits`.
    pub fn checked_div(&self, rhs: &Self, max_bits: u64) -> Result<Self, CertError> {
        if rhs.num == Integer::ZERO {
            return Err(CertError::NonCanonicalRational);
        }
        let mut num = &self.num * Integer::from(&rhs.den);
        if rhs.num < Integer::ZERO {
            num = -num;
        }
        let den = &self.den * (&rhs.num).unsigned_abs();
        Self::reduced(num, den, max_bits)
    }

    /// Exact negation `-self`.
    #[must_use]
    pub fn neg(&self) -> Self {
        Self {
            num: -&self.num,
            den: self.den.clone(),
        }
    }

    /// Exact absolute value `|self|`.
    #[must_use]
    pub fn abs(&self) -> Self {
        if self.sign_i8() < 0 {
            self.neg()
        } else {
            self.clone()
        }
    }

    /// Exact nonnegative integer power `self^exp` via binary exponentiation under `max_bits`.
    pub fn checked_pow(&self, mut exp: u32, max_bits: u64) -> Result<Self, CertError> {
        let mut acc = Self::one();
        let mut factor = self.clone();
        while exp > 0 {
            if exp & 1 == 1 {
                acc = acc.checked_mul(&factor, max_bits)?;
            }
            exp >>= 1;
            if exp > 0 {
                factor = factor.checked_mul(&factor, max_bits)?;
            }
        }
        Ok(acc)
    }

    /// Formats this canonical rational for Lean 4 certificate export (`RatQ.ofInt` or `r n d`).
    #[must_use]
    pub fn to_lean_literal(&self) -> String {
        if self.den == Natural::ONE {
            format!("RatQ.ofInt ({})", self.num)
        } else {
            format!("r ({}) {}", self.num, self.den)
        }
    }

    /// Formats this canonical rational for Lean 4 certificate export.
    #[must_use]
    pub(crate) fn fmt_lean(&self) -> String {
        self.to_lean_literal()
    }

    /// Returns the sign (`-1`, `0`, or `+1`) for diagnostics.
    #[must_use]
    pub fn signum(&self) -> i8 {
        match self.num.sign() {
            core::cmp::Ordering::Less => -1,
            core::cmp::Ordering::Equal => 0,
            core::cmp::Ordering::Greater => 1,
        }
    }

    /// Parses a decimal string rational `"num/den"` if needed in diagnostics/tests.
    pub fn from_decimal_pair(
        num_str: &str,
        den_str: &str,
        max_bits: u64,
    ) -> Result<Self, CertError> {
        let num = Integer::from_str(num_str).map_err(|_| CertError::NonCanonicalRational)?;
        let den_int = Integer::from_str(den_str).map_err(|_| CertError::NonCanonicalRational)?;
        if den_int <= Integer::ZERO {
            return Err(CertError::NonCanonicalRational);
        }
        let den = den_int.unsigned_abs();
        if num == Integer::ZERO {
            return if den == Natural::ONE {
                Ok(Self::zero())
            } else {
                Err(CertError::NonCanonicalRational)
            };
        }
        if (&num).unsigned_abs().gcd(&den) != Natural::ONE {
            return Err(CertError::NonCanonicalRational);
        }
        let out = Self { num, den };
        out.check_bits(max_bits)?;
        Ok(out)
    }
}
