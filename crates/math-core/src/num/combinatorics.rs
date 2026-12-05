//! Exact combinatorics helpers on [`Int`].

use super::{Int, NumError};

impl Int {
    /// Returns `n!` as an exact integer, enforcing the bit budget.
    pub fn factorial(n: u32) -> Result<Self, NumError> {
        let mut result = Self::one();
        for value in 2..=n {
            let factor = Self::from_u64(u64::from(value));
            result = result.checked_mul(&factor)?;
        }
        Ok(result)
    }

    /// Returns the binomial coefficient `C(n, k)`, or zero when `k > n`.
    pub fn choose(n: u32, k: u32) -> Result<Self, NumError> {
        if k > n {
            return Ok(Self::zero());
        }
        let k = k.min(n - k);
        let mut result = Self::one();
        for step in 1..=k {
            let numerator = Self::from_u64(u64::from(n - k + step));
            result = result.checked_mul(&numerator)?;
            let divisor = Self::from_u64(u64::from(step));
            let Some(quotient) = result.checked_div_exact(&divisor)? else {
                return Err(NumError::InvalidLiteral(
                    "binomial intermediate not divisible".to_owned(),
                ));
            };
            result = quotient;
        }
        Ok(result)
    }

    /// Returns the partial permutation `P(n, k)`, or zero when `k > n`.
    pub fn perm(n: u32, k: u32) -> Result<Self, NumError> {
        if k > n {
            return Ok(Self::zero());
        }
        let mut result = Self::one();
        for offset in 0..k {
            let factor = Self::from_u64(u64::from(n - offset));
            result = result.checked_mul(&factor)?;
        }
        Ok(result)
    }
}
