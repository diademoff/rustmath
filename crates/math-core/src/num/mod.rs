//! Exact numeric layer: arbitrary-precision integers and rationals.
//!
//! The backend (Malachite) is fully encapsulated; only [`Int`] and [`Rat`] leave this module.

mod combinatorics;
mod int;
mod rat;

pub mod fixed_eval;

pub use int::Int;
pub use rat::Rat;

use core::fmt;

/// Maximum bit width allowed for any exact number produced by this crate.
pub const MAX_INT_BITS: u64 = 65_536;

/// Errors returned by checked exact arithmetic.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum NumError {
    /// A divisor was zero.
    DivisionByZero,
    /// The operation would exceed [`MAX_INT_BITS`].
    BitBudgetExceeded { bits: u64, max: u64 },
    /// A negative exponent was applied to zero.
    NegativeExponent,
    /// A square root was requested for a negative value.
    NegativeRadicand,
    /// A string could not be parsed as an exact number.
    InvalidLiteral(String),
}

impl fmt::Display for NumError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::DivisionByZero => write!(f, "division by zero"),
            Self::BitBudgetExceeded { bits, max } => {
                write!(f, "bit budget exceeded: {bits} > {max}")
            }
            Self::NegativeExponent => write!(f, "negative exponent applied to zero"),
            Self::NegativeRadicand => write!(f, "square root of a negative number"),
            Self::InvalidLiteral(text) => write!(f, "invalid exact number literal: {text}"),
        }
    }
}

impl std::error::Error for NumError {}
