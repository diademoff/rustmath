//! Trusted exact polynomial primitives shared by solvers and verifiers.
//!
//! [`unipoly`] holds dense univariate polynomials over `Rat`; [`multivar`]
//! holds sparse multivariate polynomials keyed by [`Monomial`]. Both enforce
//! small structural budgets so untrusted input cannot exhaust memory.

pub mod factor;
mod factor_split;
pub mod mfactor;
pub mod mgcd;
pub mod multivar;
pub(crate) mod parameter;
pub mod rational;
pub mod sym_exp;
mod sym_exp_parse;
pub mod unipoly;

pub use multivar::{Monomial, MultiPoly};
pub use unipoly::{MAX_POLY_DEGREE, UniPoly};

use crate::ast::Unsupported;
use crate::canon::eval::to_unsupported;
use crate::num::Int;

/// Returns the least common multiple of two non-negative integers.
pub(crate) fn lcm(left: &Int, right: &Int) -> Result<Int, Unsupported> {
    if right.is_zero() {
        return Ok(left.clone());
    }
    let gcd = left.gcd(right);
    let reduced = left
        .checked_div_exact(&gcd)
        .map_err(to_unsupported)?
        .ok_or(Unsupported::OutOfScope("integer_gcd_failure"))?;
    reduced.checked_mul(right).map_err(to_unsupported)
}
