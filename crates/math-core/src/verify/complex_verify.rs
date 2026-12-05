//! Complex verification entry points.

#![forbid(unsafe_code)]

pub(super) use super::complex_verify_core::{
    check_complex_root, equivalent, is_provably_nonzero, is_zero, vanishes_at,
};
pub(super) use super::complex_verify_polar::check_complex;

/// Fixtures for integration tests; no solving logic.
#[doc(hidden)]
pub mod fixtures {
    use crate::ast::{Answer, ComplexForm, Expr};

    /// Builds a complex-polar answer.
    #[must_use]
    pub fn complex_form(
        rectangular: Expr,
        modulus: Expr,
        argument: Expr,
        polar: Expr,
        exponential: Expr,
    ) -> Answer {
        Answer::Complex(ComplexForm {
            rectangular,
            modulus,
            argument,
            polar,
            exponential,
        })
    }
}
