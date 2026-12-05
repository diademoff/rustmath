//! Textbook intermediate-step helpers for M4 depth.
//!
//! Pure constructors for additive didactic intermediates (polar modulus
//! and argument, cofactor expansion, characteristic polynomial, series
//! test terms, conic invariants, ODE factors). Existing obligations are
//! reused, so verification and final answers are unchanged.

#![forbid(unsafe_code)]

use crate::ast::Expr;

/// Pushes `candidate` when it adds information over `existing`.
pub(crate) fn push_unique(existing: &mut Vec<Expr>, candidate: Expr, final_after: &Expr) {
    if candidate != *final_after && !existing.contains(&candidate) {
        existing.push(candidate);
    }
}
