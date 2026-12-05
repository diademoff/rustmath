//! Textbook intermediate-step helpers for M3 calculus depth.
//!
//! Pure constructors for additive didactic intermediates. Every expression
//! returned here is derived from solver inputs with existing canonical
//! helpers, so steps built from them keep their existing `Obligation`
//! and still verify with zero final-answer change.

#![forbid(unsafe_code)]

use crate::ast::Expr;

/// Pushes `candidate` when it adds information over `existing`.
pub(crate) fn push_unique(existing: &mut Vec<Expr>, candidate: Expr, final_after: &Expr) {
    if candidate != *final_after && !existing.contains(&candidate) {
        existing.push(candidate);
    }
}
