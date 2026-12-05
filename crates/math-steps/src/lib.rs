//! Didactic step rendering for the RustMath solver.
//!
//! Projects verified [`math_core::Solution`] values into localized step cards.
//! All explanations are embedded at compile time; this crate performs no
//! solving, rewriting, filesystem or Flutter work.

#![forbid(unsafe_code)]

mod card;
mod catalog;
mod render;
mod render_m4;
mod render_m4_text;
mod theory;
mod theory_audit;

use core::fmt;

pub use card::{AlternativeCard, DidacticSolution, Locale, StepCard};
pub use catalog::Catalog;
pub use render::{render_solution, render_unsupported};
pub use theory::{TheoryCard, TheoryCardError, TheoryCatalog, TheoryExample, audit_theory_cards};

/// Failure produced while loading or rendering didactic content.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum StepsError {
    /// The embedded catalog is malformed.
    Catalog(String),
    /// No template exists for the requested explanation key.
    MissingKey(String),
    /// The built-in rule registry could not be loaded.
    Registry(String),
}

impl fmt::Display for StepsError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Catalog(message) => write!(f, "explanation catalog error: {message}"),
            Self::MissingKey(key) => write!(f, "missing explanation key: {key}"),
            Self::Registry(message) => write!(f, "rule registry error: {message}"),
        }
    }
}

impl std::error::Error for StepsError {}
