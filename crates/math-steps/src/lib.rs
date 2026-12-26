//! Didactic step rendering for the RustMath solver.
//!
//! Projects verified [`math_core::Solution`] values into localized step cards.
//! All explanations are embedded at compile time; this crate performs no
//! solving, rewriting, filesystem or Flutter work.

#![forbid(unsafe_code)]

// Load the same supplements for titles, theory and every translated locale.
macro_rules! school_sources {
    ($name:literal $(, $base:expr)*) => {
        [
            $($base,)*
            include_str!(concat!("../data/school/", $name, ".json")),
            include_str!(concat!("../data/school_trig/", $name, ".json")),
            include_str!(concat!("../data/school_systems/", $name, ".json")),
            include_str!(concat!("../data/school_exact/", $name, ".json")),
            include_str!(concat!("../data/school_parameters/", $name, ".json")),
        ]
    };
}

mod card;
mod card_detail;
mod catalog;
mod render;
mod render_answer_text;
mod render_arithmetic;
mod render_caption;
mod render_detail;
mod render_focus;
mod render_inequality;
mod render_labels;
mod render_m4;
mod render_m4_spans;
mod render_m4_text;
mod render_matrix;
#[cfg(test)]
mod render_matrix_tests;
mod render_parameters;
mod render_periodic;
mod render_school_exact;
mod render_school_inequalities;
mod render_school_parameters;
mod render_school_trig;
mod render_sections;
mod render_spans;
mod render_step_detail;
mod render_tuples;
mod theory;
mod theory_audit;

use core::fmt;

pub use card::{
    AlternativeCard, ConditionalBranchCard, DidacticSolution, Locale, PropertyRow, PropertySection,
    StepCard, TextSpan,
};
pub use card_detail::{
    BranchConnectorCard, CalcLineCard, CaseItemCard, CriticalPointCard, DomainGuardItemCard,
    RootCheckItemCard, RootVerdictCard, SignChartCard, SignIntervalCard, SignValueCard,
    StepDetailCard, SubProofCard,
};
pub use catalog::{Catalog, render_unsupported};
pub use render::{
    RenderOpts, render_preview_with_opts, render_preview_with_report,
    render_preview_with_report_opts, render_solution, render_solution_with_opts,
    render_solution_with_report, render_solution_with_report_opts,
};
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
