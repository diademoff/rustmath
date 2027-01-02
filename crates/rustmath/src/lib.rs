//! Native Rust interface for checked mathematics. Textual input is LaTeX.
//!
//! `Session` is an immutable mathematical context. Each budget spans parsing,
//! algebra, independent replay and conversion of checked results.
//!
//! ```
//! use rustmath::{Budget, Limits, Session, Status};
//! # fn main() -> rustmath::Result<()> {
//! let session = Session::default();
//! let mut budget = Budget::new(Limits::INTERACTIVE);
//! let answer = session.solve("x^2-5x+6=0", &mut budget)?;
//! assert_eq!(answer.conclusion().status, Status::Certified);
//! assert_eq!(answer.conclusion().solutions.as_deref(), Some(r"\{2,3\}"));
//! # Ok(()) }
//! ```

#![forbid(unsafe_code)]

// Keep the public examples executable without copying them into this crate.
#[cfg(doctest)]
#[doc = include_str!("../../../docs/RUST_API.md")]
struct Guide;

mod affine;
mod analysis;
mod bind;
mod bounds;
mod chain;
mod compose;
mod derivation;
mod error;
mod evaluate;
mod image;
mod lean;
mod linear;
mod matrix;
mod parametric;
mod present;
mod program;
mod proof;
mod quadratic;
mod repair;
mod review;
mod rewrite;
mod section;
mod session;
mod space;
mod step;
pub use space::{Section, Verdict};
mod values;
pub use values::{AtPoint, ExactReal};

pub use affine::{Affine, AffineEquation};
pub use analysis::{
    AnalysisConclusion, AnalysisStatement, CheckedAnalysis, Direction, EndBehavior, Infinity,
    Variation, VerticalAsymptote,
};
pub use bounds::{Bound, Bounds, BoundsConclusion, CheckedBounds};
pub use chain::{CaseCheck, Chain, ChainCheck, ChainIssue, Link, LinkCheck};
pub use derivation::{DerivationCheck, Submission};
pub use error::{Error, Result};
pub use evaluate::{Computation, Evaluation};
pub use image::{CheckedValue, PointInput, PointResult, ValueConclusion, ValueStatement};
pub use lean::{LeanExport, LeanProposition};
pub use linear::{CheckedLinear, LinearConclusion, LinearSpace, LinearStatement};
pub use math_algebra::{Enclosure, NewtonOutcome, Q as Rational};
pub use math_cert::linear::Certificate as LinearCertificate;
pub use math_cert::linear::matrix::Certificate as MatrixCertificate;
pub use math_cert::real::analysis::Certificate as AnalysisCertificate;
pub use math_cert::real::bounds::Certificate as BoundsCertificate;
pub use math_cert::real::image::Certificate as ValueCertificate;
pub use math_cert::real::parametric::{
    Certificate as ParametricCertificate, Decision as ParametricDecision, Degeneracy, FiberSummary,
    ParamCell, Quantifier, Report as ParametricReport,
};
pub use math_cert::real::section::{
    Certificate as SectionCertificate, Outcome as SectionOutcome, Task as SectionTask,
};
pub use math_cert::{
    CertError,
    real::{Certificate, Goal, Mode, Order, State},
    reject_duplicate_json_keys,
};
pub use math_kernel::{
    Budget, Cancellation, Context, Edge, Expr, Interpretation, Limits, Profile, Resource, Usage,
};
pub use math_kernel::{Id, Namespace, Term, op};
pub use math_parse::{Diagnostic, Kind, Parsed, Span, latex, parse};
pub use matrix::{CheckedMatrix, MatrixConclusion, MatrixResult, MatrixStatement, MatrixTask};
pub use parametric::{
    CheckedParametric, ParametricCellView, ParametricConclusion, ParametricStatement,
};
pub use present::{Conclusion, Counterexample, SignSets, Status};
pub use program::{Expansion, Timing};
pub use proof::{Checked, Query, Replayed, Statement};
pub use quadratic::{Quadratic, QuadraticEquation};
pub use review::{
    ChainRepair, ChainReview, Change, Diagnosis, Issue, Review, ReviewMode, ReviewWitness,
    StepRepair, StepReview,
};
pub use rewrite::RewriteCheck;
pub use section::{
    CheckedSection, SectionBound, SectionBounds, SectionChart, SectionConclusion,
    SectionCounterexample, SectionQuery, SectionResult, SectionSpace, SectionStatement,
    SectionUnion,
};
pub use session::Session;
pub use step::{Obligation, Reason, ReasonStatus, StepCheck};
