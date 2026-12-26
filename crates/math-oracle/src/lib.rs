//! Dev-only differential oracle against offline SymPy 1.14.0.
//!
//! The crate is excluded from the default workspace test run. It loads a
//! curated corpus, solves and verifies every case with `math-core`, then
//! sends the whole batch to the pinned Python oracle in one process.

use std::fmt;
use std::path::PathBuf;

mod compare;
mod encode;
mod encode_m4;
pub mod gap_external;
pub mod gap_gen;
pub mod gap_report;
pub mod gap_runner;
mod gap_tier1;
mod gap_tier2;
mod gap_tier3;
mod gap_tier4;
mod gap_wave3_alg;
mod gap_wave3_calc;
mod gap_wave4_alg;
mod gap_wave4_calc;
mod gap_wave5_alg;
mod gap_wave5_calc;
mod gap_wave5_m4;
mod sympy_bridge;
pub mod v43;

pub use compare::{Corpus, CorpusCase};
pub use sympy_bridge::python_path;

/// One corpus case where Rust and SymPy disagree.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CaseDisagreement {
    /// Corpus identifier.
    pub id: String,
    /// Human-readable SymPy/Rust difference.
    pub detail: String,
}

/// Aggregate result of one oracle run.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OracleSummary {
    /// Number of cases sent to SymPy.
    pub total: usize,
    /// Number of cases with exact symbolic agreement.
    pub agreed: usize,
    /// Every disagreement, in corpus order.
    pub disagreements: Vec<CaseDisagreement>,
    /// SymPy version reported by the Python process.
    pub sympy_version: String,
}

impl OracleSummary {
    /// Returns true when every case verified and matched SymPy.
    #[must_use]
    pub fn all_agreed(&self) -> bool {
        self.total > 0 && self.agreed == self.total && self.disagreements.is_empty()
    }
}

/// Oracle bridge failure.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum OracleError {
    /// The corpus contained no cases.
    EmptyCorpus,
    /// The corpus JSON could not be decoded.
    InvalidCorpus(String),
    /// A corpus input could not be parsed or converted to the typed IR.
    CaseParse {
        /// Corpus identifier.
        case: String,
        /// Parser message.
        message: String,
    },
    /// `math-core` rejected a corpus input.
    CaseSolve {
        /// Corpus identifier.
        case: String,
        /// Solver message.
        message: String,
    },
    /// A solved corpus case failed independent verification.
    Verification {
        /// Corpus identifier.
        case: String,
    },
    /// An expression tree could not be encoded for the bridge.
    Encode(String),
    /// The configured Python interpreter does not exist.
    PythonMissing(PathBuf),
    /// The Python process failed.
    Python {
        /// Exit status description.
        status: String,
        /// Captured stderr.
        stderr: String,
    },
    /// The Python report could not be decoded.
    Decode(String),
}

impl fmt::Display for OracleError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::EmptyCorpus => f.write_str("oracle corpus is empty"),
            Self::InvalidCorpus(message) => write!(f, "invalid corpus: {message}"),
            Self::CaseParse { case, message } => write!(f, "case {case}: parse error: {message}"),
            Self::CaseSolve { case, message } => write!(f, "case {case}: solve error: {message}"),
            Self::Verification { case } => write!(f, "case {case}: verification failed"),
            Self::Encode(message) => write!(f, "encode error: {message}"),
            Self::PythonMissing(path) => {
                write!(f, "python interpreter not found: {}", path.display())
            }
            Self::Python { status, stderr } => {
                write!(f, "python oracle failed ({status}): {stderr}")
            }
            Self::Decode(message) => write!(f, "oracle report decode error: {message}"),
        }
    }
}

impl std::error::Error for OracleError {}

/// Solves and verifies the whole corpus, then compares it with SymPy.
///
/// # Errors
///
/// Returns [`OracleError`] when the corpus is invalid, a case cannot be parsed,
/// solved or verified, the Python process fails, or its report is malformed.
pub fn run_corpus(corpus_json: &str) -> Result<OracleSummary, OracleError> {
    let corpus: Corpus = serde_json::from_str(corpus_json)
        .map_err(|error| OracleError::InvalidCorpus(error.to_string()))?;
    if corpus.cases.is_empty() {
        return Err(OracleError::EmptyCorpus);
    }
    let request = compare::build_request(&corpus)?;
    let response = sympy_bridge::run(&request)?;
    compare::summarize_response(&response)
}

/// Solves and verifies an in-memory case list, then compares it with SymPy.
///
/// Returns an empty summary without invoking Python when `cases` is empty.
///
/// # Errors
///
/// Returns [`OracleError`] when a case cannot be parsed, solved or verified,
/// the Python process fails, or its report is malformed.
pub fn run_cases(cases: &[CorpusCase]) -> Result<OracleSummary, OracleError> {
    if cases.is_empty() {
        return Ok(OracleSummary {
            total: 0,
            agreed: 0,
            disagreements: Vec::new(),
            sympy_version: String::new(),
        });
    }
    let corpus = Corpus {
        cases: cases.to_vec(),
    };
    let request = compare::build_request(&corpus)?;
    let response = sympy_bridge::run(&request)?;
    compare::summarize_response(&response)
}
