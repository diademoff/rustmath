//! Serializable schema for independently checked 1-parameter real algebraic
//! decomposition and quantifier elimination certificates.
#![forbid(unsafe_code)]

use crate::real::{Location, Mode, Program, State, Witness as RealWitness};
use serde::{Deserialize, Serialize};

/// Dense bivariate polynomial in `Q[a][x]` encoded as ascending powers of `x`,
/// each coefficient encoded as canonical rational strings in ascending powers of `a`.
pub type BiPolyWire = Vec<Vec<String>>;

/// Quantified question over the target variable `x` for each parameter cell `a`.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Quantifier {
    /// Full cell-by-cell parameter decomposition with fiber summaries and degeneracies.
    Cells,
    /// `exists x`: true on a parameter cell iff some admitted fiber cell is `True`.
    Exists,
    /// `forall x`: true on a parameter cell iff every admitted fiber cell is `True`.
    Forall,
    /// `exists! x`: true on a parameter cell iff exactly one isolated point is `True` and no interval is `True`.
    ExistsUnique,
}

/// Caller-supplied parametric claim (never trusted from the certificate envelope).
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Request {
    pub mode: Mode,
    pub parameter: String,
    pub variable: String,
    pub quantifier: Quantifier,
    pub predicate: Program,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub assumptions: Vec<Program>,
}

/// Untrusted factorization witness `poly = content(a) * prod factors[i]^e_i`.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PolyDecomp {
    pub poly: BiPolyWire,
    pub content: Vec<String>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub powers: Vec<(usize, u32)>,
}

/// Untrusted Bézout identity `u(a, x) * F(a, x) + v(a, x) * G(a, x) = r(a)`.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct BezoutWitness {
    pub u: BiPolyWire,
    pub v: BiPolyWire,
    pub r: Vec<String>,
}

/// Untrusted pairwise Bézout witness for distinct basis factors `factors[left]`, `factors[right]`.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PairBezoutWitness {
    pub left: usize,
    pub right: usize,
    pub identity: BezoutWitness,
}

/// One isolated real root of the specialized fiber cover at an irrational parameter value.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub enum FiberPoint {
    Rational { value: String },
    Isolated { lower: String, upper: String },
}

/// Untrusted fiber witness over an irrational algebraic parameter value `alpha`.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct AlgebraicFiberWitness {
    pub cover: BiPolyWire,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub points: Vec<FiberPoint>,
}

/// Untrusted fiber witness for one parameter cell.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub enum FiberWitness {
    Rational(RealWitness),
    Algebraic(AlgebraicFiberWitness),
}

/// Complete untrusted witness for 1-parameter CAD and quantifier replay.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Witness {
    pub parameter_line: RealWitness,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub factors: Vec<BiPolyWire>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub decompositions: Vec<PolyDecomp>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub self_bezouts: Vec<(usize, BezoutWitness)>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub pair_bezouts: Vec<PairBezoutWitness>,
    pub fibers: Vec<FiberWitness>,
}

/// Independently detected structural degeneracy at a critical parameter cell.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Degeneracy {
    /// Leading x-coefficient of a defining polynomial vanished (degree drop).
    LeadingCoefficientZero,
    /// A non-identically-zero defining polynomial collapsed to zero on this fiber.
    PolynomialVanished,
    /// A denominator or excluded hole vanished identically on this fiber.
    DenominatorVanished,
    /// Distinct roots merged (multiple root or crossing between distinct factors).
    RootCollision,
}

/// Independently computed fiber counts over the admitted cells of `x`.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct FiberSummary {
    pub admitted_cells: usize,
    pub true_points: usize,
    pub true_intervals: usize,
    pub false_cells: usize,
    pub undefined_cells: usize,
}

/// One cell of the checked parameter partition (alternating open intervals and critical points).
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ParamCell {
    pub location: Location,
    pub admitted: bool,
    pub quantified: State,
    pub fiber: FiberSummary,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub degeneracies: Vec<Degeneracy>,
}

/// Global decision derived purely from the checked parameter cells.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Decision {
    /// `Quantifier::Cells`: full parameter decomposition certified.
    Decomposed,
    /// Quantifier holds on every admitted parameter cell.
    AlwaysTrue,
    /// Quantifier is false on every admitted parameter cell.
    AlwaysFalse,
    /// Quantifier is undefined on every admitted parameter cell.
    AlwaysUndefined,
    /// Truth value depends on the parameter (or is undefined on some admitted cell).
    Conditional,
    /// No parameter value satisfies the assumptions.
    InconsistentAssumptions,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Report {
    pub decision: Decision,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub counterexample_cell: Option<usize>,
    pub cells: Vec<ParamCell>,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Certificate {
    pub version: u32,
    pub request: Request,
    pub witness: Witness,
    pub report: Report,
}
