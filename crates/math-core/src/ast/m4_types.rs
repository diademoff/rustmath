//! Normative M4 budget constants and helper types (architecture v0.5).

use super::{Domain, Expr, Interval, SymbolId};

/// Matrices and vectors are at most `5 x 5` (didactic scope).
pub const MAX_MATRIX_DIM: usize = 5;
/// `500!` stays exact and bounded.
pub const MAX_FACTORIAL_N: u64 = 500;
/// `(a + b)^n` expansions stay readable.
pub const MAX_BINOMIAL_EXP: u32 = 16;
/// Direct finite-sum evaluation bound.
pub const MAX_FINITE_SUM_DIRECT: i64 = 200;
/// Largest absolute matrix power exponent evaluated exactly.
pub const MAX_MATRIX_POWER: u32 = 256;
/// Up to fourth-order constant-coefficient linear ODEs.
pub const MAX_ODE_ORDER: u8 = 4;
/// Total graph samples across all segments.
pub const MAX_GRAPH_SAMPLES: usize = 200;

/// Dedicated M4 analysis pipeline selector.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[non_exhaustive]
pub enum AnalysisMode {
    /// Conic-section classification.
    ConicSection,
    /// Function properties and graph sampling.
    FunctionProperties,
    /// Complex polar/exponential output.
    ComplexPolar,
}

/// Convergence classification with pinned ordering.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[non_exhaustive]
pub enum ConvergenceVerdict {
    /// Absolutely convergent.
    ConvergesAbsolutely,
    /// Conditionally convergent.
    ConvergesConditionally,
    /// Divergent.
    Diverges,
}

/// Series test that established the verdict.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[non_exhaustive]
pub enum SeriesTestKind {
    /// Direct finite sum.
    DirectFinite,
    /// Telescoping sum.
    Telescoping,
    /// Geometric series.
    Geometric,
    /// p-series.
    PSeries,
    /// nth-term divergence.
    NthTermDivergence,
    /// Ratio test.
    RatioTest,
    /// Root test.
    RootTest,
    /// Alternating Leibniz test.
    AlternatingLeibniz,
    /// Limit comparison test.
    LimitComparison,
}

/// Convergence result for a series.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub struct SeriesConvergence {
    /// Convergence verdict.
    pub verdict: ConvergenceVerdict,
    /// Test used.
    pub test: SeriesTestKind,
    /// Radius of convergence, when applicable.
    pub radius: Option<Expr>,
    /// Interval of convergence, when applicable.
    pub interval: Option<Interval>,
    /// Closed-form sum, when available.
    pub sum: Option<Expr>,
}

/// One eigenvalue together with its eigenvectors.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub struct EigenPair {
    /// Eigenvalue, sorted by structural order.
    pub eigenvalue: Expr,
    /// Algebraic multiplicity.
    pub multiplicity: u8,
    /// Normalized eigenvectors.
    pub eigenvectors: Vec<Vec<Expr>>,
}

/// Characteristic polynomial and its eigenpairs.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub struct EigenResult {
    /// Characteristic polynomial.
    pub char_poly: Expr,
    /// Eigenpairs in pinned order.
    pub pairs: Vec<EigenPair>,
}

/// Rectangular, polar and exponential complex form.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub struct ComplexForm {
    /// Rectangular form.
    pub rectangular: Expr,
    /// Modulus.
    pub modulus: Expr,
    /// Principal argument in `(-pi, pi]`.
    pub argument: Expr,
    /// Polar form.
    pub polar: Expr,
    /// Exponential form.
    pub exponential: Expr,
}

/// Conic-section kind with pinned ordering.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[non_exhaustive]
pub enum ConicKind {
    /// Circle.
    Circle,
    /// Ellipse.
    Ellipse,
    /// Parabola.
    Parabola,
    /// Hyperbola.
    Hyperbola,
    /// Degenerate point.
    DegeneratePoint,
    /// Degenerate pair of lines.
    DegenerateLines,
    /// Degenerate empty set.
    DegenerateEmpty,
}

/// Extracted conic properties.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub struct ConicProperties {
    /// Conic kind from the `(delta, Delta)` invariants.
    pub kind: ConicKind,
    /// Canonical equation.
    pub canonical_eq: Expr,
    /// Center, when it exists.
    pub center: Option<(Expr, Expr)>,
    /// Exact rotation `(cos t, sin t)`.
    pub rotation: Option<(Expr, Expr)>,
    /// Foci.
    pub foci: Vec<(Expr, Expr)>,
    /// Vertices.
    pub vertices: Vec<(Expr, Expr)>,
    /// Eccentricity.
    pub eccentricity: Option<Expr>,
    /// Asymptote equations.
    pub asymptotes: Vec<Expr>,
    /// Directrix equations.
    pub directrices: Vec<Expr>,
}

/// Function parity.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[non_exhaustive]
pub enum Parity {
    /// Even function.
    Even,
    /// Odd function.
    Odd,
    /// Neither even nor odd.
    Neither,
}

/// Asymptote kind.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[non_exhaustive]
pub enum AsymptoteKind {
    /// Vertical asymptote.
    Vertical,
    /// Horizontal asymptote.
    Horizontal,
    /// Oblique asymptote.
    Oblique,
}

/// One asymptote with its equation.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
#[non_exhaustive]
pub struct Asymptote {
    /// Asymptote kind.
    pub kind: AsymptoteKind,
    /// Asymptote equation.
    pub expr: Expr,
}

/// Extremum kind.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[non_exhaustive]
pub enum ExtremumKind {
    /// Local minimum.
    LocalMin,
    /// Local maximum.
    LocalMax,
}

/// One extremum with its coordinates.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
#[non_exhaustive]
pub struct Extremum {
    /// Extremum kind.
    pub kind: ExtremumKind,
    /// Abscissa.
    pub x: Expr,
    /// Ordinate.
    pub y: Expr,
}

/// Complete function analysis result.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub struct FunctionAnalysis {
    /// Function variable.
    pub var: SymbolId,
    /// Function domain.
    pub domain: Domain,
    /// x-intercepts.
    pub x_intercepts: Vec<Expr>,
    /// y-intercept.
    pub y_intercept: Option<Expr>,
    /// Parity.
    pub parity: Parity,
    /// Asymptotes.
    pub asymptotes: Vec<Asymptote>,
    /// Critical points.
    pub critical_points: Vec<Expr>,
    /// Extrema.
    pub extrema: Vec<Extremum>,
    /// Inflection points.
    pub inflection_points: Vec<Expr>,
    /// Fixed-point graph samples, at most [`MAX_GRAPH_SAMPLES`] in total.
    pub graph_samples: Vec<Vec<(i64, i64)>>,
}

/// ODE solution form.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[non_exhaustive]
pub enum OdeForm {
    /// Explicit solution.
    Explicit,
    /// Implicit solution.
    Implicit,
    /// Particular solution after the initial-value problem.
    Particular,
}

/// Complete ODE solution.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub struct OdeSolution {
    /// Dependent variable.
    pub dependent_var: SymbolId,
    /// Independent variable.
    pub independent_var: SymbolId,
    /// Solution form.
    pub form: OdeForm,
    /// Solution relation.
    pub relation: Expr,
    /// Integration constants.
    pub constants: Vec<SymbolId>,
    /// Singular solutions.
    pub singular_solutions: Vec<Expr>,
    /// Excluded values.
    pub excluded_values: Vec<Expr>,
    /// Completeness claim.
    pub completeness: super::Completeness,
}

/// Matrix/vector certificate kind.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[non_exhaustive]
pub enum MatrixCheckKind {
    /// Entry-wise arithmetic.
    Arithmetic,
    /// Determinant recomputation.
    Determinant,
    /// Inverse recomputation.
    Inverse,
    /// Rank recomputation.
    Rank,
    /// Eigenpairs.
    Eigen,
    /// Dot product.
    VectorDot,
    /// Cross product.
    VectorCross,
    /// Vector norm.
    VectorNorm,
}

/// Matrix decomposition certificate kind.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[non_exhaustive]
pub enum DecompKind {
    /// `P*A = L*U` factorization.
    Lu,
    /// `Q*R = A` orthogonal factorization.
    Qr,
    /// Nullspace basis of `A`.
    Nullspace,
    /// Column-space basis of `A`.
    Colspace,
}

/// Series certificate kind.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[non_exhaustive]
pub enum SeriesCheckKind {
    /// Finite direct sum.
    FiniteDirect,
    /// Telescoping sum.
    Telescoping,
    /// Geometric sum.
    GeometricSum,
    /// Convergence test.
    ConvergenceTest,
    /// Power-series radius and interval.
    PowerRadiusAndInterval,
}
