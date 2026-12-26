//! Structured schema types for `v4.3.0` algebraic, trigonometric, optimization,
//! and planar-area certificate routes (`Wave T2`..`Wave T4-W4`).

use serde::{Deserialize, Serialize};

use crate::rat::CertRat;
use crate::schema_types::{CertRelOp, MvTerm, RootFactor};
pub use crate::schema_v43_ext::{
    CondSumSpec, CondSumWitness, DiophConstraint, DiophConstraintKind, DiophantineBoxSpec,
    DiophantineBoxWitness, IntBound, IntPredicate, ParamQuantKind, ParamQuantifierSpec,
    ParamQuantifierWitness, RatPowExpr, RealCompareOrder, RealCompareSpec, RealCompareWitness,
};

/// Positive rational weight and canonical polynomial `c_k * q_k(x)^2` in an SOS certificate.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SosTerm {
    /// Strictly positive canonical rational weight `c_k > 0`.
    pub coeff: CertRat,
    /// Canonical nonzero ascending coefficients of `q_k(x)`.
    pub poly: Vec<CertRat>,
}

/// Strictly positive root-free polynomial cofactor `Q(x) = pos_const + sum_k c_k * q_k(x)^2`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PosCofactorWitness {
    /// Canonical ascending coefficients of `Q(x)` (`deg >= 1`).
    pub poly: Vec<CertRat>,
    /// Strictly positive rational constant `c_0 > 0`.
    pub pos_const: CertRat,
    /// Non-empty SOS decomposition terms proving `Q(x) >= c_0 > 0`.
    pub sos_terms: Vec<SosTerm>,
}

/// Exact polynomial factorization `leading * prod_i (x - r_i)^m_i * pos_cofactor(x)`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SplitFactorWitness {
    /// Nonzero canonical leading coefficient.
    pub leading: CertRat,
    /// Strictly increasing rational roots with positive multiplicities.
    pub factors: Vec<RootFactor>,
    /// Optional root-free strictly positive cofactor (`None` means constant `1`).
    pub pos_cofactor: Option<PosCofactorWitness>,
}

/// Guarded substitution kind for `LogExpSubstQ`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum LogExpSubstKind {
    /// Exponential substitution `u = b^x` requiring `u > 0`.
    ExpPos,
    /// Logarithmic substitution `u = log_b(x)` (any real `u` satisfying explicit guards).
    LogAny,
}

/// Problem specification for guarded log/exp substitution (`LogExpSubstQ`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct LogExpSubstSpec {
    /// Substitution kind (`u = b^x` or `u = log_b(x)`).
    pub kind: LogExpSubstKind,
    /// Positive rational base `b > 0, b != 1`.
    pub base: CertRat,
    /// Reduced nonzero polynomial `P(u)` in canonical ascending `Q[u]` form.
    pub poly_u: Vec<CertRat>,
    /// Explicit strict positivity guards `G_j(u) > 0` in canonical `Q[u]` form.
    pub positive_guards: Vec<Vec<CertRat>>,
}

/// Proof witness for `LogExpSubstQ`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct LogExpSubstWitness {
    /// Exact factorization of `P(u)` over `Q[u]` with optional root-free positive cofactor.
    pub factorization: SplitFactorWitness,
}

/// Single weighted absolute-value term `weight * |inner(x)|` in `AbsPiecewiseQ`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct AbsWeightedTerm {
    /// Canonical rational weight.
    pub weight: CertRat,
    /// Canonical ascending coefficients of inner polynomial `A_j(x)`.
    pub inner: Vec<CertRat>,
}

/// Problem specification for piecewise-abs polynomial inequality (`AbsPiecewiseQ`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct AbsPiecewiseSpec {
    /// Ordering relation against zero (`sum w_j |A_j(x)| + base(x) rel 0`).
    pub rel: CertRelOp,
    /// Weighted absolute-value terms `weight_j * |inner_j(x)|`.
    pub abs_terms: Vec<AbsWeightedTerm>,
    /// Canonical ascending coefficients of additive base polynomial `B(x)`.
    pub base_poly: Vec<CertRat>,
}

/// Per-cell witness for `AbsPiecewiseQ`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct AbsCellWitness {
    /// Sign choice per `abs_term` (`true` for `>= 0`, `false` for `<= 0`) on this open cell.
    pub abs_signs: Vec<bool>,
    /// Canonical ascending coefficients of piece polynomial `P_i(x)` on this cell.
    pub piece_poly: Vec<CertRat>,
    /// Split factorization of `P_i(x)` (`None` iff `P_i(x)` is identically zero).
    pub factorization: Option<SplitFactorWitness>,
}

/// Proof witness for `AbsPiecewiseQ`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct AbsPiecewiseWitness {
    /// Strictly increasing rational breakpoints `b_0 < ... < b_{k-1}`.
    pub breakpoints: Vec<CertRat>,
    /// Ordered cell witnesses (`len == breakpoints.len() + 1`).
    pub cells: Vec<AbsCellWitness>,
}

/// Equation or inequality mode for `TrigIntervalQ`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum TrigIntervalKind {
    /// Trigonometric polynomial equation `F(cos, sin) = 0`.
    Equation,
    /// Trigonometric polynomial inequality `F(cos, sin) >= 0`.
    InequalityGe,
}

/// Rational unit-circle and tangent-half-angle witness point `(t, cos, sin)`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct TrigWitnessPoint {
    /// Rational half-angle tangent `t = tan(theta / 2)`.
    pub half_tan: CertRat,
    /// Exact cosine `(1 - t^2) / (1 + t^2)`.
    pub cos_val: CertRat,
    /// Exact sine `2t / (1 + t^2)`.
    pub sin_val: CertRat,
}

/// Problem specification for interval-bounded trigonometry (`TrigIntervalQ`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct TrigIntervalSpec {
    /// Equation (`= 0`) or inequality (`>= 0`).
    pub kind: TrigIntervalKind,
    /// Bivariate polynomial `F(c, s)` (`arity == 2`, var 0 = `cos`, var 1 = `sin`).
    pub trig_poly: Vec<MvTerm>,
    /// Lower tangent-half-angle bound `t_lo`.
    pub t_lo: CertRat,
    /// Upper tangent-half-angle bound `t_hi` (`t_lo <= t_hi`).
    pub t_hi: CertRat,
}

/// Proof witness for `TrigIntervalQ`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct TrigIntervalWitness {
    /// Strictly increasing half-tan points matching `Conclusion::TrigIntervalResult`.
    pub points: Vec<TrigWitnessPoint>,
    /// Optional Weierstrass polynomial factorization certifying completeness of equation roots.
    pub complete_factor: Option<SplitFactorWitness>,
}

/// Global optimization direction for `OptExtremumQ`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum OptKind {
    /// Global minimum: `p(x) >= value` for all `x` and `p(attainer) = value`.
    GlobalMin,
    /// Global maximum: `p(x) <= value` for all `x` and `p(attainer) = value`.
    GlobalMax,
}

/// Problem specification for global polynomial optimization (`OptExtremumQ`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct OptExtremumSpec {
    /// Minimum or maximum objective.
    pub kind: OptKind,
    /// Canonical ascending coefficients of polynomial `p(x)`.
    pub poly: Vec<CertRat>,
}

/// SOS + attainment witness for `OptExtremumQ`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct OptExtremumWitness {
    /// SOS terms `sum_k c_k * q_k(x)^2` (`c_k > 0`) certifying `p(x) - m` or `M - p(x)`.
    pub sos_terms: Vec<SosTerm>,
    /// Rational attaining point `x_0` matching conclusion.
    pub attainer: CertRat,
}

/// Single piecewise strip `[x_i, x_{i+1}]` bounded by `L_i(x) <= U_i(x)`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PlanarAreaPiece {
    /// Canonical ascending coefficients of upper curve `U_i(x)`.
    pub upper: Vec<CertRat>,
    /// Canonical ascending coefficients of lower curve `L_i(x)`.
    pub lower: Vec<CertRat>,
}

/// Problem specification for piecewise-polynomial planar area (`PlanarAreaQ`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PlanarAreaSpec {
    /// Strictly increasing breakpoints `x_0 < x_1 < ... < x_k` (`len >= 2`).
    pub breakpoints: Vec<CertRat>,
    /// Strip curves (`len == breakpoints.len() - 1`).
    pub pieces: Vec<PlanarAreaPiece>,
}

/// Antiderivative witness for `PlanarAreaQ`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PlanarAreaWitness {
    /// Canonical antiderivatives `F_i(x)` satisfying `F_i' = U_i - L_i`.
    pub antiderivs: Vec<Vec<CertRat>>,
}
