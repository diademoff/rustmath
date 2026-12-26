//! Structured schema types for `v4.3.0` discrete, real-comparison, and parametric
//! quantifier certificate routes (`Wave T4-W5`..`Wave T5`).

use serde::{Deserialize, Serialize};

use crate::rat::CertRat;
use crate::schema_types::{CertRelOp, MvTerm};

/// Inclusive integer axis bound `[lo, hi]` for `DiophantineBoxQ`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct IntBound {
    /// Inclusive lower integer bound.
    pub lo: i64,
    /// Inclusive upper integer bound (`lo <= hi`).
    pub hi: i64,
}

/// Constraint comparator against zero for `DiophantineBoxQ`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum DiophConstraintKind {
    /// `P(x) = 0`.
    EqZero,
    /// `P(x) != 0`.
    NeqZero,
    /// `P(x) < 0`.
    LtZero,
    /// `P(x) <= 0`.
    LeZero,
    /// `P(x) > 0`.
    GtZero,
    /// `P(x) >= 0`.
    GeZero,
}

/// Single multivariate polynomial constraint for `DiophantineBoxQ`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct DiophConstraint {
    /// Relation against zero.
    pub kind: DiophConstraintKind,
    /// Multivariate polynomial `P(x_1, ..., x_d)` over `Q`.
    pub poly: Vec<MvTerm>,
}

/// Problem specification for bounded integer Diophantine box (`DiophantineBoxQ`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct DiophantineBoxSpec {
    /// Inclusive box bounds per coordinate (`d >= 1`, total lattice points `<= 4096`).
    pub bounds: Vec<IntBound>,
    /// Non-empty list of multivariate polynomial constraints.
    pub constraints: Vec<DiophConstraint>,
}

/// Enumeration witness for `DiophantineBoxQ`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct DiophantineBoxWitness {
    /// Exact total lattice point count `prod_i (hi_i - lo_i + 1) <= 4096`.
    pub box_cardinality: u64,
    /// Lexicographically sorted distinct integer solutions matching conclusion.
    pub solutions: Vec<Vec<i64>>,
}

/// Integer predicate AST for `CondSumQ`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub enum IntPredicate {
    /// Divisibility predicate `divisor != 0 && k % divisor == 0`.
    DivisibleBy { divisor: i64 },
    /// Non-divisibility predicate `divisor != 0 && k % divisor != 0`.
    NotDivisibleBy { divisor: i64 },
    /// Polynomial inequality `poly(k) rel 0` over `Q[k]`.
    PolyRel { rel: CertRelOp, poly: Vec<CertRat> },
    /// Polynomial equality `poly(k) = 0` over `Q[k]`.
    PolyEqZero { poly: Vec<CertRat> },
    /// Non-empty conjunction of sub-predicates.
    And { clauses: Vec<Self> },
    /// Non-empty disjunction of sub-predicates.
    Or { clauses: Vec<Self> },
}

/// Problem specification for finite conditional sum (`CondSumQ`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CondSumSpec {
    /// Inclusive integer lower bound `lo`.
    pub lo: i64,
    /// Inclusive integer upper bound `hi` (`lo <= hi`, count `<= 4096`).
    pub hi: i64,
    /// Summand polynomial `f(k)` in canonical ascending `Q[k]` form.
    pub term_poly: Vec<CertRat>,
    /// Qualifying integer predicate `P(k)`.
    pub predicate: IntPredicate,
}

/// Replay witness for `CondSumQ`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CondSumWitness {
    /// Exact sum matching `Conclusion::CondSumValue`.
    pub total: CertRat,
    /// Exact qualifying count matching `Conclusion::CondSumValue`.
    pub match_count: u64,
}

/// Exact trichotomy ordering result for `RealCompareQ`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum RealCompareOrder {
    /// `lhs < rhs`.
    Less,
    /// `lhs = rhs`.
    Equal,
    /// `lhs > rhs`.
    Greater,
}

/// Nonnegative rational power expression `base^(exp_num / exp_den)` (`base >= 0`, `exp_den >= 1`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RatPowExpr {
    /// Canonical nonnegative rational base `a >= 0`.
    pub base: CertRat,
    /// Integer exponent numerator `p`.
    pub exp_num: i32,
    /// Positive integer exponent denominator `q >= 1`.
    pub exp_den: u32,
}

/// Problem specification for extended real comparison (`RealCompareQ`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "mode", rename_all = "snake_case", deny_unknown_fields)]
pub enum RealCompareSpec {
    /// Compare two rational-power values `a^(p/q)` vs `b^(r/s)`.
    RatPowPair { lhs: RatPowExpr, rhs: RatPowExpr },
    /// Compare two certified rational intervals `[lhs_lo, lhs_hi]` vs `[rhs_lo, rhs_hi]`.
    IntervalPair {
        lhs_lo: CertRat,
        lhs_hi: CertRat,
        rhs_lo: CertRat,
        rhs_hi: CertRat,
    },
}

/// Proof witness for `RealCompareQ`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "mode", rename_all = "snake_case", deny_unknown_fields)]
pub enum RealCompareWitness {
    /// Common-denominator integer power lifting `a^(lhs_exp) <=> b^(rhs_exp)`.
    PowerLift { lhs_exp: u32, rhs_exp: u32 },
    /// Certified disjoint rational interval enclosures `[lhs_lo, lhs_hi]` vs `[rhs_lo, rhs_hi]`.
    DisjointIntervals {
        lhs_lo: CertRat,
        lhs_hi: CertRat,
        rhs_lo: CertRat,
        rhs_hi: CertRat,
    },
}

/// Quantifier or exact finite real-root-count predicate for `ParamQuantifierQ`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub enum ParamQuantKind {
    /// At least one real root `x in R`.
    Exists,
    /// All real values `x in R` satisfy `A(a)x^2 + B(a)x + C(a) = 0`.
    Forall,
    /// Exact finite real root cardinality `count` (`0`, `1`, or `2`).
    ExactCard { count: u8 },
}

/// Problem specification for 1-parameter quadratic quantifier partition (`ParamQuantifierQ`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ParamQuantifierSpec {
    /// Canonical ascending coefficients of `A(a)`.
    pub poly_a: Vec<CertRat>,
    /// Canonical ascending coefficients of `B(a)`.
    pub poly_b: Vec<CertRat>,
    /// Canonical ascending coefficients of `C(a)`.
    pub poly_c: Vec<CertRat>,
    /// Quantifier / root-count predicate over `x in R`.
    pub quantifier: ParamQuantKind,
}

/// Partition witness for `ParamQuantifierQ`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ParamQuantifierWitness {
    /// Strictly increasing critical points `a_1 < ... < a_k` (`A(a) = 0` or `D(a) = 0`).
    pub critical_points: Vec<CertRat>,
    /// One rational sample interior point per cell (`len == critical_points.len() + 1`).
    pub cell_samples: Vec<CertRat>,
}
