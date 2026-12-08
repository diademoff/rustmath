//! Name-derived identifiers and the closed topic/method/phase vocabularies.

use core::fmt;

/// Deterministic, name-derived variable identifier.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct SymbolId(String);

impl SymbolId {
    /// Builds an identifier from any string-like value.
    #[must_use]
    pub fn new(value: impl Into<String>) -> Self {
        Self(value.into())
    }

    /// Returns the variable name.
    #[must_use]
    pub fn as_str(&self) -> &str {
        &self.0
    }
}

impl fmt::Display for SymbolId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0)
    }
}

/// Identifier of a rewrite rule.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct RuleId(String);

impl RuleId {
    /// Builds a rule identifier.
    #[must_use]
    pub fn new(value: impl Into<String>) -> Self {
        Self(value.into())
    }

    /// Returns the rule identifier text.
    #[must_use]
    pub fn as_str(&self) -> &str {
        &self.0
    }
}

impl fmt::Display for RuleId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0)
    }
}

/// Closed topic vocabulary.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[non_exhaustive]
pub enum TopicId {
    // M1
    /// Exact arithmetic and fractions.
    Arithmetic,
    /// Linear equations.
    LinearEquations,
    /// Quadratic equations.
    QuadraticEquations,
    // M2
    /// Univariate polynomials over `Q`.
    Polynomials,
    /// Rational expressions.
    RationalExpressions,
    /// Powers, roots and logarithms.
    PowersAndLogs,
    /// Rational equations.
    RationalEquations,
    /// Radical equations.
    RadicalEquations,
    /// Exponential equations.
    ExponentialEquations,
    /// Logarithmic equations.
    LogarithmicEquations,
    /// Absolute-value equations.
    AbsoluteEquations,
    /// Parametric equations.
    ParametricEquations,
    /// Inequalities.
    Inequalities,
    /// Linear systems.
    LinearSystems,
    // M3
    /// Exact trigonometry.
    Trigonometry,
    /// Limits.
    Limits,
    /// Derivatives.
    Derivatives,
    /// Integrals.
    Integrals,
    /// Geometric area under curves.
    AreaUnderCurve,
    // M4
    ComplexNumbers,
    Combinatorics,
    MatricesVectors,
    Series,
    ConicSections,
    FunctionProperties,
    DiffEquations,
}

/// Closed solving-method vocabulary.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[non_exhaustive]
pub enum MethodId {
    // M1
    /// Standard arithmetic simplification.
    ArithmeticStandard,
    /// Standard linear-equation plan.
    LinearStandard,
    /// Quadratic formula plan.
    QuadraticFormula,
    /// Quadratic factoring plan.
    QuadraticFactoring,
    /// Vieta's-formulas plan for quadratics.
    QuadraticVieta,
    /// Completing-the-square plan for quadratics.
    QuadraticCompletingSquare,
    // M2
    /// Standard polynomial simplification.
    PolyStandard,
    /// Polynomial factoring plan.
    PolyFactoring,
    /// Rational-expression plan.
    RationalStandard,
    /// Powers/roots/logs simplification plan.
    PowersLogsStandard,
    /// Higher-degree factorable polynomial roots.
    HigherPolyRationalRoots,
    /// Rational equations via denominator clearing.
    RationalEqStandard,
    /// Radical equations via isolating and squaring.
    RadicalEqIsolateSquare,
    /// Exponential equations in one base.
    ExponentialEqStandard,
    /// Logarithmic equations via log rules.
    LogarithmicEqStandard,
    /// Absolute-value equations via case split.
    AbsoluteEqSplit,
    /// Parametric standard form.
    ParametricStandard,
    /// Linear inequality isolation.
    InequalityLinear,
    /// Polynomial/rational sign chart.
    InequalitySignChart,
    /// Absolute-value inequality split.
    InequalityAbsSplit,
    /// Single-step transcendental inequality.
    InequalityTranscendental,
    /// Parametric inequality case split.
    InequalityParametric,
    /// Intersection of one-variable inequality members.
    InequalitySystem,
    /// Gaussian elimination.
    SystemGaussian,
    /// Substitution method.
    SystemSubstitution,
    /// Elimination method.
    SystemElimination,
    /// Cramer's rule.
    SystemCramer,
    /// Matrix-inverse method.
    SystemMatrixInverse,
    /// Single-parameter system case split.
    SystemParametric,
    /// Substitution/elimination for multi-solution nonlinear systems.
    SystemNonlinear,
    // M3
    /// Exact trigonometric evaluation.
    TrigStandard,
    /// Trigonometric equation reduction.
    TrigEquation,
    /// Trigonometric inequality reduction.
    TrigInequality,
    /// First-order differentiation.
    DerivStandard,
    /// Implicit differentiation of a relation.
    DerivImplicit,
    /// Higher-order differentiation.
    DerivHigherOrder,
    /// Direct limit evaluation.
    LimitDirect,
    /// Algebraic limit simplification.
    LimitAlgebraic,
    /// L'Hopital's rule.
    LimitLHopital,
    /// Truncated Taylor series limit.
    LimitTaylor,
    /// Table integration.
    IntegralTable,
    /// Substitution integration.
    IntegralSubstitution,
    /// Integration by parts.
    IntegralByParts,
    /// Partial-fraction integration.
    IntegralPartialFractions,
    /// Definite integration.
    IntegralDefinite,
    /// Improper integration.
    IntegralImproper,
    /// Area split at real zeros.
    AreaSplitZeros,
    /// Standalone Taylor/Maclaurin polynomial expansion.
    TaylorExpand,
    // M4
    ComplexArith,
    ComplexPolar,
    ComplexPolyRoots,
    CombinatoricsEval,
    BinomialExpansion,
    MatrixArith,
    MatrixDet,
    MatrixInverse,
    MatrixRank,
    MatrixEigen,
    VectorOps,
    MatrixLu,
    MatrixQr,
    MatrixSubspace,
    SumFinite,
    SeriesConvergence,
    SeriesRadius,
    ConicClassify,
    FunctionAnalyze,
    OdeFirstOrder,
    OdeSecondOrder,
    OdeSystem,
    LaplaceTransform,
    InverseLaplace,
}

/// Injective rewrite used to justify a non-equivalent implication step.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
#[non_exhaustive]
pub enum InjectiveKind {
    /// `b^u = b^v` implies `u = v` for a fixed base.
    ExpSameBase,
    /// `a^u = a^v` reduces through the logarithm.
    ExpTakeLog,
    /// `log_b(u) = log_b(v)` implies `u = v`.
    LogSameBase,
    /// `log_b(u) = v` lifts to `u = b^v`.
    LogLift,
    /// Odd roots are injective on the reals.
    OddRoot,
}
