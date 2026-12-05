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
    // M3
    /// Exact trigonometric evaluation.
    TrigStandard,
    /// First-order differentiation.
    DerivStandard,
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
    SumFinite,
    SeriesConvergence,
    SeriesRadius,
    ConicClassify,
    FunctionAnalyze,
    OdeFirstOrder,
    OdeSecondOrder,
}

/// Closed phase vocabulary used by solver plans.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[non_exhaustive]
pub enum PhaseId {
    // M1
    /// Canonicalize the input expression.
    NormalizeExpr,
    /// Evaluate exact arithmetic.
    EvalExactArith,
    /// Reduce fractions.
    ReduceFractions,
    /// Produce the final canonical form.
    FinalCanonical,
    /// Canonicalize both equation sides.
    NormalizeSides,
    /// Move variable terms left.
    MoveVarsLeft,
    /// Move constants right.
    MoveConstsRight,
    /// Combine like terms.
    CombineLikeTerms,
    /// Divide by the leading coefficient.
    DivideLeadingCoeff,
    /// Rewrite into standard quadratic form.
    NormalizeStandardForm,
    /// Identify quadratic coefficients.
    IdentifyCoeffs,
    /// Compute the discriminant.
    ComputeDiscriminant,
    /// Apply the quadratic formula.
    ApplyQuadraticFormula,
    /// Simplify radicals.
    SimplifyRadicals,
    /// Factor a quadratic.
    FactorQuadratic,
    /// Split a zero product.
    ZeroProductSplit,
    /// Solve linear factors.
    SolveLinearFactors,
    /// Verify the answer.
    VerifyAnswer,
    // M2
    /// Collect the domain of the problem.
    CollectDomain,
    /// Combine fractions over a common denominator.
    CombineFractions,
    /// Factor a polynomial.
    FactorPolynomial,
    /// Clear denominators.
    ClearDenominators,
    /// Isolate a radical.
    IsolateRadical,
    /// Raise both sides to a power.
    RaiseBothSides,
    /// Isolate an absolute value.
    IsolateAbs,
    /// Split into cases.
    SplitCases,
    /// Align exponential bases.
    AlignExpBase,
    /// Substitute a common exponential.
    SubstituteExponential,
    /// Apply logarithm rules.
    ApplyLogRules,
    /// Apply an injective function.
    ApplyInjective,
    /// Build a sign chart.
    BuildSignChart,
    /// Filter roots against the domain.
    FilterDomainRoots,
    /// Analyze symbolic parameters.
    AnalyzeParameters,
    /// Eliminate a variable.
    EliminateVariable,
    /// Compute determinants.
    ComputeDeterminants,
    /// Invert a matrix.
    InvertMatrix,
    /// Back-substitute.
    BackSubstitute,
    // M3
    /// Evaluate trigonometric functions.
    TrigEvaluate,
    /// Differentiate one step.
    DifferentiateStep,
    /// Substitute the limit point.
    LimitSubstitute,
    /// Simplify a limit expression.
    LimitSimplify,
    /// Apply L'Hopital's rule.
    LimitApplyLHopital,
    /// Expand a truncated series.
    LimitExpandSeries,
    /// Integrate one step.
    IntegrateStep,
    /// Back-substitute an integration variable.
    IntegrateBackSub,
    /// Evaluate integral bounds.
    IntegrateEvalBounds,
    /// Split an area integral at zeros.
    SplitAtZeros,
    // M4
    ComplexNormalize,
    ComplexToPolar,
    CombEvaluate,
    BinomialExpand,
    MatrixReduce,
    MatrixCharPoly,
    MatrixNullspace,
    VectorCompute,
    SumClosedForm,
    SeriesTestConvergence,
    SeriesFindRadius,
    ConicCompleteSquare,
    FuncStudyProperty,
    OdeSolveGeneral,
    OdeApplyIvp,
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
