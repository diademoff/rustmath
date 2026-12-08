//! Closed phase vocabulary used by solver plans.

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
    /// Expand a standalone Taylor/Maclaurin polynomial.
    TaylorExpand,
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
    OdeSystemSolve,
    LaplaceDirect,
    LaplaceInverse,
    // Cross-topic
    /// Apply Vieta's formulas to relate roots and coefficients.
    ApplyVieta,
    /// Complete the square.
    CompleteSquare,
}
