//! Structured didactic detail attached to a verified step.

use super::{
    Answer, Confidence, Constraint, Domain, Endpoint, Expr, Guard, MethodId, Step, SymbolId,
};

/// Explicit role of a nested sub-proof governing how `verify/detail/subproof` anchors it.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[non_exhaustive]
pub enum SubProofRole {
    /// One branch of a factored product or case split (`x - 3 = 0`, `2x - 1 = 5`).
    FactorBranch,
    /// Reduced equation after clearing denominators, radicals, or polynomial division.
    ReducedEquation,
    /// One derivative order inside higher-order differentiation.
    HigherOrderDeriv,
    /// Remainder integral inside integration by parts.
    IntegralRemainder,
    /// Antiderivative found before fundamental-theorem evaluation.
    DefinitePrimitive,
    /// Linear system solving partial-fraction coefficients.
    PartialFracSystem,
    /// Univariate equation after elimination or substitution in a system.
    SystemEliminated,
    /// Matrix inverse `A^(-1)` inside the matrix-inverse system method.
    SystemMatrixInv,
    /// Characteristic polynomial equation of a linear ODE.
    OdeCharPoly,
    /// Initial-value system solving ODE constants.
    OdeIvp,
    /// Eigenvalue characteristic equation or nullspace solve.
    EigenCharPoly,
    /// Auxiliary limit inside a series convergence test.
    SeriesTestLimit,
}

/// How the items of a case split combine logically.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[non_exhaustive]
pub enum BranchConnector {
    /// Logical disjunction (`or`).
    Or,
    /// Logical conjunction (`and`).
    And,
}

/// Semantic kind of a case split governing verification in `verify/detail/cases`.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum CaseSplitKind {
    /// Factored product with per-factor multiplicities.
    ZeroProduct {
        /// Positive multiplicity of each factor branch.
        multiplicities: Vec<u8>,
    },
    /// Absolute-value implication split `|A| = B => A = B or A = -B`.
    AbsSplit,
    /// Piecewise interval partition over real sign regions.
    PiecewiseIntervals,
    /// Parametric decision tree referencing `Answer::Conditional.branches`.
    ParametricTree,
}

/// Semantic role of an inline assignment line verified against `step.before`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[non_exhaustive]
pub enum AssignRole {
    /// Polynomial coefficient of a given degree.
    PolyCoeff {
        /// Monomial degree of the coefficient.
        degree: u8,
    },
    /// Vieta sum of roots `x_1 + x_2 = -b/a`.
    VietaSum,
    /// Vieta product of roots `x_1 * x_2 = c/a`.
    VietaProduct,
    /// Named sub-expression occurring inside `step.before`.
    SubExpr,
    /// Factor split whose product matches the target term.
    FactorSplit,
    /// Integration-by-parts split `u`, `dv` (or cyclic integral `I`).
    IntegralSplit,
    /// Quotient split `u / v` matching a fraction in `step.before`.
    QuotientSplit,
}

/// Indeterminate form met while evaluating a limit.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[non_exhaustive]
pub enum IndeterminateForm {
    /// `0/0`.
    ZeroOverZero,
    /// `inf/inf`.
    InfinityOverInfinity,
    /// `0 * inf`.
    ZeroTimesInfinity,
    /// `inf - inf`.
    InfinityMinusInfinity,
    /// `1^inf`.
    OneToInfinity,
    /// `0^0`.
    ZeroToZero,
    /// `inf^0`.
    InfinityToZero,
}

/// Kind of an inline calculation line.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[non_exhaustive]
pub enum CalcKind {
    /// Named assignment tied to `step.before`.
    Assign {
        /// Semantic role of the assignment.
        role: AssignRole,
    },
    /// Algebraic or arithmetic simplification chain.
    ExprChain,
    /// Explicit derivative calculation.
    Deriv,
    /// Explicit antiderivative calculation.
    Antideriv,
    /// Limit evaluation or indeterminate-form diagnosis.
    Limit {
        /// Indeterminate form diagnosed, when any.
        indeterminate: Option<IndeterminateForm>,
    },
    /// Determinant evaluation.
    Det,
}

/// Verdict of one candidate-root check.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[non_exhaustive]
pub enum RootVerdict {
    /// The candidate satisfies the equation and active domain.
    Valid,
    /// Substitution did not satisfy the original equation.
    ExtraneousMismatch,
    /// The candidate violated an active domain constraint.
    DomainViolation,
}

/// Sign of a test point on a 1D sign chart.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[non_exhaustive]
pub enum SignValue {
    /// Positive on the interval.
    Pos,
    /// Negative on the interval.
    Neg,
    /// Undefined on the interval.
    Undefined,
}

/// One domain guard with its equivalent simplified forms.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub struct DomainGuardItem {
    /// Guard required by the problem.
    pub constraint: Constraint,
    /// Equivalent simplified conditions (empty when `constraint` is atomic).
    pub simplified: Vec<Expr>,
}

/// One candidate-root verification result.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub struct RootCheckItem {
    /// Candidate value tested.
    pub candidate: Expr,
    /// Left-hand side evaluated at `candidate`, when defined.
    pub lhs_eval: Option<Expr>,
    /// Right-hand side evaluated at `candidate`, when defined.
    pub rhs_eval: Option<Expr>,
    /// Violated domain guard, when any.
    pub violated_guard: Option<Constraint>,
    /// Verification verdict for `candidate`.
    pub verdict: RootVerdict,
}

/// One critical point of a 1D sign chart.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub struct CriticalPoint {
    /// Exact coordinate of the critical point.
    pub value: Expr,
    /// Whether the point is a pole / domain exclusion.
    pub is_pole: bool,
    /// Whether the point belongs to the solution set.
    pub included: bool,
    /// Positive multiplicity of the zero or pole.
    pub multiplicity: u8,
}

/// One constant-sign interval between critical points.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub struct SignInterval {
    /// Lower endpoint of the interval.
    pub lower: Endpoint,
    /// Upper endpoint of the interval.
    pub upper: Endpoint,
    /// Sample point used to evaluate the sign.
    pub test_point: Option<Expr>,
    /// Value evaluated at `test_point`.
    pub test_value: Option<Expr>,
    /// Sign on this interval.
    pub sign: SignValue,
    /// Whether this interval belongs to the solution set.
    pub selected: bool,
}

/// Compact independently verified sub-proof (without alternative methods).
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub struct SubProof {
    /// Anchoring role inside the parent step.
    pub role: SubProofRole,
    /// Sub-problem solved by this proof.
    pub problem: Expr,
    /// Method used for the sub-problem.
    pub method: MethodId,
    /// Ordered target unknowns of the sub-problem.
    pub target_vars: Vec<SymbolId>,
    /// Active domain of the sub-proof.
    pub domain: Domain,
    /// Verified steps of the sub-proof.
    pub steps: Vec<Step>,
    /// Verified answer of the sub-proof.
    pub answer: Answer,
    /// Effective confidence of the sub-proof.
    pub confidence: Confidence,
}

/// One item inside a case split.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum CaseItem {
    /// Non-parametric branch with optional guard and compact sub-proof.
    Branch {
        /// Optional branch guard expression.
        guard: Option<Expr>,
        /// Verified sub-proof for this branch.
        subproof: Box<SubProof>,
    },
    /// Parametric decision-tree node grouping nested branches under one guard.
    Group {
        /// Guard defining this decision node.
        guard: Guard,
        /// Nested case items.
        children: Vec<CaseItem>,
    },
    /// Leaf referencing `Answer::Conditional.branches[branch_index]`.
    ConditionalLeaf {
        /// Zero-based index into `Answer::Conditional.branches`.
        branch_index: usize,
    },
}

/// One line of an inline calculation.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub struct CalcLine {
    /// Calculation kind governing independent verification.
    pub kind: CalcKind,
    /// Left-hand side (`None` only for indeterminate-form diagnosis lines).
    pub lhs: Option<Expr>,
    /// Explicit active variable for calculus lines when parameters are present.
    pub var: Option<SymbolId>,
    /// Explicit calculus/determinant formula (`Deriv`, `Integral`, `Limit`, `Det`).
    pub formula: Option<Expr>,
    /// Chained intermediate forms (empty only for indeterminate-form diagnosis).
    pub chain: Vec<Expr>,
    /// Verification confidence of this line.
    pub confidence: Confidence,
}

/// Structured didactic detail attached to a verified step.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum StepDetail {
    /// Inline calculation lines in presentation order.
    Calculations(Vec<CalcLine>),
    /// Domain guards collected for the step.
    DomainGuards(Vec<DomainGuardItem>),
    /// Nested independently verified sub-proof.
    SubProof(Box<SubProof>),
    /// Case split over factors, absolute values, intervals, or parameters.
    CaseSplit {
        /// Semantic split kind.
        kind: CaseSplitKind,
        /// Logical connector between items.
        connector: BranchConnector,
        /// Split items.
        items: Vec<CaseItem>,
    },
    /// Candidate-root checks.
    RootChecks(Vec<RootCheckItem>),
    /// 1D sign chart over one variable.
    SignChart {
        /// Chart variable.
        var: SymbolId,
        /// Critical points in ascending order.
        points: Vec<CriticalPoint>,
        /// Constant-sign intervals partitioning the real line.
        intervals: Vec<SignInterval>,
    },
}
