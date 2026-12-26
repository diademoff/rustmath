//! Strict versioned schema for v1 proof certificates.

use serde::{Deserialize, Serialize};

use crate::rat::CertRat;
pub use crate::schema_conclusion::Conclusion;
pub use crate::schema_types::{
    BaseSet, BranchSpec, CertBound, CertComplex, CertComplexExpr, CertInterval, CertRelOp, CombOp,
    Completeness, ConicCoeffs, ConicFamily, FuncFeatureKind, MvTerm, ParamDegenerateOutcome,
    ParamExceptionalBranch, RatLimitTarget, RootFactor, RowOpSpec, TrigCircleOp,
};
pub use crate::schema_types2::{
    DerivStepKind, EqStepOpSpec, ImplicationOpSpec, IneqStepOpSpec, InjectiveMapSpec,
    PolyOutcomeKind,
};
pub use crate::schema_v43::{
    AbsCellWitness, AbsPiecewiseSpec, AbsPiecewiseWitness, AbsWeightedTerm, CondSumSpec,
    CondSumWitness, DiophConstraint, DiophConstraintKind, DiophantineBoxSpec,
    DiophantineBoxWitness, IntBound, IntPredicate, LogExpSubstKind, LogExpSubstSpec,
    LogExpSubstWitness, OptExtremumSpec, OptExtremumWitness, OptKind, ParamQuantKind,
    ParamQuantifierSpec, ParamQuantifierWitness, PlanarAreaPiece, PlanarAreaSpec,
    PlanarAreaWitness, PosCofactorWitness, RatPowExpr, RealCompareOrder, RealCompareSpec,
    RealCompareWitness, SosTerm, SplitFactorWitness, TrigIntervalKind, TrigIntervalSpec,
    TrigIntervalWitness, TrigWitnessPoint,
};
pub use crate::schema_witness::Witness;

/// Versioned certificate envelope with exact required fields (`version`, `claim`, `witness`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CertificateEnvelope {
    /// Protocol version; must equal `1`.
    pub version: u32,
    /// Structured claim independently matched against caller expectations.
    pub claim: Claim,
    /// Route-tagged witness checked without calling any solver.
    pub witness: Witness,
}

/// Structured problem expression for the certificate language.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "op", rename_all = "snake_case", deny_unknown_fields)]
pub enum CertExpr {
    /// Closed family descriptor; variables and domains are fixed by the equation.
    SchoolAlgebra {
        /// Equation or inequality over the reals.
        equation: crate::SchoolEquation,
    },
    /// Canonical rational constant `num / den`.
    Rat {
        /// Reduced rational value.
        value: CertRat,
    },
    /// Variable symbol.
    Var {
        /// Variable identifier.
        name: String,
    },
    /// Addition `left + right`.
    Add {
        /// Left operand.
        left: Box<Self>,
        /// Right operand.
        right: Box<Self>,
    },
    /// Subtraction `left - right`.
    Sub {
        /// Left operand.
        left: Box<Self>,
        /// Right operand.
        right: Box<Self>,
    },
    /// Multiplication `left * right`.
    Mul {
        /// Left operand.
        left: Box<Self>,
        /// Right operand.
        right: Box<Self>,
    },
    /// Nonnegative integer power `base ^ exp`.
    Pow {
        /// Base expression.
        base: Box<Self>,
        /// Nonnegative integer exponent.
        exp: u32,
    },
    /// Division `num / den` (tracks denominator domain exclusions).
    Div {
        /// Numerator expression.
        num: Box<Self>,
        /// Denominator expression.
        den: Box<Self>,
    },
    /// Equality predicate `lhs = rhs`.
    Eq {
        /// Left side.
        lhs: Box<Self>,
        /// Right side.
        rhs: Box<Self>,
    },
    /// Non-equality predicate `lhs != rhs`.
    Neq {
        /// Left side.
        lhs: Box<Self>,
        /// Right side.
        rhs: Box<Self>,
    },
    /// Ordering predicate `lhs rel rhs` (`<`, `<=`, `>`, `>=`).
    Ineq {
        /// Comparison operator.
        rel: CertRelOp,
        /// Left side.
        lhs: Box<Self>,
        /// Right side.
        rhs: Box<Self>,
    },
    /// Conjunction of equations forming a system.
    System {
        /// Ordered equation expressions.
        equations: Vec<Self>,
    },
    /// Constant rational matrix in row-major order.
    Matrix {
        /// Row-major canonical rational entries.
        rows: Vec<Vec<CertRat>>,
    },
    /// Infinite geometric series `sum_{k=0}^inf first_term * ratio^k`.
    GeoSeries {
        /// Initial term `a`.
        first_term: CertRat,
        /// Common ratio `r`.
        ratio: CertRat,
    },
    /// Gaussian rational arithmetic expression over `Q(i)`.
    ComplexArith {
        /// Structured `Q(i)` expression tree.
        expr: CertComplexExpr,
    },
    /// Exact combinatorial expression (`n!`, `C(n, k)`, `P(n, k)`).
    Combinatorics {
        /// Combinatorial operator.
        comb_op: CombOp,
        /// Upper integer parameter `n`.
        n: u64,
        /// Lower integer parameter `k` (`0` for factorial).
        k: u64,
    },
    /// Greatest common divisor `gcd(a, b)`.
    GcdPair {
        /// First nonnegative integer.
        a: u64,
        /// Second nonnegative integer.
        b: u64,
    },
    /// Least common multiple `lcm(a, b)`.
    LcmPair {
        /// First nonnegative integer.
        a: u64,
        /// Second nonnegative integer.
        b: u64,
    },
    /// Modular inverse `a^(-1) mod m`.
    ModInverse {
        /// Base integer `a`.
        a: u64,
        /// Modulus `m > 1`.
        modulus: u64,
    },
    /// Rational conic section `a*x^2 + b*x*y + c*y^2 + d*x + e*y + f = 0`.
    Conic {
        /// Canonical rational conic coefficients.
        coeffs: ConicCoeffs,
    },
    /// Constant-coefficient linear ODE `a2*y'' + a1*y' + a0*y = forcing(x)` over `Q[x]`.
    OdeLinearConst {
        /// Coefficient of `y''`.
        a2: CertRat,
        /// Coefficient of `y'`.
        a1: CertRat,
        /// Coefficient of `y`.
        a0: CertRat,
        /// Canonical ascending coefficients of forcing polynomial `f(x)`.
        forcing: Vec<CertRat>,
        /// Optional initial condition `(x0, y0)` asserting `y(x0) = y0`.
        ic: Option<(CertRat, CertRat)>,
    },
    /// Taylor expansion of polynomial `poly` around `x0`.
    TaylorPoly {
        /// Canonical ascending coefficients of `P(x)`.
        poly: Vec<CertRat>,
        /// Expansion center `x0`.
        x0: CertRat,
    },
    /// Rational vector pair `(u, v)` for dot or 3D cross product.
    VectorPair {
        /// Left operand vector `u`.
        u: Vec<CertRat>,
        /// Right operand vector `v`.
        v: Vec<CertRat>,
    },
    /// Direct/inverse polynomial Laplace transform problem `L{time_poly}(s)`.
    LaplacePoly {
        /// Canonical ascending coefficients of `P(t)`.
        time_poly: Vec<CertRat>,
    },
    /// Multivariate polynomial `P(x_1, ..., x_m)` of arity `arity` for gradient certification.
    MultivarPoly {
        /// Number of coordinate variables `m >= 1`.
        arity: usize,
        /// Monomial list representing `P`.
        terms: Vec<MvTerm>,
    },
    /// Bivariate implicit curve `F(x, y) = 0` evaluated at rational point `(x0, y0)`.
    ImplicitCurve {
        /// Bivariate monomial list (`exps.len() == 2`).
        terms: Vec<MvTerm>,
        /// Curve point x-coordinate.
        x0: CertRat,
        /// Curve point y-coordinate.
        y0: CertRat,
    },
    /// Exact rational unit-circle trigonometry identity problem (`c^2 + s^2 = 1`).
    TrigCircle {
        /// Operation kind (`double_angle` or `angle_add`).
        op_kind: TrigCircleOp,
        /// First unit-circle point `(c1, s1)`.
        first: (CertRat, CertRat),
        /// Optional second unit-circle point `(c2, s2)` (required for `angle_add`, `None` for `double_angle`).
        second: Option<(CertRat, CertRat)>,
    },
    /// Constant-coefficient linear ODE system `x'(t) = A * x(t) + f(t)` over `Q[t]^n`.
    OdeSystemConst {
        /// Square `n x n` coefficient matrix `A`.
        matrix: Vec<Vec<CertRat>>,
        /// Forcing polynomial vector `f(t)` (length `n`, each canonical ascending).
        forcing: Vec<Vec<CertRat>>,
    },
    /// Exact finite polynomial sum `sum_{j = 0}^{count - 1} f(start + j)`.
    FinitePolySum {
        /// Canonical ascending coefficients of polynomial term `f(k)`.
        term_poly: Vec<CertRat>,
        /// Integer lower bound `a`.
        start: i64,
        /// Nonnegative term count `n`.
        count: u64,
    },
    /// Polynomial nonlinear system `F_0(x) = 0, ..., F_{k-1}(x) = 0` over `Q^m`.
    NonlinearPolySystem {
        /// Number of coordinate variables `m >= 1`.
        arity: usize,
        /// Nonempty list of multivariate polynomials representing `F_j = 0`.
        equations: Vec<Vec<MvTerm>>,
    },
    /// Geometric area problem `integral_{lower}^{upper} |poly(x)| dx` over `Q[x]`.
    PolyArea {
        /// Canonical ascending coefficients of `p(x)`.
        poly: Vec<CertRat>,
        /// Lower bound `a`.
        lower: CertRat,
        /// Upper bound `b > a`.
        upper: CertRat,
    },
    /// Elementary invertible row-operation step applied to matrix `before`.
    MatrixRowOp {
        /// Input `m x n` matrix `A`.
        before: Vec<Vec<CertRat>>,
        /// Invertible elementary row operation.
        op_spec: RowOpSpec,
    },
    /// Univariate polynomial function-analysis problem `p(x)` over `Q[x]`.
    PolyFunction {
        /// Canonical ascending coefficients of `p(x)`.
        poly: Vec<CertRat>,
    },
    /// Rational function limit `lim_{x -> target} num(x) / den(x)` over `Q(x)`.
    RationalLimit {
        /// Canonical ascending coefficients of numerator `N(x)`.
        num: Vec<CertRat>,
        /// Canonical ascending coefficients of denominator `D(x)`.
        den: Vec<CertRat>,
        /// Approach target (`finite` or `infinity`).
        target: RatLimitTarget,
    },
    /// Polynomial equation `lhs(x) = rhs(x)` for step equivalence, outcome, implication, or substitution.
    PolyEqStep {
        /// Left-hand polynomial coefficients.
        lhs: Vec<CertRat>,
        /// Right-hand polynomial coefficients.
        rhs: Vec<CertRat>,
    },
    /// Polynomial inequality `lhs(x) rel rhs(x)` for step preservation.
    PolyIneqStep {
        /// Initial comparison operator.
        rel: CertRelOp,
        /// Left-hand polynomial coefficients.
        lhs: Vec<CertRat>,
        /// Right-hand polynomial coefficients.
        rhs: Vec<CertRat>,
    },
    /// Rational domain-filter problem (`guards` nonzero polynomials and `candidates`).
    DomainFilterProblem {
        /// Polynomial guard denominators requiring `G_j(x) != 0`.
        guards: Vec<Vec<CertRat>>,
        /// Candidate rational roots to partition into `(kept, discarded)`.
        candidates: Vec<CertRat>,
    },
    /// Pair of rational values `(lhs, rhs)` for injective map application.
    InjectiveEval {
        /// Left rational value.
        lhs: CertRat,
        /// Right rational value.
        rhs: CertRat,
    },
    /// Elementary invertible row step applied to augmented linear system `[A | b]`.
    LinearSysRowOp {
        /// Input matrix `A`.
        a_before: Vec<Vec<CertRat>>,
        /// Input RHS vector `b`.
        b_before: Vec<CertRat>,
        /// Invertible elementary row operation.
        op_spec: RowOpSpec,
    },
    /// Pair of canonical univariate polynomials `(f, g)` for deriv/IBP/ODE step rules.
    PolyPair {
        /// First polynomial `f`.
        f: Vec<CertRat>,
        /// Second polynomial `g`.
        g: Vec<CertRat>,
    },
    /// Unit-circle cosine equation or inequality bound `cos(theta) = target` / `cos(theta) >= target`.
    TrigCosBound {
        /// Target or lower bound value.
        target: CertRat,
    },
    /// Univariate polynomial GCD (`is_gcd = true`) or LCM (`is_gcd = false`) over `Q[x]`.
    PolyGcdLcm {
        /// `true` for GCD, `false` for LCM.
        is_gcd: bool,
        /// First nonzero polynomial ascending coefficients.
        left: Vec<CertRat>,
        /// Second nonzero polynomial ascending coefficients.
        right: Vec<CertRat>,
    },
    /// Symbolic-exponent identity `lhs = rhs` over strictly positive real bases.
    SymExpIdentityProblem {
        /// Left-hand symbolic-exponent expression.
        lhs: crate::sym_exp_q::CertSymExpExpr,
        /// Right-hand symbolic-exponent expression.
        rhs: crate::sym_exp_q::CertSymExpExpr,
    },
    /// Univariate polynomial degree query `deg(poly)` over `Q[x]`.
    PolyDegProblem {
        /// Canonical ascending coefficients of nonzero `poly`.
        poly: Vec<CertRat>,
    },
    /// Univariate polynomial Euclidean remainder query `rem(dividend, divisor)` over `Q[x]`.
    PolyRemProblem {
        /// Canonical ascending coefficients of dividend `A`.
        dividend: Vec<CertRat>,
        /// Canonical ascending coefficients of nonzero divisor `B`.
        divisor: Vec<CertRat>,
    },
    /// Guarded log/exp substitution problem (`v4.3.0`).
    LogExpSubst { spec: LogExpSubstSpec },
    /// Piecewise-abs polynomial inequality problem (`v4.3.0`).
    AbsPiecewise { spec: AbsPiecewiseSpec },
    /// Interval-bounded trigonometric equation/inequality problem (`v4.3.0`).
    TrigInterval { spec: TrigIntervalSpec },
    /// Global polynomial extremum optimization problem (`v4.3.0`).
    OptExtremum { spec: OptExtremumSpec },
    /// Piecewise-polynomial planar area problem (`v4.3.0`).
    PlanarArea { spec: PlanarAreaSpec },
    /// Bounded integer Diophantine box problem (`v4.3.0`).
    DiophantineBox { spec: DiophantineBoxSpec },
    /// Finite conditional integer sum problem (`v4.3.0`).
    CondSum { spec: CondSumSpec },
    /// Extended real ordering comparison problem (`v4.3.0`).
    RealCompare { spec: RealCompareSpec },
    /// 1-parameter quadratic quantifier / root-count partition problem (`v4.3.0`).
    ParamQuantifier { spec: ParamQuantifierSpec },
}

/// Complete structured claim supplied independently by the caller and embedded in the envelope.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Claim {
    /// Original structured problem.
    pub problem: CertExpr,
    /// Ordered target variables (every variable in the problem/conclusion must be bound).
    pub targets: Vec<String>,
    /// Underlying value set.
    pub base_set: BaseSet,
    /// Required list of explicit domain restrictions (may be empty).
    pub domain_restrictions: Vec<CertExpr>,
    /// Required list of assumptions (may be empty).
    pub assumptions: Vec<CertExpr>,
    /// Claimed conclusion.
    pub conclusion: Conclusion,
    /// Requested completeness level.
    pub completeness: Completeness,
}
