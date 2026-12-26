//! Structured conclusion variants for v1 proof certificates.

use serde::{Deserialize, Serialize};

use crate::rat::CertRat;
use crate::schema::CertExpr;
use crate::schema_types::{
    BranchSpec, CertComplex, CertInterval, CertRelOp, ConicFamily, FuncFeatureKind, MvTerm,
    ParamExceptionalBranch,
};
use crate::schema_types2::PolyOutcomeKind;
use crate::schema_v43::{RealCompareOrder, TrigWitnessPoint};

/// Structured conclusion claimed by a certificate.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub enum Conclusion {
    /// `base^x` lies in the listed positive intervals, with `base > 1`.
    ExponentialIntervals {
        base: i64,
        intervals: Vec<CertInterval>,
    },
    /// `(offset + c*sqrt(radicand))/den` for each strictly increasing coefficient c.
    /// Square-free radicand > 1, positive denominator, reduced common scale.
    SurdRoots {
        offset: i64,
        coefficients: Vec<i64>,
        radicand: i64,
        den: i64,
    },
    /// `lower < log_base(x²) <= upper` (two symmetric intervals, excluding zero).
    LogSquareBand {
        base: i64,
        lower: CertRat,
        upper: i64,
    },
    /// `(shift + 1, shift + sqrt(radicand)]`, nonsquare radicand.
    ShiftedSqrtBand { shift: i64, radicand: i64 },
    /// `atan(v) + 2πm` for each v, m an arbitrary integer.
    AtanGrid { values: Vec<CertRat> },
    /// `asin(v) + 2πm` for each v, m an arbitrary integer.
    AsinGrid { values: Vec<CertRat> },
    /// `±acos(v)/2 + πm` for each v, m an arbitrary integer.
    AcosHalfGrid { values: Vec<CertRat> },
    /// `±acos(rπ/den) + 2πm` for each r in offsets, m an arbitrary integer.
    AcosPiGrid { den: i64, offsets: Vec<i64> },
    /// For each `[u,v]`, `x=s atan(√u)+πm`, `y=s atan(√v)+πn`, `z=π-x-y`,
    /// with a shared sign s and independent integers m,n.
    TanSumGrid { squares: Vec<[CertRat; 2]> },
    /// `[lower, (offset + coefficient*sqrt(radicand))/den)` with square-free
    /// radicand > 1, positive denominator and primitive integer coefficients.
    SurdInterval {
        lower: i64,
        offset: i64,
        coefficient: i64,
        radicand: i64,
        den: i64,
    },
    /// Complete set of `log_base(argument)` for base > 1 and strictly increasing
    /// positive arguments. All fractions are reduced.
    LogRoots {
        base: CertRat,
        arguments: Vec<CertRat>,
    },
    /// `x = (offset + period*m)π/den` for each offset and integer m; zero period is finite.
    PiGrid {
        den: i64,
        period: i64,
        offsets: Vec<i64>,
    },
    /// Finite set `x = cot(offset*π/den)` with angles strictly between 0 and π.
    CotGrid { den: i64, offsets: Vec<i64> },
    /// Finite set `x = cos(offset*π/den)` with strictly increasing offsets in `[0,den]`.
    CosGrid { den: i64, offsets: Vec<i64> },
    /// For each lexicographically increasing pair, coordinate i equals
    /// `(pair[i]+periods[i]*m_i)π/dens[i]`, with independent integers m_i.
    PiPairGrid {
        dens: [i64; 2],
        periods: [i64; 2],
        pairs: Vec<[i64; 2]>,
    },
    /// Each `[r,s]` gives `x=(r+x_period*m)π/den`, `y=atan(s/√2)+y_period*nπ`
    /// for independent integers m,n and principal atan.
    SinTanGrid {
        den: i64,
        x_period: i64,
        y_period: i64,
        pairs: Vec<[i64; 2]>,
    },
    /// Expression identity `lhs = rhs`.
    Identity {
        /// Left-hand expression.
        lhs: CertExpr,
        /// Right-hand expression.
        rhs: CertExpr,
    },
    /// Finite root set for an equation.
    RootSet {
        /// Listed rational roots.
        roots: Vec<CertRat>,
    },
    /// Unique rational solution vector aligned with `Claim::targets`.
    LinearSolution {
        /// Ordered solution coordinates matching `targets`.
        values: Vec<CertRat>,
    },
    /// Canonical disjoint coalesced solution intervals of an inequality.
    IntervalSet {
        /// Ordered disjoint intervals (empty vector for no solution).
        intervals: Vec<CertInterval>,
    },
    /// Claim that all values in the base set satisfy the problem.
    AllBaseSet,
    /// Parametric case split over branches.
    CaseSplit {
        /// Listed branch guards (`guard_var`, `is_zero`).
        branches: Vec<BranchSpec>,
    },
    /// Complete covering-partition solution of a parametric linear equation `A(p)*x + B(p) = 0`.
    ParametricLinear {
        /// Parameter symbol `p` (distinct from target `x`).
        param: String,
        /// Generic unique solution expression `N(p)/D(p)` valid when `A(p) != 0`.
        generic_root: CertExpr,
        /// Ordered exceptional branches at every root of `A(p)`.
        exceptional: Vec<ParamExceptionalBranch>,
    },
    /// Euclidean polynomial division `A(x) = B(x) * quotient(x) + remainder(x)` with `deg(R) < deg(B)`.
    PolyDivision {
        /// Quotient polynomial expression `Q(x)`.
        quotient: CertExpr,
        /// Remainder polynomial expression `R(x)`.
        remainder: CertExpr,
    },
    /// Formal `order`-th derivative `d^order/dx^order problem = derivative`.
    PolyDerivative {
        /// Positive differentiation order (`>= 1`).
        order: u32,
        /// Claimed derivative polynomial expression.
        derivative: CertExpr,
    },
    /// Polynomial antiderivative `d/dx antiderivative = problem` (up to `+ C`).
    PolyAntiderivative {
        /// Claimed antiderivative polynomial expression.
        antiderivative: CertExpr,
    },
    /// Definite polynomial integral `integral_{lower}^{upper} problem dx = value` via FTC.
    PolyDefiniteIntegral {
        /// Lower rational bound `a`.
        lower: CertRat,
        /// Upper rational bound `b`.
        upper: CertRat,
        /// Exact rational value `F(b) - F(a)`.
        value: CertRat,
    },
    /// Exact rational eigenpair `A * eigenvector = eigenvalue * eigenvector` (`eigenvector != 0`).
    MatrixEigenpair {
        /// Exact rational eigenvalue `lambda`.
        eigenvalue: CertRat,
        /// Nonzero rational eigenvector `v`.
        eigenvector: Vec<CertRat>,
    },
    /// Convergent infinite geometric series sum `sum_{k=0}^inf a * r^k = sum` (`|r| < 1`).
    GeoSeriesSum {
        /// Exact rational limit sum `a / (1 - r)`.
        sum: CertRat,
    },
    /// Exact Gaussian rational value `re + im * i` over `Q(i)`.
    ComplexValue {
        /// Canonical Gaussian rational result.
        value: CertComplex,
    },
    /// Exact nonnegative integer combinatorial value encoded as canonical decimal digits.
    CombValue {
        /// Canonical base-10 integer string without leading zeros.
        decimal: String,
    },
    /// Exact greatest common divisor `gcd(a, b) = gcd`.
    GcdValue {
        /// Positive greatest common divisor.
        gcd: u64,
    },
    /// Exact least common multiple `lcm(a, b) = lcm`.
    LcmValue {
        /// Exact least common multiple.
        lcm: u64,
    },
    /// Exact unique modular inverse `x` in `0..m` satisfying `(a * x) % m = 1`.
    ModInverseValue {
        /// Canonical residue `0 <= inverse < m`.
        inverse: u64,
    },
    /// Conic section family and optional exact center `(h, k)` over `Q`.
    ConicClass {
        /// Classified conic family.
        family: ConicFamily,
        /// Optional exact center `(h, k)` when `Delta != 0`.
        center: Option<(CertRat, CertRat)>,
    },
    /// Exact LU decomposition `P * A = L * U` with unit lower-triangular `L` and upper-triangular `U`.
    MatrixLuDecomp {
        /// Row permutation matrix `P`.
        p_mat: Vec<Vec<CertRat>>,
        /// Unit lower-triangular factor `L`.
        l_mat: Vec<Vec<CertRat>>,
        /// Upper-triangular factor `U`.
        u_mat: Vec<Vec<CertRat>>,
    },
    /// Exact nonzero nullspace vector `v` satisfying `A * v = 0`.
    MatrixNullspaceVec {
        /// Nonzero kernel vector `v`.
        vector: Vec<CertRat>,
    },
    /// Polynomial solution `y(x) in Q[x]` of `a2*y'' + a1*y' + a0*y = forcing(x)`.
    OdePolySolution {
        /// Canonical ascending coefficients of `y(x)`.
        solution_coeffs: Vec<CertRat>,
    },
    /// Exact Taylor coefficients `[c_0, ..., c_n]` in `(x - x0)^k`.
    TaylorCoeffs {
        /// Canonical Taylor coefficients around `x0`.
        coeffs: Vec<CertRat>,
    },
    /// Exact rational dot product `u . v`.
    VectorDotValue {
        /// Exact scalar dot product.
        value: CertRat,
    },
    /// Exact 3D rational cross product `u x v`.
    VectorCross3Value {
        /// Exact 3-element cross-product vector.
        vector: Vec<CertRat>,
    },
    /// Polynomial Laplace transform coefficients `b_k` in `sum b_k / s^(k+1)`.
    LaplacePolyCoeffs {
        /// Canonical ascending coefficients `[b_0, b_1, ...]`.
        laplace_coeffs: Vec<CertRat>,
    },
    /// Exact multivariate gradient `[dP/dx_0, ..., dP/dx_{m-1}]`.
    GradientPolys {
        /// Ordered partial-derivative polynomials matching `arity`.
        partials: Vec<Vec<MvTerm>>,
    },
    /// Exact implicit derivative slope `dy/dx` at `(x0, y0)` on `F(x, y) = 0`.
    ImplicitSlope {
        /// Exact rational slope satisfying `F_x(x0, y0) + F_y(x0, y0) * slope = 0`.
        slope: CertRat,
    },
    /// Exact unit-circle `(cos, sin)` output pair.
    TrigCirclePair {
        /// Exact cosine output.
        cos_val: CertRat,
        /// Exact sine output.
        sin_val: CertRat,
    },
    /// Polynomial solution vector `x(t) in Q[t]^n` of `x' = A * x + f(t)`.
    OdeSystemPolySolution {
        /// Component polynomials `[x_0(t), ..., x_{n-1}(t)]` in ascending canonical form.
        solution_polys: Vec<Vec<CertRat>>,
    },
    /// Exact rational value of a finite polynomial sum.
    FiniteSumValue {
        /// Exact total `sum_{j = 0}^{count - 1} f(start + j)`.
        total: CertRat,
    },
    /// Distinct rational solution tuples of a polynomial nonlinear system.
    NonlinearTuples {
        /// Pairwise distinct solution tuples in `Q^m`.
        tuples: Vec<Vec<CertRat>>,
    },
    /// Exact nonnegative geometric area `integral_a^b |p(x)| dx` over a signed partition.
    PolyAreaValue {
        /// Nonnegative exact rational total area.
        area: CertRat,
    },
    /// Resulting matrix `A'` after applying an invertible elementary row operation to `A`.
    MatrixRowTransformed {
        /// Resulting `m x n` matrix after the row step.
        after: Vec<Vec<CertRat>>,
    },
    /// Certified polynomial extremum or inflection point `(x0, y0)`.
    FuncFeaturePoint {
        /// Horizontal coordinate `x0`.
        x0: CertRat,
        /// Exact value `y0 = p(x0)`.
        y0: CertRat,
        /// Certified feature classification.
        feature_kind: FuncFeatureKind,
    },
    /// Exact rational limit value `lim N(x) / D(x) = value`.
    RatLimitValue {
        /// Exact rational limit.
        value: CertRat,
    },
    /// Resulting polynomial equation `(lhs_after, rhs_after)` after an equivalence step.
    EqStepResult {
        /// Transformed left-hand polynomial.
        lhs_after: Vec<CertRat>,
        /// Transformed right-hand polynomial.
        rhs_after: Vec<CertRat>,
    },
    /// Resulting polynomial inequality `(rel_after, lhs_after, rhs_after)` after a step.
    IneqStepResult {
        /// Resulting comparison operator (flipped iff negative scale).
        rel_after: CertRelOp,
        /// Transformed left-hand polynomial.
        lhs_after: Vec<CertRat>,
        /// Transformed right-hand polynomial.
        rhs_after: Vec<CertRat>,
    },
    /// Complete domain-filter partition `(kept, discarded)`.
    DomainFilterResult {
        /// Admissible roots satisfying all guards.
        kept: Vec<CertRat>,
        /// Rejected candidates violating at least one guard.
        discarded: Vec<CertRat>,
    },
    /// Certified degenerate polynomial equation outcome (`identity` or `no_solution`).
    PolyOutcome {
        /// Certified outcome classification.
        outcome: PolyOutcomeKind,
    },
    /// Resulting rational pair `(f(lhs), f(rhs))` under a certified injective map.
    InjectivePair {
        /// Image of `lhs`.
        f_lhs: CertRat,
        /// Image of `rhs`.
        f_rhs: CertRat,
    },
    /// Resulting linear system `[A' | b']` after an invertible row operation.
    LinearSysTransformed {
        /// Resulting coefficient matrix `A'`.
        a_after: Vec<Vec<CertRat>>,
        /// Resulting RHS vector `b'`.
        b_after: Vec<CertRat>,
    },
    /// Resulting formal derivative from a single differentiation rule step.
    DerivStepResult {
        /// Canonical derivative polynomial.
        derivative: Vec<CertRat>,
    },
    /// Resulting remainder integrand `u' * v` from an integration-by-parts step.
    IbpStepResult {
        /// Canonical polynomial `u' * v`.
        remainder: Vec<CertRat>,
    },
    /// Resulting antiderivative `F(g(x))` from a u-substitution back-substitution step.
    USubstResult {
        /// Canonical antiderivative polynomial.
        antideriv: Vec<CertRat>,
    },
    /// Certified FTC evaluation bar `[F]_a^b = fb - fa = total`.
    FtcBarResult {
        /// Lower endpoint value `F(a)`.
        fa: CertRat,
        /// Upper endpoint value `F(b)`.
        fb: CertRat,
        /// Exact difference `F(b) - F(a)`.
        total: CertRat,
    },
    /// Certified compositional ODE integrating-factor step.
    OdeStepVerified,
    /// Resulting polynomial equation from a forward-implication step (sound-only).
    ImplicationResult {
        /// Transformed left-hand polynomial.
        lhs_after: Vec<CertRat>,
        /// Transformed right-hand polynomial.
        rhs_after: Vec<CertRat>,
    },
    /// Certified unit-circle cosine equation result (`None` when `|target| > 1`).
    TrigCosEqResult {
        /// Optional unit-circle witness `(c, s)` with `c = target`.
        point: Option<(CertRat, CertRat)>,
    },
    /// Certified unit-circle cosine inequality result (`always_holds` or witness point).
    TrigCosGeResult {
        /// True when `bound <= -1` (holds for all angles).
        always_holds: bool,
        /// Optional unit-circle witness `(c, s)` with `c >= bound`.
        point: Option<(CertRat, CertRat)>,
    },
    /// Certified polynomial L'Hopital `0/0` limit value `N'(x0) / D'(x0)`.
    LimitLhopitalValue {
        /// Exact rational limit.
        value: CertRat,
    },
    /// Sound-only verified candidate roots (`lhs(r) = rhs(r)` for each listed root).
    SubstRootsVerified {
        /// Listed rational roots.
        roots: Vec<CertRat>,
    },
    /// Certified canonical positive-leading-coefficient polynomial GCD or LCM over `Q[x]`.
    PolyGcdLcmValue {
        /// Canonical ascending coefficients of `gcd(A, B)` or `lcm(A, B)`.
        coeffs: Vec<CertRat>,
    },
    /// Certified symbolic-exponent identity `lhs = rhs` over positive real bases.
    SymExpIdentity {
        /// Left-hand symbolic-exponent expression.
        lhs: crate::sym_exp_q::CertSymExpExpr,
        /// Right-hand symbolic-exponent expression.
        rhs: crate::sym_exp_q::CertSymExpExpr,
    },
    /// Certified univariate polynomial degree `deg(poly) = degree`.
    PolyDegValue {
        /// Nonnegative exact degree.
        degree: u32,
    },
    /// Certified univariate polynomial Euclidean remainder `rem(A, B) = remainder`.
    PolyRemValue {
        /// Canonical ascending coefficients of remainder `R`.
        remainder: Vec<CertRat>,
    },
    /// Certified guarded log/exp substitution partition `(kept_u, rejected_u)` (`v4.3.0`).
    LogExpSubstResult {
        kept_u: Vec<CertRat>,
        rejected_u: Vec<CertRat>,
    },
    /// Certified canonical solution intervals for piecewise-abs inequality (`v4.3.0`).
    AbsPiecewiseResult { intervals: Vec<CertInterval> },
    /// Certified unit-circle / half-tan witness points on `[t_lo, t_hi]` (`v4.3.0`).
    TrigIntervalResult { points: Vec<TrigWitnessPoint> },
    /// Certified global polynomial extremum value and rational attaining point (`v4.3.0`).
    OptExtremumValue { value: CertRat, attainer: CertRat },
    /// Certified nonnegative piecewise-polynomial planar region area (`v4.3.0`).
    PlanarAreaValue { area: CertRat },
    /// Certified complete sorted integer solution tuples in a bounded Diophantine box (`v4.3.0`).
    DiophantineBoxResult { solutions: Vec<Vec<i64>> },
    /// Certified exact conditional sum and qualifying element count (`v4.3.0`).
    CondSumValue { total: CertRat, match_count: u64 },
    /// Certified exact real ordering (`<`, `=`, `>`) (`v4.3.0`).
    RealCompareResult { order: RealCompareOrder },
    /// Certified canonical qualifying parameter intervals for a quadratic quantifier (`v4.3.0`).
    ParamQuantifierResult { intervals: Vec<CertInterval> },
}
