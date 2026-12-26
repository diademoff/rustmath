//! Route-tagged witness definitions for v1 proof certificates.

use serde::{Deserialize, Serialize};

use crate::rat::CertRat;
use crate::schema_types::{CertComplex, ConicCoeffs, RootFactor};
use crate::schema_v43::{
    AbsPiecewiseWitness, CondSumWitness, DiophantineBoxWitness, LogExpSubstWitness,
    OptExtremumWitness, ParamQuantifierWitness, PlanarAreaWitness, RealCompareWitness,
    TrigIntervalWitness,
};

/// Route-tagged proof witness containing only route-specific evidence.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "route", rename_all = "snake_case", deny_unknown_fields)]
pub enum Witness {
    /// Recompute the entire solution from the school algebra descriptor.
    SchoolAlgebraQ {},
    /// Univariate polynomial identity over `Q`: ascending coefficients without trailing zeros.
    PolyIdentityQ {
        /// Common reduced coefficient vector in ascending degree order (`[]` for zero).
        coeffs: Vec<CertRat>,
    },
    /// Complete split-factorization witness `leading * prod_i (x - root_i)^m_i` over `Q`/`R`/`C`.
    PolyRootSetQ {
        /// Nonzero canonical leading coefficient.
        leading: CertRat,
        /// Distinct linear factors with positive multiplicities matching `Conclusion::RootSet`.
        factors: Vec<RootFactor>,
    },
    /// Complete unique-solution witness for a square linear system `A * x = b` via `B * A = I`.
    LinearSystemQ {
        /// Explicit left-inverse matrix `B` in row-major order.
        inverse: Vec<Vec<CertRat>>,
    },
    /// Rational cancellation `N(x)/D(x) = R(x)` certified by `N(x) = D(x) * R(x)` with `D(x) != 0`.
    RationalCancelQ {
        /// Canonical ascending coefficients of nonzero denominator `D(x)`.
        denom_coeffs: Vec<CertRat>,
        /// Canonical ascending coefficients of simplified polynomial `R(x)`.
        quotient_coeffs: Vec<CertRat>,
    },
    /// Complete sign-chart witness `leading * prod_i (x - root_i)^m_i` for a split polynomial inequality.
    PolySignIntervalQ {
        /// Nonzero canonical leading coefficient.
        leading: CertRat,
        /// Strictly increasing rational roots with positive multiplicities.
        factors: Vec<RootFactor>,
    },
    /// Complete covering-partition witness for `A(p)*x + B(p) = 0` with simplified root `N(p)/D(p)`.
    ParametricLinearQ {
        /// Nonzero leading coefficient of `A(p)`.
        a_leading: CertRat,
        /// Strictly increasing rational roots of `A(p)` with positive multiplicities.
        a_factors: Vec<RootFactor>,
        /// Polynomial cofactor proving `D(p) * d_cofactor(p) = A(p)` (so `A(p) != 0 => D(p) != 0`).
        d_cofactor: Vec<CertRat>,
    },
    /// Univariate Euclidean polynomial division witness over `Q`: `A = B*Q + R`, `B != 0`, `deg(R) < deg(B)`.
    PolyDivQ {
        /// Canonical ascending coefficients of nonzero divisor `B(x)`.
        divisor_coeffs: Vec<CertRat>,
        /// Canonical ascending coefficients of quotient `Q(x)`.
        quotient_coeffs: Vec<CertRat>,
        /// Canonical ascending coefficients of remainder `R(x)` (`len < divisor_coeffs.len()`).
        remainder_coeffs: Vec<CertRat>,
    },
    /// Formal polynomial differentiation witness over `Q`.
    PolyDerivQ {
        /// Canonical ascending coefficients of the input polynomial `P(x)`.
        input_coeffs: Vec<CertRat>,
        /// Canonical ascending coefficients of the `order`-th derivative `P^(order)(x)`.
        deriv_coeffs: Vec<CertRat>,
    },
    /// Polynomial antiderivative and definite FTC witness over `Q`.
    PolyIntegralQ {
        /// Canonical ascending coefficients of the integrand `P(x)`.
        integrand_coeffs: Vec<CertRat>,
        /// Canonical ascending coefficients of an antiderivative `F(x)` with `F'(x) = P(x)`.
        antideriv_coeffs: Vec<CertRat>,
    },
    /// Rational eigenpair witness over `Q` certifying `v != 0` and `A * v = lambda * v`.
    MatrixEigenQ {
        /// Certified square matrix `A` in row-major order matching `claim.problem`.
        matrix: Vec<Vec<CertRat>>,
    },
    /// Infinite geometric series witness over `Q` certifying `|r| < 1` and `sum * (1 - r) = a`.
    GeoSeriesQ {
        /// Initial term `a` matching `claim.problem`.
        first_term: CertRat,
        /// Contractive common ratio `r` (`|r| < 1`) matching `claim.problem`.
        ratio: CertRat,
    },
    /// Exact Gaussian rational arithmetic replay witness over `Q(i)`.
    ComplexArithQ {
        /// Expected normalized value matching `Conclusion::ComplexValue`.
        value: CertComplex,
    },
    /// Exact combinatorics witness (`n!`, `C(n, k)`, `P(n, k)`).
    CombinatoricsQ {
        /// Canonical base-10 decimal result matching `Conclusion::CombValue`.
        decimal: String,
    },
    /// Bézout witness `(u, v)` certifying `u*a + v*b = g` for GCD/LCM, or modular inverse replay.
    NumberTheoryQ {
        /// Certified GCD `g` (used for `GcdValue` and `LcmValue`; `0` for `ModInverseValue`).
        gcd: u64,
        /// Bézout multiplier `u` for `a`.
        bezout_u: i64,
        /// Bézout multiplier `v` for `b`.
        bezout_v: i64,
    },
    /// Rational conic classification & centering witness over `Q`.
    ConicCheckQ {
        /// Certified coefficients matching `claim.problem`.
        coeffs: ConicCoeffs,
    },
    /// Exact matrix LU decomposition / nullspace witness over `Q`.
    MatrixDecompQ {
        /// Certified matrix `A` matching `claim.problem`.
        matrix: Vec<Vec<CertRat>>,
    },
    /// Constant-coefficient linear ODE polynomial solution witness over `Q[x]`.
    OdePolyQ {
        /// Certified solution polynomial coefficients matching `Conclusion::OdePolySolution`.
        solution_coeffs: Vec<CertRat>,
    },
    /// Taylor/Maclaurin polynomial expansion witness over `Q[x]`.
    TaylorPolyQ {
        /// Certified Taylor coefficients `[c_0, ..., c_n]` matching `Conclusion::TaylorCoeffs`.
        coeffs: Vec<CertRat>,
    },
    /// Exact rational vector algebra witness (`u . v` or 3D `u x v`).
    VectorAlgebraQ {
        /// Left operand vector `u` matching `claim.problem`.
        u: Vec<CertRat>,
        /// Right operand vector `v` matching `claim.problem`.
        v: Vec<CertRat>,
    },
    /// Polynomial Laplace transform witness over `Q[t]` (`b_k = c_k * k!`).
    LaplacePolyQ {
        /// Certified time-domain polynomial coefficients matching `claim.problem`.
        time_poly: Vec<CertRat>,
    },
    /// Multivariate polynomial gradient witness over `Q[x_1, ..., x_m]`.
    GradPartialQ {
        /// Certified partial-derivative polynomials matching `Conclusion::GradientPolys`.
        partials: Vec<Vec<crate::schema_types::MvTerm>>,
    },
    /// Bivariate implicit derivative witness over `Q[x, y]`.
    ImplicitDerivQ {
        /// Certified implicit slope matching `Conclusion::ImplicitSlope`.
        slope: CertRat,
    },
    /// Exact rational unit-circle trigonometric identity witness (`c^2 + s^2 = 1`).
    TrigCircleQ {
        /// Certified cosine value matching `Conclusion::TrigCirclePair`.
        cos_val: CertRat,
        /// Certified sine value matching `Conclusion::TrigCirclePair`.
        sin_val: CertRat,
    },
    /// Constant-coefficient linear ODE system polynomial witness over `Q[t]^n`.
    OdeSystemQ {
        /// Certified solution polynomials matching `Conclusion::OdeSystemPolySolution`.
        solution_polys: Vec<Vec<CertRat>>,
    },
    /// Finite polynomial sum telescoping witness `G(k)` satisfying `G(k+1) - G(k) = f(k)`.
    FiniteSumQ {
        /// Canonical ascending coefficients of discrete antiderivative `G(k)`.
        telescoping_poly: Vec<CertRat>,
    },
    /// Distinct rational solution tuples witness for a polynomial nonlinear system.
    NonlinearSystemQ {
        /// Certified distinct solution tuples matching `Conclusion::NonlinearTuples`.
        tuples: Vec<Vec<CertRat>>,
    },
    /// Signed-partition area witness (`F' = p`, partition nodes `a = z_0 < ... < z_r = b`, signs).
    PolyAreaSplitQ {
        /// Canonical antiderivative `F(x)` satisfying `F'(x) = p(x)`.
        antideriv: Vec<CertRat>,
        /// Strictly increasing partition nodes starting at `lower` and ending at `upper`.
        nodes: Vec<CertRat>,
        /// Sign choice (`true` = `+1`, `false` = `-1`) on each subinterval `[z_j, z_{j+1}]`.
        signs: Vec<bool>,
    },
    /// Elementary invertible row-operation witness certifying `apply(op, before) = after`.
    MatrixRowStepQ {
        /// Certified output matrix matching `Conclusion::MatrixRowTransformed`.
        after: Vec<Vec<CertRat>>,
    },
    /// Derivative-test witness certifying a polynomial local extremum or inflection point.
    FuncExtremaQ {
        /// Certified horizontal coordinate `x0` matching `Conclusion::FuncFeaturePoint`.
        x0: CertRat,
    },
    /// Exact rational-function limit witness (`(x - x0)^m` cancellation for finite limits, or infinity).
    RatLimitQ {
        /// Cancellation multiplicity `m` (`0` for infinity limits or non-indeterminate points).
        multiplicity: u32,
        /// Reduced numerator `N1(x)` (empty for infinity limits).
        reduced_num: Vec<CertRat>,
        /// Reduced denominator `D1(x)` (empty for infinity limits).
        reduced_den: Vec<CertRat>,
    },
    /// Bidirectional equation-step equivalence witness (`EqAddSub` / `EqScale`).
    EqStepQ {
        /// Elementary transformation applied to both sides.
        op_spec: crate::schema_types2::EqStepOpSpec,
    },
    /// Bidirectional inequality-step preservation witness (`InequalityPreserved`).
    IneqStepQ {
        /// Elementary transformation applied to both sides.
        op_spec: crate::schema_types2::IneqStepOpSpec,
    },
    /// Domain-filter partition witness (`DomainFilter`).
    DomainFilterQ {
        /// Admissible roots matching `Conclusion::DomainFilterResult`.
        kept: Vec<CertRat>,
        /// Rejected roots matching `Conclusion::DomainFilterResult`.
        discarded: Vec<CertRat>,
    },
    /// Polynomial identity/contradiction witness (`IdentityProof` / `NoSolutionProof`).
    PolyOutcomeQ {
        /// Certified outcome classification.
        kind: crate::schema_types2::PolyOutcomeKind,
    },
    /// Injective map application witness (`ApplyInjective`).
    InjectiveStepQ {
        /// Certified injective map over `Q`.
        map_spec: crate::schema_types2::InjectiveMapSpec,
    },
    /// Augmented linear-system row-operation witness (`SystemEquivStep`).
    LinearSysStepQ {
        /// Resulting matrix matching `Conclusion::LinearSysTransformed`.
        a_after: Vec<Vec<CertRat>>,
        /// Resulting RHS vector matching `Conclusion::LinearSysTransformed`.
        b_after: Vec<CertRat>,
    },
    /// Single symbolic differentiation step rule witness (`DerivStep`).
    DerivStepQ {
        /// Differentiation rule (`sum_rule`, `product_rule`, or `chain_rule`).
        kind: crate::schema_types2::DerivStepKind,
    },
    /// Integration-by-parts step witness `v` satisfying `v' = dv` (`IntegralStep`).
    IntegralIbpQ {
        /// Antiderivative factor `v(x)`.
        v: Vec<CertRat>,
    },
    /// u-Substitution back-substitution witness `(F, g)` (`AntiderivativeBackSubst`).
    IntegralUSubstQ {
        /// Outer antiderivative `F(u)`.
        outer_f: Vec<CertRat>,
        /// Inner substitution `g(x)`.
        inner_g: Vec<CertRat>,
    },
    /// FTC evaluation-bar witness `F(x)` (`FtcEvalBar`).
    FtcBarQ {
        /// Antiderivative polynomial `F(x)` with `F' = p`.
        antideriv: Vec<CertRat>,
    },
    /// Compositional ODE integrating-factor step witness `(mu, y)` (`OdeStep`).
    OdeStepQ {
        /// Nonzero integrating factor `mu(x)` satisfying `mu' = mu * p`.
        mu: Vec<CertRat>,
        /// Solution polynomial `y(x)` satisfying `(mu * y)' = mu * q`.
        y: Vec<CertRat>,
    },
    /// Forward-implication step witness (`ImplicationStep`, sound-only).
    ImplicationStepQ {
        /// Forward transformation (`square_both_sides` or `multiply_poly`).
        op_spec: crate::schema_types2::ImplicationOpSpec,
    },
    /// Unit-circle trigonometric equation witness (`TrigEquationProof`).
    TrigCosEqQ {
        /// Optional unit-circle witness `(c, s)`.
        point: Option<(CertRat, CertRat)>,
    },
    /// Unit-circle trigonometric inequality witness (`TrigInequalityProof`).
    TrigCosGeQ {
        /// Optional unit-circle witness `(c, s)`.
        point: Option<(CertRat, CertRat)>,
    },
    /// Polynomial L'Hopital `0/0` limit-step factoring witness `(Q, R)` (`LimitStep`).
    LimitStepQ {
        /// Numerator cofactor `Q(x)` satisfying `N(x) = (x - x0) * Q(x)`.
        q: Vec<CertRat>,
        /// Denominator cofactor `R(x)` satisfying `D(x) = (x - x0) * R(x)`.
        r: Vec<CertRat>,
    },
    /// Sound-only rational substitution witness (`Substitution`).
    SubstCheckQ {
        /// Checked candidate roots matching `Conclusion::SubstRootsVerified`.
        roots: Vec<CertRat>,
    },
    /// Substitution-only verification witness (sound-only; cannot discharge `Complete`).
    SubstitutionOnly {
        /// Substituted values checked against the predicate.
        checked_roots: Vec<CertRat>,
    },
    /// Partition witness for a parametric case split.
    CasePartition {
        /// Parameter symbols covered by the partition.
        covered_params: Vec<String>,
    },
    /// Cofactor + Bézout coprimality witness certifying polynomial GCD or LCM over `Q[x]`.
    PolyGcdLcmQ {
        /// Cofactor `A / G` (for GCD) or `L / A` (for LCM).
        cofactor_a: Vec<CertRat>,
        /// Cofactor `B / G` (for GCD) or `L / B` (for LCM).
        cofactor_b: Vec<CertRat>,
        /// Bézout multiplier `U` satisfying `U * cofactor_a + V * cofactor_b = 1`.
        bezout_u: Vec<CertRat>,
        /// Bézout multiplier `V` satisfying `U * cofactor_a + V * cofactor_b = 1`.
        bezout_v: Vec<CertRat>,
    },
    /// Canonical term-list witness certifying a symbolic-exponent identity over positive reals.
    SymExpIdentityQ {
        /// Nonzero canonical terms matching both normalized sides.
        terms: Vec<crate::sym_exp_q::CertSymExpTerm>,
    },
    /// Canonical degree witness certifying `deg(poly) = degree` over `Q[x]`.
    PolyDegQ {
        /// Leading nonzero coefficient at index `degree`.
        leading_coeff: CertRat,
    },
    /// Explicit Euclidean quotient witness certifying `A = B * Q + R` over `Q[x]`.
    PolyRemQ {
        /// Canonical ascending coefficients of quotient `Q`.
        quotient: Vec<CertRat>,
    },
    /// Guarded log/exp substitution cofactor & domain-filter witness (`v4.3.0`).
    LogExpSubstQ { witness: LogExpSubstWitness },
    /// Piecewise-abs breakpoint, piece, and sign-chart witness (`v4.3.0`).
    AbsPiecewiseQ { witness: AbsPiecewiseWitness },
    /// Interval-bounded trigonometric witness points and optional completeness factorization (`v4.3.0`).
    TrigIntervalQ { witness: TrigIntervalWitness },
    /// Global polynomial optimization SOS + attainment witness (`v4.3.0`).
    OptExtremumQ { witness: OptExtremumWitness },
    /// Piecewise-polynomial planar region area antiderivative witness (`v4.3.0`).
    PlanarAreaQ { witness: PlanarAreaWitness },
    /// Bounded integer Diophantine box enumeration witness (`v4.3.0`).
    DiophantineBoxQ { witness: DiophantineBoxWitness },
    /// Finite conditional integer sum replay witness (`v4.3.0`).
    CondSumQ { witness: CondSumWitness },
    /// Extended real ordering power-lift or disjoint-interval witness (`v4.3.0`).
    RealCompareQ { witness: RealCompareWitness },
    /// 1-parameter quadratic quantifier critical-point & cell-sample witness (`v4.3.0`).
    ParamQuantifierQ { witness: ParamQuantifierWitness },
}
