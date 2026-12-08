//! M1-M4 verification obligation vocabulary.

use super::m4_types::{MatrixCheckKind, OdeForm, SeriesCheckKind};
use super::types::MatrixStepKind;
use super::{Expr, InjectiveKind, SymbolId};

/// Direction of a single integration-by-substitution rewrite.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum IntegralSubst {
    /// Substitute `var := expr` (`u := g(x)`) inside the integral.
    Forward {
        /// Substitution variable.
        var: SymbolId,
        /// Substituted expression `g`.
        expr: Expr,
    },
    /// Reverse the forward substitution `u := g(x)`.
    Backward {
        /// Substitution variable.
        var: SymbolId,
        /// Substituted expression `g`.
        expr: Expr,
    },
}

/// Kind of a single symbolic limit transformation.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum LimitStepKind {
    /// Algebraic rewrite or removable-factor cancellation.
    Algebraic,
    /// L'Hôpital's rule on a `0/0` or `inf/inf` indeterminate form.
    LHopital,
    /// Change of variable inside the limit.
    Subst {
        /// Substitution variable.
        var: SymbolId,
        /// Substituted expression.
        expr: Expr,
    },
    /// Lifting a power limit through `exp(log(...))`.
    ExpLogLift,
}

/// One compositional step in an M4 multi-step ODE solution.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum OdeStepKind {
    /// Scale both sides by an optional nonzero factor.
    Algebraic {
        /// Scaling factor, `None` for an unscaled rewrite.
        scale: Option<Expr>,
    },
    /// Multiply both sides by an integrating factor.
    IntegratingFactor {
        /// Integrating factor `mu`.
        mu: Expr,
    },
    /// Separate variables by dividing by `divisor`.
    Separate {
        /// Divisor that must be nonzero.
        divisor: Expr,
    },
    /// Integrate both sides of a separated equation.
    IntegrateBothSides,
    /// Lift both sides through the exponential after logarithmic integration.
    ExpLift,
    /// Characteristic-polynomial homogeneous solution `y_h`.
    CharPolyHomogeneous {
        /// Homogeneous solution.
        y_h: Expr,
    },
    /// Superposition of a homogeneous and a particular solution.
    Superposition {
        /// Homogeneous solution.
        y_h: Expr,
        /// Particular solution.
        y_p: Expr,
    },
}

impl OdeStepKind {
    /// Stable protocol name of the step kind.
    #[must_use]
    pub fn as_str(&self) -> &'static str {
        match self {
            Self::Algebraic { .. } => "algebraic",
            Self::IntegratingFactor { .. } => "integrating_factor",
            Self::Separate { .. } => "separate",
            Self::IntegrateBothSides => "integrate_both_sides",
            Self::ExpLift => "exp_lift",
            Self::CharPolyHomogeneous { .. } => "char_poly_homogeneous",
            Self::Superposition { .. } => "superposition",
        }
    }
}

/// What `verify` must prove for a step.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum Obligation {
    // M1
    /// `before` and `after` are algebraically identical.
    ExprIdentity,
    /// Equality preserved by adding or subtracting the same term.
    EqAddSub,
    /// Equality preserved by scaling with a provably nonzero factor.
    EqScale {
        /// Scaling factor.
        factor: Expr,
    },
    /// Candidate roots satisfy the original equation.
    Substitution,
    /// Roots are complete for a polynomial of this degree.
    RootIsolation {
        /// Polynomial degree.
        degree: u8,
    },
    /// The equation provably has no solution.
    NoSolutionProof,
    /// The equation is an identity.
    IdentityProof,
    // M2
    /// Inequality direction is preserved by an optional scaling factor.
    InequalityPreserved {
        /// Scaling factor, `None` for an unscaled step.
        scale: Option<Expr>,
        /// Whether the comparison direction flips.
        flipped: bool,
    },
    /// Forward implication that must later be closed by a domain filter.
    ImplicationStep,
    /// Applying an injective function.
    ApplyInjective {
        /// Injective rewrite used.
        kind: InjectiveKind,
    },
    /// Domain filter certifies kept and discarded candidates.
    DomainFilter {
        /// Rejected candidates.
        discarded: Vec<Expr>,
    },
    /// Interval sign proof on critical points.
    IntervalSignProof,
    /// Complete parametric case split.
    ParametricCaseSplit,
    /// Row/substitution equivalence on a system.
    SystemEquivStep,
    /// System-solution residual and rank certificate.
    SystemSubstitution,
    /// Independent substitution of every nonlinear-system tuple.
    NonlinearSystemProof,
    // M3
    /// Independent differentiation proves `d/dx(before) == after`.
    DerivativeCheck,
    /// Independent differentiation proves `F'(x) == f(x)`.
    AntiderivativeCheck,
    /// Symbolic or directional-sequence limit check.
    LimitCheck,
    /// FTC plus continuity scan or quadrature check.
    DefiniteIntegralCheck,
    /// Partition at zeros and sum sub-integral magnitudes.
    AreaCheck,
    /// Independent trigonometric/hyperbolic identity across domain guards.
    TrigIdentity,
    /// Independent substitution audit of periodic trigonometric families.
    TrigEquationProof,
    /// Independent sample audit of periodic trigonometric intervals.
    TrigInequalityProof,
    /// A single symbolic differentiation transformation.
    DerivStep,
    /// Independent implicit-differentiation residual check.
    ImplicitDerivCheck,
    /// Componentwise gradient certificate.
    GradientCheck,
    /// Independent Taylor/Maclaurin coefficient check.
    TaylorCheck,
    /// A single symbolic integration step.
    IntegralStep {
        /// Substitution direction, `None` for linearity/IBP/partial fractions.
        subst: Option<IntegralSubst>,
    },
    /// Terminal antiderivative step substituting `u := g(x)` back into `F(u)`.
    AntiderivativeBackSubst {
        /// Substitution variable.
        var: SymbolId,
        /// Substituted expression.
        expr: Expr,
    },
    /// A single symbolic limit transformation.
    LimitStep {
        /// Transformation kind.
        kind: LimitStepKind,
    },
    /// Definite integral to evaluation bar (`∫_a^b f -> [F]_a^b`).
    FtcEvalBar,
    // M4
    /// Complex identity plus optional polar certificate.
    ComplexIdentity {
        /// Whether the polar/exponential certificate must also hold.
        check_polar: bool,
    },
    /// Exact combinatorics recomputation.
    CombinatoricsCheck,
    /// Matrix/vector certificate.
    MatrixCheck {
        /// Kind of matrix/vector check.
        kind: MatrixCheckKind,
    },
    /// Exact matrix row-transformation certificate.
    MatrixStep {
        /// Kind of matrix step.
        kind: MatrixStepKind,
    },
    /// Independent matrix decomposition certificate.
    MatrixDecompCheck {
        /// Decomposition family to verify.
        kind: super::DecompKind,
    },
    /// Series certificate.
    SeriesCheck {
        /// Kind of series check.
        kind: SeriesCheckKind,
    },
    /// Conic invariant and extraction certificate.
    ConicCheck,
    /// Function analysis certificate.
    FunctionAnalysisCheck,
    /// ODE solution certificate.
    OdeCheck {
        /// Solution form to verify.
        form: OdeForm,
    },
    /// Independent 2x2 linear ODE system certificate.
    OdeSystemCheck,
    /// Direct or inverse Laplace transform certificate.
    LaplaceCheck,
    /// One compositional ODE solution step.
    OdeStep {
        /// Dependent variable.
        dependent: SymbolId,
        /// Independent variable.
        independent: SymbolId,
        /// Step kind.
        kind: OdeStepKind,
    },
    /// Finite-sum rewrite certificate.
    SumStep,
    /// Exact integer number-theory recomputation.
    NumberTheoryCheck,
}
