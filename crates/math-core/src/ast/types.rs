//! Solver output, obligation and unsupported-result types.

use std::collections::BTreeMap;

use super::{
    BaseSet, ComplexForm, ConditionalBranch, ConicProperties, Domain, EigenResult, Expr,
    FunctionAnalysis, Interval, MethodId, OdeSolution, ParseError, RuleId, SeriesConvergence, Step,
    SymbolId, VerifyFailure,
};

pub use super::obligation::{IntegralSubst, LimitStepKind, Obligation};

/// How strongly a result was established.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
#[non_exhaustive]
pub enum Confidence {
    /// Symbolically verified on the active domain.
    Proved,
    /// Checked numerically only; never reported as `Proved`.
    Numeric,
}

impl Confidence {
    /// Returns [`Confidence::Proved`].
    #[must_use]
    pub fn proved() -> Self {
        Self::Proved
    }

    /// Returns [`Confidence::Numeric`].
    #[must_use]
    pub fn numeric() -> Self {
        Self::Numeric
    }

    /// Combines two confidences, keeping the weaker one.
    #[must_use]
    pub fn combine(self, other: Self) -> Self {
        match (self, other) {
            (Self::Proved, Self::Proved) => Self::Proved,
            _ => Self::Numeric,
        }
    }
}

/// Whether the emitted roots are provably complete.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum Completeness {
    /// No root was lost or fabricated.
    Complete,
    /// Every emitted root is verified, completeness unproved.
    SoundOnly,
}

/// A root together with its multiplicity.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub struct Root {
    /// Root expression.
    pub expr: Expr,
    /// Multiplicity, at least one.
    pub multiplicity: u8,
}

/// One branch `base + period * param` of a periodic solution family.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub struct PeriodicFamily {
    /// Principal angle expression.
    pub base: Expr,
    /// Positive period expression.
    pub period: Expr,
    /// Integer parameter symbol, for example `k`.
    pub param: SymbolId,
}

/// One open or closed interval shifted by an integer period.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub struct PeriodicInterval {
    /// Left endpoint expression.
    pub lower: Expr,
    /// Right endpoint expression.
    pub upper: Expr,
    /// Whether the left endpoint belongs to the set.
    pub lower_closed: bool,
    /// Whether the right endpoint belongs to the set.
    pub upper_closed: bool,
    /// Positive period of the interval family.
    pub period: Expr,
    /// Integer parameter symbol, for example `k`.
    pub param: SymbolId,
}

/// How a divergent limit or integral fails to converge.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[non_exhaustive]
pub enum DivergenceKind {
    /// Diverges to positive infinity.
    PosInfinity,
    /// Diverges to negative infinity.
    NegInfinity,
    /// The limit does not exist.
    DoesNotExist,
}

/// Final answer shape.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum Answer {
    // M1
    /// Single expression answer.
    Expr(Expr),
    /// Root set with a completeness claim.
    RootSet {
        /// Emitted roots in deterministic order.
        roots: Vec<Root>,
        /// Completeness claim.
        completeness: Completeness,
    },
    /// Proven to have no solution in the base set.
    NoSolution {
        /// Base set used for the proof.
        base_set: BaseSet,
    },
    /// Equation that holds for every value in the domain.
    Identity(Domain),
    /// Periodic trigonometric solution family.
    PeriodicSet {
        /// Solved variable.
        var: SymbolId,
        /// Non-empty solution families.
        families: Vec<PeriodicFamily>,
        /// Completeness claim.
        completeness: Completeness,
    },
    // M2
    /// Solution set of an inequality.
    IntervalSet {
        /// Target variable.
        var: SymbolId,
        /// Non-empty, sorted and coalesced intervals.
        intervals: Vec<Interval>,
    },
    /// Periodic trigonometric inequality solution set.
    PeriodicIntervalSet {
        /// Target variable.
        var: SymbolId,
        /// Non-empty interval families.
        intervals: Vec<PeriodicInterval>,
    },
    /// Solution of a linear system.
    SystemSolution {
        /// Pivot assignments.
        assignments: BTreeMap<SymbolId, Expr>,
        /// Free variables in canonical order.
        free_vars: Vec<SymbolId>,
        /// Completeness claim.
        completeness: Completeness,
    },
    /// Multi-solution nonlinear system answer.
    SolutionTuples {
        /// Ordered unknowns every tuple binds.
        vars: Vec<SymbolId>,
        /// Non-empty tuples sorted deterministically by their values.
        tuples: Vec<BTreeMap<SymbolId, Expr>>,
        /// Completeness claim.
        completeness: Completeness,
    },
    /// Parametric case split.
    Conditional {
        /// Flat mutually exclusive branches.
        branches: Vec<ConditionalBranch>,
    },
    // M3
    /// Principal antiderivative without the integration constant.
    Antiderivative {
        /// Antiderivative expression.
        expr: Expr,
        /// Integration variable.
        var: SymbolId,
        /// Integration constant symbol.
        constant: SymbolId,
    },
    /// A divergent limit or integral.
    Diverges {
        /// Kind of divergence.
        kind: DivergenceKind,
    },
    // M4
    /// Complex rectangular/polar/exponential form.
    Complex(ComplexForm),
    /// Series convergence result.
    Series(SeriesConvergence),
    /// Matrix eigenpairs.
    Eigen(EigenResult),
    /// Conic properties.
    Conic(ConicProperties),
    /// Function analysis.
    FunctionAnalysis(FunctionAnalysis),
    /// ODE solution.
    Ode(OdeSolution),
}

/// Exact matrix transformation certified by an `Obligation::MatrixStep`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[non_exhaustive]
pub enum MatrixStepKind {
    /// `A` becomes the augmented matrix `[A | I]`.
    AugmentIdentity,
    /// A linear system becomes its augmented matrix `[A | b]`.
    AugmentSystem,
    /// Two matrices are row-equivalent.
    RowOp,
    /// An augmented matrix `[A | b]` becomes the equivalent system.
    ExtractSystem,
}

/// A complete alternative method result.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub struct AlternativeSolution {
    /// Method used.
    pub method: MethodId,
    /// Explicit unknowns (empty for expressions, one for equations, k for systems).
    pub target_vars: Vec<SymbolId>,
    /// Verified steps.
    pub steps: Vec<Step>,
    /// Final answer.
    pub answer: Answer,
    /// Active domain.
    pub domain: Domain,
    /// Verification confidence.
    pub confidence: Confidence,
}

/// A complete solution returned by `solve`.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub struct Solution {
    /// Original problem expression.
    pub problem: Expr,
    /// Primary method.
    pub method: MethodId,
    /// Explicit unknowns so `verify(&Solution)` is self-contained.
    pub target_vars: Vec<SymbolId>,
    /// Verified steps of the primary method.
    pub steps: Vec<Step>,
    /// Final answer.
    pub answer: Answer,
    /// Additional verified methods.
    pub alternatives: Vec<AlternativeSolution>,
    /// Active domain.
    pub domain: Domain,
    /// Verification confidence.
    pub confidence: Confidence,
    /// Number of methods that could produce an alternative result.
    pub alternative_eligible_count: u32,
}

/// Structured out-of-scope or budget failure.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum Unsupported {
    /// The construct belongs to a later milestone.
    OutOfScope(&'static str),
    /// Additional assumptions are required.
    NeedsAssumption {
        /// Why the solver cannot proceed.
        reason: &'static str,
        /// Symbols that need assumptions.
        symbols: Vec<SymbolId>,
    },
    /// The step budget was exhausted.
    StepLimitExceeded {
        /// Method that ran out of budget.
        method: MethodId,
        /// Configured limit.
        limit: usize,
    },
    /// Verification rejected the result.
    VerificationFailed {
        /// Rule whose step failed.
        rule: RuleId,
        /// Verification failure.
        failure: VerifyFailure,
    },
    /// The input could not be parsed or converted.
    ParseFailure(ParseError),
}
