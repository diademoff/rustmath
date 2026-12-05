//! Planted ground truth and expected outcomes shared by family builders and the oracle.
//!
//! Builders derive every value here from their integer generator parameters before the
//! protocol string is formatted; nothing in this module is part of the routing digest.

use std::collections::BTreeMap;

use math_core::ast::{DivergenceKind, Expr};

use crate::types::ProblemOpts;

/// Expected answer shape for a solved case.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AnswerKind {
    /// `Answer::Expr`.
    Expr,
    /// `Answer::RootSet`.
    RootSet,
    /// `Answer::IntervalSet`.
    IntervalSet,
    /// `Answer::SystemSolution`.
    SystemSolution,
    /// `Answer::Conditional`.
    Conditional,
    /// `Answer::Antiderivative`.
    Antiderivative,
}

/// Per-instance expected outcome; values live in [`PlantedTruth`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ExpectedOutcome {
    /// Solved with the given answer shape.
    Solved(AnswerKind),
    /// `Answer::NoSolution`.
    NoSolution,
    /// `Answer::Identity`.
    Identity,
    /// `Answer::Diverges` with this exact kind.
    Diverges(DivergenceKind),
    /// `Unsupported::OutOfScope` or `Unsupported::NeedsAssumption`.
    OutOfScope,
    /// Reserved slot; the solver is never invoked.
    Pending,
}

impl ExpectedOutcome {
    /// Stable snake_case label for JSON output.
    #[must_use]
    pub fn slug(self) -> &'static str {
        match self {
            Self::Solved(kind) => match kind {
                AnswerKind::Expr => "solved_expr",
                AnswerKind::RootSet => "solved_root_set",
                AnswerKind::IntervalSet => "solved_interval_set",
                AnswerKind::SystemSolution => "solved_system_solution",
                AnswerKind::Conditional => "solved_conditional",
                AnswerKind::Antiderivative => "solved_antiderivative",
            },
            Self::NoSolution => "no_solution",
            Self::Identity => "identity",
            Self::Diverges(DivergenceKind::PosInfinity) => "diverges_pos_infinity",
            Self::Diverges(DivergenceKind::NegInfinity) => "diverges_neg_infinity",
            Self::Diverges(DivergenceKind::DoesNotExist) => "diverges_does_not_exist",
            Self::Diverges(_) => "diverges_other",
            Self::OutOfScope => "out_of_scope",
            Self::Pending => "pending",
        }
    }
}

/// Planted real root; `multiplicity: None` skips the multiplicity check.
#[derive(Clone, Debug, PartialEq)]
pub struct PlantedRoot {
    /// Root value.
    pub value: f64,
    /// Expected multiplicity, when checked.
    pub multiplicity: Option<u8>,
}

/// Planted linear equation `sum(coeff * var) = rhs` with integer coefficients.
#[derive(Clone, Debug, PartialEq)]
pub struct PlantedLinEq {
    /// `(variable, coefficient)` pairs.
    pub coeffs: Vec<(&'static str, i64)>,
    /// Right-hand side.
    pub rhs: i64,
}

/// One parametric probe: at `param = param_value` exactly one branch must hold.
#[derive(Clone, Debug, PartialEq)]
pub struct ParamCase {
    /// Parameter value selecting the branch.
    pub param_value: f64,
    /// Expected outcome of the selected branch.
    pub expected: ExpectedOutcome,
    /// Planted truth of the selected branch; never `Parametric`.
    pub truth: Box<PlantedTruth>,
}

/// Default finite-difference points (six positive, two negative).
pub const FD_POINTS_DEFAULT: &[f64] = &[0.37, 0.83, 1.29, 1.71, 2.13, 2.57, -0.61, -1.43];

/// Finite-difference points inside `(-1, 1)` for unit-interval domains.
pub const FD_POINTS_UNIT: &[f64] = &[-0.83, -0.61, -0.37, -0.13, 0.17, 0.41, 0.66, 0.89];

/// Independent ground truth planted by a builder.
#[derive(Clone, Debug, PartialEq)]
pub enum PlantedTruth {
    /// Only the [`ExpectedOutcome`] structure is checked.
    StructuralOnly,
    /// `Answer::Expr` evaluates to this value.
    ExactValue(f64),
    /// Real roots in ascending order; empty is accepted with `NoSolution`.
    Roots(Vec<PlantedRoot>),
    /// `(var value, expected answer value)` probes of `Answer::Expr`.
    ExprEquivProbes(Vec<(f64, f64)>),
    /// `Answer::Expr` is the first derivative of `body`.
    DerivFiniteDiff1 {
        /// Differentiated function in the case variable.
        body: Expr,
        /// Candidate evaluation points.
        points: Vec<f64>,
    },
    /// `Answer::Antiderivative` differentiates back to `integrand`.
    AntiderivFiniteDiff {
        /// Integrand in the case variable.
        integrand: Expr,
        /// Candidate evaluation points.
        points: Vec<f64>,
    },
    /// Inequality solution-set membership.
    Inequality {
        /// Interior `(x, expected membership)` probes.
        probes: Vec<(f64, bool)>,
        /// Every root, pole and domain boundary with its expected membership.
        boundaries: Vec<(f64, bool)>,
    },
    /// Unique system solution values.
    SystemValues(BTreeMap<&'static str, f64>),
    /// Underdetermined system: free-variable count and the planted equations.
    SystemUnderdetermined {
        /// Expected number of free variables.
        free_count: usize,
        /// Equations every assignment must satisfy.
        equations: Vec<PlantedLinEq>,
    },
    /// Parametric case probes.
    Parametric {
        /// Parameter symbol.
        param: &'static str,
        /// Probes hitting distinct branches.
        cases: Vec<ParamCase>,
    },
}

impl PlantedTruth {
    /// Returns why this plant is vacuous or malformed for `expected`, or `None` when sound.
    #[must_use]
    pub fn shape_error(&self, expected: ExpectedOutcome) -> Option<&'static str> {
        let solved = matches!(expected, ExpectedOutcome::Solved(_));
        match self {
            Self::StructuralOnly if solved => Some("solved case without planted values"),
            Self::Roots(roots) if roots.windows(2).any(|w| w[0].value > w[1].value) => {
                Some("planted roots not ascending")
            }
            Self::Roots(roots) if roots.is_empty() && solved => {
                Some("solved root set with no roots")
            }
            Self::ExprEquivProbes(probes) if probes.is_empty() => Some("no probes"),
            Self::DerivFiniteDiff1 { points, .. } | Self::AntiderivFiniteDiff { points, .. }
                if points.is_empty() =>
            {
                Some("no finite-difference points")
            }
            Self::Inequality { probes, .. } if probes.is_empty() => Some("no inequality probes"),
            Self::SystemValues(values) if values.is_empty() => Some("no system values"),
            Self::SystemUnderdetermined {
                free_count,
                equations,
            } if *free_count == 0 || equations.is_empty() => Some("vacuous underdetermined plant"),
            Self::Parametric { cases, .. } if cases.is_empty() => Some("no parametric cases"),
            Self::Parametric { cases, .. } => cases.iter().find_map(|c| match *c.truth {
                Self::Parametric { .. } => Some("nested parametric truth"),
                ref inner => inner.shape_error(c.expected),
            }),
            _ => None,
        }
    }
}

/// Fully built case: protocol, solver options, expected outcome and planted truth.
#[derive(Clone, Debug, PartialEq)]
pub struct BuiltCase {
    /// Keyboard-protocol input.
    pub protocol: String,
    /// Solver options.
    pub opts: ProblemOpts,
    /// Expected outcome structure.
    pub expected: ExpectedOutcome,
    /// Planted ground truth.
    pub truth: PlantedTruth,
    /// Case variable for single-variable families; drives evaluation and leak checks.
    pub var: Option<&'static str>,
    /// Optional edge-case note.
    pub notes: Option<&'static str>,
}
