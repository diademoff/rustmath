//! Solver options and domain constraints.

use std::collections::BTreeSet;

use super::{AnalysisMode, Expr, MethodId, SymbolId};

/// Options passed to `solve`.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub struct Opts {
    target_var: Option<SymbolId>,
    system_vars: Option<Vec<SymbolId>>,
    method: Option<MethodId>,
    max_steps: usize,
    allow_complex: bool,
    area_mode: bool,
    deriv_order: Option<u8>,
    analysis_mode: Option<AnalysisMode>,
    preview_only: bool,
}

impl Opts {
    /// Default per-method step budget.
    pub const DEFAULT_MAX_STEPS: usize = 128;

    /// Builds options with the M1 defaults.
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    /// Sets the target variable.
    #[must_use]
    pub fn with_target_var(mut self, target: SymbolId) -> Self {
        self.target_var = Some(target);
        self
    }

    /// Sets the explicit unknowns of a linear system.
    #[must_use]
    pub fn with_system_vars(mut self, vars: Vec<SymbolId>) -> Self {
        self.system_vars = Some(vars);
        self
    }

    /// Forces a solving method.
    #[must_use]
    pub fn with_method(mut self, method: MethodId) -> Self {
        self.method = Some(method);
        self
    }

    /// Sets the per-method step budget.
    #[must_use]
    pub fn with_max_steps(mut self, max_steps: usize) -> Self {
        self.max_steps = max_steps;
        self
    }

    /// Sets the complex-root policy.
    #[must_use]
    pub fn with_allow_complex(mut self, allow_complex: bool) -> Self {
        self.allow_complex = allow_complex;
        self
    }

    /// Enables geometric area-under-curve mode.
    #[must_use]
    pub fn with_area_mode(mut self, area_mode: bool) -> Self {
        self.area_mode = area_mode;
        self
    }

    /// Requests the `n`-th derivative of a plain expression.
    #[must_use]
    pub fn with_deriv_order(mut self, deriv_order: u8) -> Self {
        self.deriv_order = Some(deriv_order);
        self
    }

    /// Selects a dedicated M4 analysis pipeline.
    #[must_use]
    pub fn with_analysis_mode(mut self, analysis_mode: AnalysisMode) -> Self {
        self.analysis_mode = Some(analysis_mode);
        self
    }

    /// Requests a fast primary-only preview.
    #[must_use]
    pub fn with_preview_only(mut self, preview_only: bool) -> Self {
        self.preview_only = preview_only;
        self
    }

    /// Returns the target variable, if set.
    #[must_use]
    pub fn target_var(&self) -> Option<&SymbolId> {
        self.target_var.as_ref()
    }

    /// Returns the explicit system unknowns, if set.
    #[must_use]
    pub fn system_vars(&self) -> Option<&[SymbolId]> {
        self.system_vars.as_deref()
    }

    /// Returns the forced method, if set.
    #[must_use]
    pub fn method(&self) -> Option<MethodId> {
        self.method
    }

    /// Returns the per-method step budget.
    #[must_use]
    pub fn max_steps(&self) -> usize {
        self.max_steps
    }

    /// Returns the complex-root policy.
    #[must_use]
    pub fn allow_complex(&self) -> bool {
        self.allow_complex
    }

    /// Returns true when area-under-curve mode is enabled.
    #[must_use]
    pub fn area_mode(&self) -> bool {
        self.area_mode
    }

    /// Returns the requested derivative order, if any.
    #[must_use]
    pub fn deriv_order(&self) -> Option<u8> {
        self.deriv_order
    }

    /// Returns the selected M4 analysis mode, if any.
    #[must_use]
    pub fn analysis_mode(&self) -> Option<AnalysisMode> {
        self.analysis_mode
    }

    /// Returns true when a fast primary-only preview was requested.
    #[must_use]
    pub fn preview_only(&self) -> bool {
        self.preview_only
    }
}

impl Default for Opts {
    fn default() -> Self {
        Self {
            target_var: None,
            system_vars: None,
            method: None,
            max_steps: Self::DEFAULT_MAX_STEPS,
            allow_complex: false,
            area_mode: false,
            deriv_order: None,
            analysis_mode: None,
            preview_only: false,
        }
    }
}

/// Set of values an answer ranges over.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[non_exhaustive]
pub enum BaseSet {
    /// Real numbers (M1 default).
    #[default]
    Real,
    /// Complex numbers (M4+).
    Complex,
    /// Integers.
    Integer,
}

/// A side condition that must hold for a solution.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
#[non_exhaustive]
pub enum Constraint {
    /// The expression must not be zero.
    NonZero(Expr),
    /// The expression must be non-negative.
    NonNegative(Expr),
    /// The expression must be positive.
    Positive(Expr),
    /// The expression must be negative (M2).
    Negative(Expr),
    /// The expression must be zero (M2).
    Zero(Expr),
}

impl Constraint {
    /// Builds `expr != 0`.
    #[must_use]
    pub fn non_zero(expr: Expr) -> Self {
        Self::NonZero(expr)
    }

    /// Builds `expr >= 0`.
    #[must_use]
    pub fn non_negative(expr: Expr) -> Self {
        Self::NonNegative(expr)
    }

    /// Builds `expr > 0`.
    #[must_use]
    pub fn positive(expr: Expr) -> Self {
        Self::Positive(expr)
    }

    /// Builds `expr < 0`.
    #[must_use]
    pub fn negative(expr: Expr) -> Self {
        Self::Negative(expr)
    }

    /// Builds `expr = 0`.
    #[must_use]
    pub fn zero(expr: Expr) -> Self {
        Self::Zero(expr)
    }
}

/// Active value set plus its accumulated side conditions.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
#[non_exhaustive]
pub struct Domain {
    /// Accumulated side conditions, kept sorted.
    pub constraints: BTreeSet<Constraint>,
    /// Underlying value set.
    pub base_set: BaseSet,
}

impl Domain {
    /// Builds the real domain with no constraints.
    #[must_use]
    pub fn real() -> Self {
        Self::default()
    }

    /// Adds a side condition.
    pub fn insert(&mut self, constraint: Constraint) {
        self.constraints.insert(constraint);
    }
}

impl Default for Domain {
    fn default() -> Self {
        Self {
            constraints: BTreeSet::new(),
            base_set: BaseSet::Real,
        }
    }
}
