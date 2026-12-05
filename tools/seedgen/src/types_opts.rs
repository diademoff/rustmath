//! Solver options, complexity metrics, and generated problem descriptors.

use math_core::ast::{AnalysisMode, MethodId};
use math_core::{Opts, SymbolId};
use serde::Serialize;

use crate::types::{Tier, Topic};

/// Solver options paired with a generated problem.
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash, Serialize)]
pub struct ProblemOpts {
    /// Explicit solve target variable (e.g., `"x"` for parametric problems).
    #[serde(skip_serializing_if = "Option::is_none")]
    pub target_var: Option<String>,
    /// Explicit linear-system unknowns (e.g., `["x", "y", "z"]`).
    #[serde(skip_serializing_if = "Option::is_none")]
    pub system_vars: Option<Vec<String>>,
    /// Geometric area-under-curve mode (`--area`).
    #[serde(default)]
    pub area_mode: bool,
    /// Higher-order derivative request (`--deriv-order`).
    #[serde(skip_serializing_if = "Option::is_none")]
    pub deriv_order: Option<u8>,
    /// Complex-arithmetic policy (`--complex`).
    #[serde(default, skip_serializing_if = "is_false")]
    pub allow_complex: bool,
    /// Dedicated M4 analysis pipeline (`--conic`, `--analyze`, `--polar`).
    #[serde(
        serialize_with = "ser_analysis_mode",
        skip_serializing_if = "Option::is_none"
    )]
    pub analysis_mode: Option<AnalysisMode>,
    /// Forced solving method as its canonical snake_case name (`--method`).
    #[serde(skip_serializing_if = "Option::is_none")]
    pub forced_method: Option<&'static str>,
}

fn is_false(value: &bool) -> bool {
    !*value
}

pub(crate) fn ser_analysis_mode<S: serde::Serializer>(
    mode: &Option<AnalysisMode>,
    ser: S,
) -> Result<S::Ok, S::Error> {
    match *mode {
        Some(AnalysisMode::ConicSection) => ser.serialize_some("conic_section"),
        Some(AnalysisMode::FunctionProperties) => ser.serialize_some("function_properties"),
        Some(AnalysisMode::ComplexPolar) => ser.serialize_some("complex_polar"),
        Some(_) | None => ser.serialize_none(),
    }
}

impl ProblemOpts {
    /// Converts into `math_core::Opts`.
    #[must_use]
    pub fn to_core_opts(&self) -> Opts {
        let mut opts = Opts::new();
        if let Some(var) = &self.target_var {
            opts = opts.with_target_var(SymbolId::new(var.as_str()));
        }
        if let Some(vars) = &self.system_vars {
            let syms = vars.iter().map(|v| SymbolId::new(v.as_str())).collect();
            opts = opts.with_system_vars(syms);
        }
        if self.area_mode {
            opts = opts.with_area_mode(true);
        }
        if let Some(order) = self.deriv_order {
            opts = opts.with_deriv_order(order);
        }
        if self.allow_complex {
            opts = opts.with_allow_complex(true);
        }
        if let Some(mode) = self.analysis_mode {
            opts = opts.with_analysis_mode(mode);
        }
        if let Some(name) = self.forced_method
            && let Some(method) = MethodId::from_str_name(name)
        {
            opts = opts.with_method(method);
        }
        opts
    }

    /// True when no non-default options are set.
    #[must_use]
    pub fn is_default(&self) -> bool {
        self.target_var.is_none()
            && self.system_vars.is_none()
            && !self.area_mode
            && self.deriv_order.is_none()
            && !self.allow_complex
            && self.analysis_mode.is_none()
            && self.forced_method.is_none()
    }
}

/// Post-solve structural and latency metrics for one inspected problem.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize)]
pub struct MeasuredComplexity {
    /// Total canonical `Expr` IR node count of the parsed problem.
    pub expr_nodes: usize,
    /// Primary solution step count.
    pub step_count: usize,
    /// Distinct `RuleId` values fired across primary, branches, and alternatives.
    pub distinct_rules: usize,
    /// Parse + convert + solve wall-clock duration in microseconds.
    pub elapsed_us: u64,
}

/// Fully constructed deterministic math problem with immutable family coordinates.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct GeneratedProblem {
    /// Explicit ladder routing version (`LADDER_VERSION`).
    pub ladder_version: u32,
    /// Global ladder seed when routed via `generate(seed)`.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub seed: Option<u64>,
    /// Power-of-10 difficulty tier.
    pub tier: Tier,
    /// Monotonic difficulty score (`0..=100`).
    pub difficulty_score: u8,
    /// High-level topic family.
    pub topic: Topic,
    /// Permanently immutable family identifier.
    pub family_id: &'static str,
    /// Permanently immutable local seed inside `family_id`.
    pub local_seed: u64,
    /// Monotonic integer difficulty scaling in basis points (`0..=10_000`).
    pub scale_bps: u32,
    /// Active single-variable axis, when applicable.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub var: Option<&'static str>,
    /// Stable snake_case label of the per-instance `ExpectedOutcome`.
    pub expected: &'static str,
    /// Keyboard-protocol input string accepted by `math_core::parse_protocol`.
    pub protocol: String,
    /// Additional solver options required by this problem.
    pub opts: ProblemOpts,
    /// Optional tag for intentional edge cases (`no-solution`, `diverges`, etc.).
    #[serde(skip_serializing_if = "Option::is_none")]
    pub notes: Option<&'static str>,
}
