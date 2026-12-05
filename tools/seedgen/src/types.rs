//! Core metadata types for `seedgen`: tiers, topics, options, and problem descriptors.

use math_core::{Opts, SymbolId};
use serde::Serialize;

/// Primary ladder upper bound (`i32::MAX`).
pub const LADDER_MAX: u64 = i32::MAX as u64;

/// Logarithmic (power-of-10) difficulty tier.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
pub enum Tier {
    /// `0..=99` (1-2 digits): M1 arithmetic and fractions.
    T0,
    /// `100..=999` (3 digits): M1 linear equations.
    T1,
    /// `1_000..=9_999` (4 digits): M1 quadratic equations.
    T2,
    /// `10_000..=99_999` (5 digits): M2 polynomials and algebra equations.
    T3,
    /// `100_000..=999_999` (6 digits): M2 inequalities, parametric, systems.
    T4,
    /// `1_000_000..=9_999_999` (7 digits): M3 trig, derivatives, limits.
    T5,
    /// `10_000_000..=99_999_999` (8 digits): M3 integrals and area.
    T6,
    /// `100_000_000..=999_999_999` (9 digits): M4 placeholder (`M4Pending`).
    T7,
    /// `1_000_000_000..`: high-complexity stress compositions.
    T8,
}

impl Tier {
    /// All nine power-of-10 tiers in ascending order.
    pub const ALL: [Self; 9] = [
        Self::T0,
        Self::T1,
        Self::T2,
        Self::T3,
        Self::T4,
        Self::T5,
        Self::T6,
        Self::T7,
        Self::T8,
    ];

    /// Routes any `seed` into its power-of-10 tier.
    #[must_use]
    pub const fn from_seed(seed: u64) -> Self {
        match seed {
            0..=99 => Self::T0,
            100..=999 => Self::T1,
            1_000..=9_999 => Self::T2,
            10_000..=99_999 => Self::T3,
            100_000..=999_999 => Self::T4,
            1_000_000..=9_999_999 => Self::T5,
            10_000_000..=99_999_999 => Self::T6,
            100_000_000..=999_999_999 => Self::T7,
            _ => Self::T8,
        }
    }

    /// Parses a tier name like `T0`..`T8` (case-insensitive).
    #[must_use]
    pub fn from_name(name: &str) -> Option<Self> {
        match name.trim().to_ascii_uppercase().as_str() {
            "T0" => Some(Self::T0),
            "T1" => Some(Self::T1),
            "T2" => Some(Self::T2),
            "T3" => Some(Self::T3),
            "T4" => Some(Self::T4),
            "T5" => Some(Self::T5),
            "T6" => Some(Self::T6),
            "T7" => Some(Self::T7),
            "T8" => Some(Self::T8),
            _ => None,
        }
    }

    /// Short tier label (`"T0"`..`"T8"`).
    #[must_use]
    pub const fn code(self) -> &'static str {
        match self {
            Self::T0 => "T0",
            Self::T1 => "T1",
            Self::T2 => "T2",
            Self::T3 => "T3",
            Self::T4 => "T4",
            Self::T5 => "T5",
            Self::T6 => "T6",
            Self::T7 => "T7",
            Self::T8 => "T8",
        }
    }

    /// Inclusive `[start, sample_end]` bounds for this decade tier.
    #[must_use]
    pub const fn bounds(self) -> (u64, u64) {
        match self {
            Self::T0 => (0, 99),
            Self::T1 => (100, 999),
            Self::T2 => (1_000, 9_999),
            Self::T3 => (10_000, 99_999),
            Self::T4 => (100_000, 999_999),
            Self::T5 => (1_000_000, 9_999_999),
            Self::T6 => (10_000_000, 99_999_999),
            Self::T7 => (100_000_000, 999_999_999),
            Self::T8 => (1_000_000_000, LADDER_MAX),
        }
    }

    /// Inclusive start seed of this decade tier.
    #[must_use]
    pub const fn start(self) -> u64 {
        self.bounds().0
    }

    /// Inclusive upper seed used for `--random` and primary ladder scaling.
    #[must_use]
    pub const fn sample_end(self) -> u64 {
        self.bounds().1
    }

    /// Active solvable tiers (excludes `T7` placeholder until M4 lands).
    #[must_use]
    pub const fn active_tiers() -> &'static [Self] {
        &[
            Self::T0,
            Self::T1,
            Self::T2,
            Self::T3,
            Self::T4,
            Self::T5,
            Self::T6,
            Self::T8,
        ]
    }

    /// Smooth normalized progress `p` in `[0.0, 1.0]` inside the tier.
    #[must_use]
    pub fn progress(self, seed: u64) -> f64 {
        let start = self.start();
        let end = self.sample_end();
        if seed <= start {
            return 0.0;
        }
        if seed >= end {
            return 1.0;
        }
        ((seed - start) as f64 / (end - start) as f64).clamp(0.0, 1.0)
    }

    /// Contiguous `[low, high]` difficulty-score band (`0..=100`).
    #[must_use]
    pub(crate) const fn score_band(self) -> (u8, u8) {
        match self {
            Self::T0 => (0, 10),
            Self::T1 => (11, 21),
            Self::T2 => (22, 32),
            Self::T3 => (33, 45),
            Self::T4 => (46, 58),
            Self::T5 => (59, 71),
            Self::T6 => (72, 84),
            Self::T7 => (85, 90),
            Self::T8 => (91, 100),
        }
    }
}

/// Mathematical topic family emitted by `seedgen`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
pub enum Topic {
    Arithmetic,
    Linear,
    Quadratic,
    Polynomials,
    AlgebraEquations,
    Inequalities,
    Parametric,
    Systems,
    Trigonometry,
    Derivatives,
    Limits,
    Integrals,
    Area,
    M4Pending,
    Stress,
}

impl Topic {
    /// Parses a topic CLI name or short alias (case-insensitive).
    #[must_use]
    pub fn from_name(name: &str) -> Option<Self> {
        match name.trim().to_ascii_lowercase().as_str() {
            "arithmetic" | "arith" => Some(Self::Arithmetic),
            "linear" | "lin" => Some(Self::Linear),
            "quadratic" | "quad" => Some(Self::Quadratic),
            "polynomials" | "poly" => Some(Self::Polynomials),
            "algebra_equations" | "algebra" | "equations" | "eq" => Some(Self::AlgebraEquations),
            "inequalities" | "ineq" => Some(Self::Inequalities),
            "parametric" | "param" => Some(Self::Parametric),
            "systems" | "sys" => Some(Self::Systems),
            "trigonometry" | "trig" => Some(Self::Trigonometry),
            "derivatives" | "deriv" => Some(Self::Derivatives),
            "limits" | "lim" => Some(Self::Limits),
            "integrals" | "integral" | "int" => Some(Self::Integrals),
            "area" => Some(Self::Area),
            "m4_pending" | "m4" | "m4-pending" => Some(Self::M4Pending),
            "stress" => Some(Self::Stress),
            _ => None,
        }
    }

    /// Inclusive canonical seed range `[lo, hi]` owned by this topic.
    #[must_use]
    pub const fn tier_seed_range(self) -> (u64, u64) {
        match self {
            Self::Arithmetic => (0, 99),
            Self::Linear => (100, 999),
            Self::Quadratic => (1_000, 9_999),
            Self::Polynomials => (10_000, 51_399),
            Self::AlgebraEquations => (51_400, 99_999),
            Self::Inequalities => (100_000, 675_999),
            Self::Parametric => (676_000, 801_999),
            Self::Systems => (802_000, 999_999),
            Self::Trigonometry => (1_000_000, 2_979_999),
            Self::Derivatives => (2_980_000, 6_759_999),
            Self::Limits => (6_760_000, 9_999_999),
            Self::Integrals => (10_000_000, 87_399_999),
            Self::Area => (87_400_000, 99_999_999),
            Self::M4Pending => (100_000_000, 999_999_999),
            Self::Stress => (1_000_000_000, LADDER_MAX),
        }
    }

    /// Canonical lowercase topic slug.
    #[must_use]
    pub const fn slug(self) -> &'static str {
        match self {
            Self::Arithmetic => "arithmetic",
            Self::Linear => "linear",
            Self::Quadratic => "quadratic",
            Self::Polynomials => "polynomials",
            Self::AlgebraEquations => "algebra_equations",
            Self::Inequalities => "inequalities",
            Self::Parametric => "parametric",
            Self::Systems => "systems",
            Self::Trigonometry => "trigonometry",
            Self::Derivatives => "derivatives",
            Self::Limits => "limits",
            Self::Integrals => "integrals",
            Self::Area => "area",
            Self::M4Pending => "m4_pending",
            Self::Stress => "stress",
        }
    }

    /// Lists all active canonical topic slugs for `--help`.
    #[must_use]
    pub const fn active_slugs() -> &'static [&'static str] {
        &[
            "arithmetic",
            "linear",
            "quadratic",
            "polynomials",
            "algebra_equations",
            "inequalities",
            "parametric",
            "systems",
            "trigonometry",
            "derivatives",
            "limits",
            "integrals",
            "area",
            "stress",
        ]
    }
}

/// Solver options paired with a generated problem.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize)]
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
        opts
    }

    /// True when no non-default options are set.
    #[must_use]
    pub fn is_default(&self) -> bool {
        self.target_var.is_none()
            && self.system_vars.is_none()
            && !self.area_mode
            && self.deriv_order.is_none()
    }
}

/// Fully constructed deterministic math problem with ladder metadata.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct GeneratedProblem {
    /// Replayable integer seed.
    pub seed: u64,
    /// Power-of-10 difficulty tier.
    pub tier: Tier,
    /// Monotonic difficulty score (`0..=100`).
    pub difficulty_score: u8,
    /// High-level topic family.
    pub topic: Topic,
    /// Specific template subfamily identifier.
    pub subfamily: &'static str,
    /// Keyboard-protocol input string accepted by `math_core::parse_protocol`.
    pub protocol: String,
    /// Additional solver options required by this problem.
    pub opts: ProblemOpts,
    /// Optional tag for intentional edge cases (`no-solution`, `diverges`, etc.).
    #[serde(skip_serializing_if = "Option::is_none")]
    pub notes: Option<&'static str>,
}
