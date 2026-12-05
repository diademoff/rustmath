//! Core metadata types for `seedgen`: tiers, topics, options, and problem descriptors.

use serde::Serialize;

pub(crate) use crate::types_opts::ser_analysis_mode;
pub use crate::types_opts::{GeneratedProblem, MeasuredComplexity, ProblemOpts};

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
    /// `100_000_000..=999_999_999` (9 digits): M4 advanced topics (complex,
    /// combinatorics, matrices, series, conics, functions, ODEs).
    T7,
    /// `1_000_000_000..`: high-complexity stress compositions.
    T8,
}

impl Tier {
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
        let rest = name.trim().strip_prefix(['T', 't'])?;
        let [digit] = rest.as_bytes() else {
            return None;
        };
        if !digit.is_ascii_digit() {
            return None;
        }
        Self::ALL.get(usize::from(digit - b'0')).copied()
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

    /// Active solvable tiers: every tier is solvable since M4 landed `T7`.
    #[must_use]
    pub const fn active_tiers() -> &'static [Self] {
        &Self::ALL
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
    Complex,
    Combinatorics,
    Matrices,
    Series,
    Conics,
    Functions,
    Odes,
    Stress,
}

impl Topic {
    /// Canonical names and aliases; the first name per topic is the slug.
    const NAMES: &'static [(&'static str, Self)] = &[
        ("arithmetic", Self::Arithmetic),
        ("arith", Self::Arithmetic),
        ("linear", Self::Linear),
        ("lin", Self::Linear),
        ("quadratic", Self::Quadratic),
        ("quad", Self::Quadratic),
        ("polynomials", Self::Polynomials),
        ("poly", Self::Polynomials),
        ("algebra_equations", Self::AlgebraEquations),
        ("algebra", Self::AlgebraEquations),
        ("equations", Self::AlgebraEquations),
        ("eq", Self::AlgebraEquations),
        ("inequalities", Self::Inequalities),
        ("ineq", Self::Inequalities),
        ("parametric", Self::Parametric),
        ("param", Self::Parametric),
        ("systems", Self::Systems),
        ("sys", Self::Systems),
        ("trigonometry", Self::Trigonometry),
        ("trig", Self::Trigonometry),
        ("derivatives", Self::Derivatives),
        ("deriv", Self::Derivatives),
        ("limits", Self::Limits),
        ("lim", Self::Limits),
        ("integrals", Self::Integrals),
        ("integral", Self::Integrals),
        ("int", Self::Integrals),
        ("area", Self::Area),
        ("complex", Self::Complex),
        ("cplx", Self::Complex),
        ("combinatorics", Self::Combinatorics),
        ("comb", Self::Combinatorics),
        ("matrices", Self::Matrices),
        ("matrix", Self::Matrices),
        ("mat", Self::Matrices),
        ("series", Self::Series),
        ("sums", Self::Series),
        ("conics", Self::Conics),
        ("conic", Self::Conics),
        ("functions", Self::Functions),
        ("func", Self::Functions),
        ("analysis", Self::Functions),
        ("odes", Self::Odes),
        ("ode", Self::Odes),
        ("stress", Self::Stress),
    ];

    /// Parses a topic CLI name or short alias (case-insensitive).
    #[must_use]
    pub fn from_name(name: &str) -> Option<Self> {
        let norm = name.trim().to_ascii_lowercase().replace('-', "_");
        Self::NAMES
            .iter()
            .find(|(key, _)| *key == norm)
            .map(|(_, topic)| *topic)
    }

    /// Canonical lowercase topic slug.
    #[must_use]
    pub fn slug(self) -> &'static str {
        Self::NAMES
            .iter()
            .find(|(_, topic)| *topic == self)
            .map_or("unknown", |(name, _)| *name)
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
            "complex",
            "combinatorics",
            "matrices",
            "series",
            "conics",
            "functions",
            "odes",
            "stress",
        ]
    }
}
