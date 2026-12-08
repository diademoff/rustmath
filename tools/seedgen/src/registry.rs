//! Typed family registry, closed tag vocabulary, and pure-integer seed routing.

use core::fmt;
use std::sync::OnceLock;

use math_core::MethodId;
use serde::Serialize;

use crate::families::register_all_families;
use crate::rng::{Rng, scaled_bound_bps};
use crate::truth::BuiltCase;
use crate::types::{GeneratedProblem, Tier, Topic};

/// Explicit ladder routing version. Bump whenever any tier's family set or ordering changes.
pub const LADDER_VERSION: u32 = 10;

const ROUTE_SALT: u64 = 0x7007_5eed_4041_a11c;

/// Closed compile-time checked tag vocabulary for family metadata and filtering.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Tag {
    NoSolution,
    Identity,
    Diverges,
    OutOfScope,
    Pending,
    ExtraneousRoot,
    InteriorPole,
    Parametric,
    Underdetermined,
    BoundedSpace,
    HigherOrder,
    Area,
    Stress,
}

impl Tag {
    /// Exhaustive list of all defined family tags.
    pub const ALL: &'static [Self] = &[
        Self::NoSolution,
        Self::Identity,
        Self::Diverges,
        Self::OutOfScope,
        Self::Pending,
        Self::ExtraneousRoot,
        Self::InteriorPole,
        Self::Parametric,
        Self::Underdetermined,
        Self::BoundedSpace,
        Self::HigherOrder,
        Self::Area,
        Self::Stress,
    ];

    /// Canonical snake_case identifier.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::NoSolution => "no_solution",
            Self::Identity => "identity",
            Self::Diverges => "diverges",
            Self::OutOfScope => "out_of_scope",
            Self::Pending => "pending",
            Self::ExtraneousRoot => "extraneous_root",
            Self::InteriorPole => "interior_pole",
            Self::Parametric => "parametric",
            Self::Underdetermined => "underdetermined",
            Self::BoundedSpace => "bounded_space",
            Self::HigherOrder => "higher_order",
            Self::Area => "area",
            Self::Stress => "stress",
        }
    }

    /// Parses a tag name (case-insensitive, accepts `-` or `_`).
    #[must_use]
    pub fn from_name(name: &str) -> Option<Self> {
        let norm = name.trim().to_ascii_lowercase().replace('-', "_");
        Self::ALL.iter().copied().find(|t| t.as_str() == norm)
    }
}

/// Deterministic integer-only build context passed to every family builder.
#[derive(Debug)]
pub struct GenCtx {
    /// Permanently immutable local seed inside the family.
    pub local_seed: u64,
    /// Monotonic difficulty scaling in basis points (`0..=10_000`).
    pub scale_bps: u32,
    /// Domain-separated SplitMix64 generator.
    pub rng: Rng,
    /// Selected single-variable axis (`"x"`, `"t"`, `"s"`).
    pub var: &'static str,
}

impl GenCtx {
    /// Scales a positive integer magnitude monotonically using `self.scale_bps`.
    #[must_use]
    pub fn scaled(&self, min_bound: i64, max_bound: i64) -> i64 {
        scaled_bound_bps(self.scale_bps, min_bound, max_bound)
    }
}

/// Static descriptor for one parameterized problem family.
pub struct FamilySpec {
    /// Permanently immutable unique family identifier.
    pub id: &'static str,
    /// Assigned logarithmic tier.
    pub tier: Tier,
    /// Mathematical topic classification.
    pub topic: Topic,
    /// Ordering weight inside `tier` (sorted by `(difficulty_weight, id)`).
    pub difficulty_weight: u16,
    /// Expected solver methods exercised by this family.
    pub expected_methods: &'static [MethodId],
    /// Closed metadata tags.
    pub tags: &'static [Tag],
    /// Permitted variable-axis substitutions (empty for variable-free / multi-var families).
    pub allowed_vars: &'static [&'static str],
    /// Deterministic infallible case builder.
    pub build: fn(&mut GenCtx) -> BuiltCase,
}

impl fmt::Debug for FamilySpec {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("FamilySpec")
            .field("id", &self.id)
            .field("tier", &self.tier)
            .field("topic", &self.topic)
            .field("difficulty_weight", &self.difficulty_weight)
            .field("expected_methods", &self.expected_methods)
            .field("tags", &self.tags)
            .field("allowed_vars", &self.allowed_vars)
            .finish_non_exhaustive()
    }
}

/// Pure `u128` progress in basis points (`0..=10_000`), monotonic across `0..=u64::MAX`.
#[must_use]
pub fn progress_bps(tier: Tier, seed: u64) -> u32 {
    let (start, end) = tier.bounds();
    if seed <= start {
        return 0;
    }
    if seed >= end {
        return 10_000;
    }
    (((seed - start) as u128 * 10_000) / (end - start) as u128) as u32
}

/// Pure integer difficulty score (`0..=100`) for a tier and basis-point scale.
#[must_use]
pub fn difficulty_score_for_bps(tier: Tier, bps: u32) -> u8 {
    let (lo, hi) = tier.score_band();
    let clamped = bps.min(10_000);
    lo + ((u32::from(hi - lo) * clamped) / 10_000) as u8
}

/// Pure monotonic integer difficulty score (`0..=100`) across `0..=u64::MAX`.
#[must_use]
pub fn difficulty_score(seed: u64) -> u8 {
    let tier = Tier::from_seed(seed);
    difficulty_score_for_bps(tier, progress_bps(tier, seed))
}

/// Default basis-point scale for `--family <id> --seed <k>` when `--scale` is omitted.
#[must_use]
pub fn default_scale_bps(local_seed: u64) -> u32 {
    ((local_seed.min(200) * 10_000) / 200) as u32
}

/// Pure-integer bucketed family routing with deterministic SplitMix64 jitter in `{-1, 0, +1}`.
#[must_use]
pub fn route_family(
    tier: Tier,
    seed: u64,
    families: &[&'static FamilySpec],
) -> Option<(&'static FamilySpec, u64, u32)> {
    let n = families.len();
    if n == 0 {
        return None;
    }
    let bps = progress_bps(tier, seed);
    let base = ((bps as usize * n) / 10_001).min(n - 1);
    let jitter: isize = if seed == tier.start() || n <= 1 {
        0
    } else {
        match Rng::new(seed, ROUTE_SALT).next_u64() % 4 {
            0 => -1,
            3 => 1,
            _ => 0,
        }
    };
    let idx = (base as isize + jitter).clamp(0, (n - 1) as isize) as usize;
    let local_seed = seed.wrapping_sub(tier.start());
    Some((families[idx], local_seed, bps))
}

/// Deterministic 64-bit FNV-1a salt derived solely from a family's immutable `id`.
#[must_use]
pub fn family_salt(id: &str) -> u64 {
    let mut hash: u64 = 0xcbf2_9ce4_8422_2325;
    for byte in id.as_bytes() {
        hash ^= u64::from(*byte);
        hash = hash.wrapping_mul(0x0100_0000_01b3);
    }
    hash
}

/// Returns all registered families sorted deterministically by `(tier, difficulty_weight, id)`.
#[must_use]
pub fn all_families() -> &'static [&'static FamilySpec] {
    static ALL: OnceLock<Vec<&'static FamilySpec>> = OnceLock::new();
    ALL.get_or_init(|| {
        let mut items = register_all_families();
        items.sort_by_key(|f| (f.tier, f.difficulty_weight, f.id));
        items
    })
}

/// Returns all families in `tier` sorted by `(difficulty_weight, id)`.
#[must_use]
pub fn families_in_tier(tier: Tier) -> Vec<&'static FamilySpec> {
    all_families()
        .iter()
        .copied()
        .filter(|f| f.tier == tier)
        .collect()
}

/// Returns all families belonging to `topic` (derived directly from the registry).
#[must_use]
pub fn families_for_topic(topic: Topic) -> Vec<&'static FamilySpec> {
    all_families()
        .iter()
        .copied()
        .filter(|f| f.topic == topic)
        .collect()
}

/// Returns all families carrying `tag`.
#[must_use]
pub fn families_with_tag(tag: Tag) -> Vec<&'static FamilySpec> {
    all_families()
        .iter()
        .copied()
        .filter(|f| f.tags.contains(&tag))
        .collect()
}

/// Looks up one family by exact `id`.
#[must_use]
pub fn find_family(id: &str) -> Option<&'static FamilySpec> {
    all_families().iter().copied().find(|f| f.id == id)
}

/// Builds a `(GeneratedProblem, BuiltCase)` pair from exact immutable coordinates.
///
/// # Errors
///
/// Returns an error if `var_override` is not permitted by `spec.allowed_vars`.
pub fn build_family(
    spec: &'static FamilySpec,
    local_seed: u64,
    scale_bps: u32,
    var_override: Option<&str>,
    global_seed: Option<u64>,
) -> Result<(GeneratedProblem, BuiltCase), String> {
    let bps = scale_bps.min(10_000);
    let var = resolve_var(spec, var_override)?;
    let mut ctx = GenCtx {
        local_seed,
        scale_bps: bps,
        rng: Rng::new(local_seed, family_salt(spec.id)),
        var,
    };
    let built = (spec.build)(&mut ctx);
    let difficulty = global_seed.map_or_else(
        || difficulty_score_for_bps(spec.tier, bps),
        difficulty_score,
    );
    let problem = GeneratedProblem {
        ladder_version: LADDER_VERSION,
        seed: global_seed,
        tier: spec.tier,
        difficulty_score: difficulty,
        topic: spec.topic,
        family_id: spec.id,
        local_seed,
        scale_bps: bps,
        var: built.var,
        expected: built.expected.slug(),
        protocol: built.protocol.clone(),
        opts: built.opts.clone(),
        notes: built.notes,
    };
    Ok((problem, built))
}

fn resolve_var(
    spec: &'static FamilySpec,
    var_override: Option<&str>,
) -> Result<&'static str, String> {
    match var_override {
        None => Ok(spec.allowed_vars.first().copied().unwrap_or("x")),
        Some(want) => {
            if spec.allowed_vars.is_empty() {
                return Err(format!(
                    "family '{}' does not accept --var (fixed variables)",
                    spec.id
                ));
            }
            spec.allowed_vars
                .iter()
                .copied()
                .find(|&v| v == want)
                .ok_or_else(|| {
                    format!(
                        "variable '{want}' not allowed for '{}' (allowed: {})",
                        spec.id,
                        spec.allowed_vars.join(", ")
                    )
                })
        }
    }
}
