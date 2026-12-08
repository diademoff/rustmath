//! Deterministic logarithmic difficulty-ladder problem generator and independent QA core.
//!
//! Routes any `seed: u64` (`0..=i32::MAX` primary power-of-10 ladder, seamlessly extended
//! up to `u64::MAX`) via pure integer arithmetic to a parameterized family with planted
//! mathematical ground truth verified independently of `math_core::verify`.

#![forbid(unsafe_code)]

pub mod coverage;
pub mod coverage_dto;
pub mod eval_corpus;
pub mod eval_granularity;
pub mod eval_rubric;
pub mod eval_schema;
mod eval_witness_m3;
mod eval_witnesses;
pub mod export;
pub mod families;
pub mod fmt_expr;
pub mod inspect;
pub mod inspect_dto;
pub mod known_gaps;
pub mod oracle_check;
mod oracle_decomp;
pub mod oracle_eval;
pub mod oracle_leak;
pub mod oracle_m4;
mod oracle_m4_geom;
mod oracle_sets;
mod oracle_truth;
pub mod registry;
pub mod render_out;
pub mod rng;
pub mod topic_matrix;
pub mod truth;
pub mod types;
mod types_opts;

pub use registry::{
    FamilySpec, GenCtx, LADDER_VERSION, Tag, all_families, default_scale_bps, difficulty_score,
    families_for_topic, families_in_tier, families_with_tag, find_family, progress_bps,
    route_family,
};
pub use truth::{AnswerKind, BuiltCase, ExpectedOutcome, PlantedTruth};
pub use types::{GeneratedProblem, LADDER_MAX, MeasuredComplexity, ProblemOpts, Tier, Topic};

use math_steps::Locale;

use crate::inspect::{InspectionReport, inspect_case};
use crate::registry::build_family;

/// Maximum number of seeds processed in one `--range` or `--sweep` batch.
pub const MAX_BATCH_SIZE: usize = 10_000;

/// Generates both the serializable problem descriptor and its independent [`BuiltCase`].
#[must_use]
pub fn generate_case(seed: u64) -> (GeneratedProblem, BuiltCase) {
    let tier = Tier::from_seed(seed);
    let tier_fams = families_in_tier(tier);
    if let Some((spec, local_seed, scale_bps)) = route_family(tier, seed, &tier_fams)
        && let Ok(pair) = build_family(spec, local_seed, scale_bps, None, Some(seed))
    {
        return pair;
    }
    // Unreachable while every tier registers >= 1 family; fallback keeps API infallible.
    let spec = tier_fams
        .first()
        .copied()
        .or_else(|| all_families().first().copied());
    let Some(spec) = spec else {
        let problem = GeneratedProblem {
            ladder_version: LADDER_VERSION,
            seed: Some(seed),
            tier,
            difficulty_score: difficulty_score(seed),
            topic: Topic::Stress,
            family_id: "unregistered",
            local_seed: 0,
            scale_bps: 0,
            var: None,
            expected: ExpectedOutcome::Pending.slug(),
            protocol: String::new(),
            opts: ProblemOpts::default(),
            notes: None,
        };
        let fallback = BuiltCase {
            protocol: String::new(),
            opts: ProblemOpts::default(),
            expected: ExpectedOutcome::Pending,
            truth: PlantedTruth::StructuralOnly,
            var: None,
            notes: None,
        };
        return (problem, fallback);
    };
    let fallback = (spec.build)(&mut GenCtx {
        local_seed: 0,
        scale_bps: 0,
        rng: rng::Rng::new(seed, 0),
        var: "x",
    });
    let prob = GeneratedProblem {
        ladder_version: LADDER_VERSION,
        seed: Some(seed),
        tier,
        difficulty_score: difficulty_score(seed),
        topic: spec.topic,
        family_id: spec.id,
        local_seed: 0,
        scale_bps: 0,
        var: None,
        expected: fallback.expected.slug(),
        protocol: fallback.protocol.clone(),
        opts: fallback.opts.clone(),
        notes: fallback.notes,
    };
    (prob, fallback)
}

/// Generates the deterministic problem assigned to global ladder `seed`.
#[must_use]
pub fn generate(seed: u64) -> GeneratedProblem {
    generate_case(seed).0
}

/// Generates a replayable `(GeneratedProblem, BuiltCase)` directly from immutable family coords.
///
/// # Errors
///
/// Returns an error if `family_id` is unknown or `var_override` is not in `allowed_vars`.
pub fn generate_for_family(
    family_id: &str,
    local_seed: u64,
    scale_bps: Option<u32>,
    var_override: Option<&str>,
) -> Result<(GeneratedProblem, BuiltCase), String> {
    let spec = find_family(family_id).ok_or_else(|| format!("unknown family '{family_id}'"))?;
    let scale = scale_bps.unwrap_or_else(|| default_scale_bps(local_seed));
    build_family(spec, local_seed, scale, var_override, None)
}

/// Generates a deterministic problem for `topic` and `local_seed` (derived from the registry).
///
/// # Errors
///
/// Returns an error if `topic` has no families or `var_override` is invalid for the selected family.
pub fn generate_for_topic_case(
    topic: Topic,
    local_seed: u64,
    var_override: Option<&str>,
) -> Result<(GeneratedProblem, BuiltCase), String> {
    let fams = families_for_topic(topic);
    if fams.is_empty() {
        return Err(format!(
            "no families registered for topic '{}'",
            topic.slug()
        ));
    }
    let fam_idx = (local_seed as usize) % fams.len();
    let fam_local = local_seed / (fams.len() as u64);
    let scale = default_scale_bps(local_seed);
    build_family(fams[fam_idx], fam_local, scale, var_override, None)
}

/// Convenience wrapper returning only [`GeneratedProblem`] for `topic` and `local_seed`.
///
/// # Errors
///
/// Returns an error if `topic` has no registered families.
pub fn generate_for_topic(topic: Topic, local_seed: u64) -> Result<GeneratedProblem, String> {
    generate_for_topic_case(topic, local_seed, None).map(|(p, _)| p)
}

/// Builds `count` evenly spaced replayable seeds across the logarithmic ladder (zero `f64`).
#[must_use]
pub fn sweep_seeds(count: usize, include_t7: bool) -> Vec<u64> {
    if count == 0 {
        return Vec::new();
    }
    if count == 1 {
        return vec![0];
    }
    let tiers: &[Tier] = if include_t7 {
        &Tier::ALL
    } else {
        Tier::active_tiers()
    };
    let tlen = tiers.len() as u128;
    let denom = (count - 1) as u128;
    let mut seeds = Vec::with_capacity(count);
    for idx in 0..count {
        let num = (idx as u128) * tlen;
        let tier_idx = ((num / denom) as usize).min(tiers.len() - 1);
        let tier = tiers[tier_idx];
        let span = u128::from(tier.sample_end() - tier.start());
        let local_num = if idx == count - 1 {
            95 * denom
        } else {
            ((num % denom) * 99).min(99 * denom)
        };
        let offset = ((span * local_num) / (100 * denom)) as u64;
        seeds.push(tier.start() + offset);
    }
    seeds
}

/// Computes a bit-exact FNV-1a 64-bit routing + protocol digest over `seeds` (zero `f64`/`solve`).
#[must_use]
pub fn routing_digest(seeds: &[u64]) -> u64 {
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    let mix = |hash: &mut u64, bytes: &[u8]| {
        for &b in bytes {
            *hash ^= u64::from(b);
            *hash = hash.wrapping_mul(0x0100_0000_01b3);
        }
    };
    mix(&mut h, &LADDER_VERSION.to_le_bytes());
    for &seed in seeds {
        let p = generate(seed);
        mix(&mut h, &seed.to_le_bytes());
        mix(&mut h, p.tier.code().as_bytes());
        mix(&mut h, &[p.difficulty_score]);
        mix(&mut h, p.family_id.as_bytes());
        mix(&mut h, &[0xff]);
        mix(&mut h, p.protocol.as_bytes());
        mix(&mut h, &[0xfe]);
        if let Some(v) = &p.opts.target_var {
            mix(&mut h, v.as_bytes());
        }
        if let Some(vs) = &p.opts.system_vars {
            for v in vs {
                mix(&mut h, v.as_bytes());
                mix(&mut h, &[0xfd]);
            }
        }
        mix(&mut h, &[u8::from(p.opts.area_mode)]);
        mix(&mut h, &[p.opts.deriv_order.unwrap_or(0)]);
        mix(&mut h, &[u8::from(p.opts.allow_complex)]);
        mix(
            &mut h,
            &[match p.opts.analysis_mode {
                None => 0,
                Some(math_core::ast::AnalysisMode::ConicSection) => 1,
                Some(math_core::ast::AnalysisMode::FunctionProperties) => 2,
                Some(math_core::ast::AnalysisMode::ComplexPolar) => 3,
                Some(_) => 4,
            }],
        );
        if let Some(name) = &p.opts.forced_method {
            mix(&mut h, name.as_bytes());
            mix(&mut h, &[0xfc]);
        }
    }
    h
}

/// Pure coordinate shrinker: binary-searches `scale_bps` downward, then probes `local_seed` `0..32`.
pub(crate) fn shrink_coords(
    start_local_seed: u64,
    start_scale_bps: u32,
    mut fails: impl FnMut(u64, u32) -> bool,
) -> Option<(u64, u32)> {
    if !fails(start_local_seed, start_scale_bps) {
        return None;
    }
    let (mut lo, mut hi) = (0u32, start_scale_bps);
    let mut best_scale = start_scale_bps;
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        if fails(start_local_seed, mid) {
            best_scale = mid;
            hi = mid;
        } else {
            lo = mid + 1;
        }
    }
    let mut best_seed = start_local_seed;
    for probe_seed in 0..32u64 {
        if probe_seed >= best_seed {
            break;
        }
        if fails(probe_seed, best_scale) {
            best_seed = probe_seed;
            break;
        }
    }
    Some((best_seed, best_scale))
}

/// Binary-searches `scale_bps` downward and probes `local_seed` in `0..32` to minimize a failure.
#[must_use]
pub fn shrink_failure(
    family_id: &str,
    start_local_seed: u64,
    start_scale_bps: u32,
    var: Option<&str>,
    locale: Locale,
) -> Option<InspectionReport> {
    let spec = find_family(family_id)?;
    let (best_seed, best_scale) = shrink_coords(start_local_seed, start_scale_bps, |s, sc| {
        build_family(spec, s, sc, var, None)
            .ok()
            .is_some_and(|(p, b)| inspect_case(p, &b, locale).is_hard_error())
    })?;
    let (p, b) = build_family(spec, best_seed, best_scale, var, None).ok()?;
    Some(inspect_case(p, &b, locale))
}

#[cfg(test)]
mod tests {
    use super::shrink_coords;

    #[test]
    fn shrink_coords_isolates_minimal_scale_and_seed() {
        assert_eq!(shrink_coords(50, 9_000, |_, _| false), None);
        assert_eq!(
            shrink_coords(50, 10_000, |seed, scale| scale >= 1_234 && seed >= 5),
            Some((5, 1_234))
        );
        assert_eq!(shrink_coords(10, 8_000, |_, _| true), Some((0, 0)));
    }
}
