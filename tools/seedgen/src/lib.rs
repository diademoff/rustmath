//! Deterministic logarithmic difficulty-ladder problem generator for RustMath.
//!
//! Maps any `seed: u64` (`0..=i32::MAX` primary power-of-10 ladder, seamlessly
//! extended for `u64 > i32::MAX`) to a valid keyboard-protocol problem whose
//! complexity increases smoothly with `seed`.

#![forbid(unsafe_code)]

pub mod fmt_expr;
pub mod gen_m1;
pub mod gen_m2;
pub mod gen_m2_t4;
pub mod gen_m3;
pub mod gen_m3_t6;
pub mod gen_m4;
pub mod gen_stress;
pub mod inspect;
pub mod render_out;
pub mod rng;
pub mod types;

pub use types::{GeneratedProblem, LADDER_MAX, ProblemOpts, Tier, Topic};

/// Maximum number of seeds processed in one `--range` or `--sweep` batch.
pub const MAX_BATCH_SIZE: usize = 10_000;

/// Computes a monotonic difficulty score (`0..=100`) for any `seed`.
#[must_use]
pub fn difficulty_score(seed: u64) -> u8 {
    let tier = Tier::from_seed(seed);
    let (lo, hi) = tier.score_band();
    let p = tier.progress(seed);
    let offset = (f64::from(hi - lo) * p).floor() as u8;
    lo.saturating_add(offset).min(hi)
}

/// Generates the deterministic problem assigned to `seed`.
#[must_use]
pub fn generate(seed: u64) -> GeneratedProblem {
    let tier = Tier::from_seed(seed);
    let progress = tier.progress(seed);
    match tier {
        Tier::T0 => gen_m1::generate_t0(seed, progress),
        Tier::T1 => gen_m1::generate_t1(seed, progress),
        Tier::T2 => gen_m1::generate_t2(seed, progress),
        Tier::T3 => gen_m2::generate_t3(seed, progress),
        Tier::T4 => gen_m2_t4::generate_t4(seed, progress),
        Tier::T5 => gen_m3::generate_t5(seed, progress),
        Tier::T6 => gen_m3_t6::generate_t6(seed, progress),
        Tier::T7 => gen_m4::generate_t7(seed),
        Tier::T8 => gen_stress::generate_t8(seed, progress),
    }
}

/// Generates a replayable deterministic problem for one focused `topic` and `local_seed`.
///
/// Maps `local_seed` monotonically into `topic.tier_seed_range()` and delegates
/// to [`generate`], preserving `generate(p.seed) == p` and `Tier::from_seed(p.seed) == p.tier`.
#[must_use]
pub fn generate_for_topic(topic: Topic, local_seed: u64) -> GeneratedProblem {
    let (lo, hi) = topic.tier_seed_range();
    let span = hi.saturating_sub(lo);
    let progress = 1.0 - 1.0 / (1.0 + (local_seed as f64) / 25.0);
    let offset = ((span as f64) * progress).round() as u64;
    let canonical_seed = lo.saturating_add(offset).min(hi);
    generate(canonical_seed)
}

/// Builds `count` evenly spaced replayable seeds across the active logarithmic ladder.
#[must_use]
pub fn sweep_seeds(count: usize, include_t7: bool) -> Vec<u64> {
    if count == 0 {
        return Vec::new();
    }
    let tiers: &[Tier] = if include_t7 {
        &[
            Tier::T0,
            Tier::T1,
            Tier::T2,
            Tier::T3,
            Tier::T4,
            Tier::T5,
            Tier::T6,
            Tier::T7,
            Tier::T8,
        ]
    } else {
        Tier::active_tiers()
    };
    if count == 1 {
        return vec![0];
    }
    let mut seeds = Vec::with_capacity(count);
    for idx in 0..count {
        let frac = (idx as f64) / ((count - 1) as f64);
        let scaled = frac * (tiers.len() as f64);
        let tier_idx = (scaled.floor() as usize).min(tiers.len() - 1);
        let local_p = if idx == count - 1 {
            0.95
        } else {
            (scaled - (tier_idx as f64)).clamp(0.0, 0.99)
        };
        let tier = tiers[tier_idx];
        let span = (tier.sample_end() - tier.start()) as f64;
        let seed = tier.start() + (span * local_p).round() as u64;
        seeds.push(seed);
    }
    seeds
}
