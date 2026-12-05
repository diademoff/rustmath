//! Deterministic integer-only SplitMix64 PRNG and log-uniform seed sampling.

use std::time::{SystemTime, UNIX_EPOCH};

use crate::Tier;

/// Self-contained deterministic 64-bit SplitMix64 generator.
#[derive(Clone, Copy, Debug)]
pub struct Rng {
    state: u64,
}

impl Rng {
    /// Initializes the generator by mixing `seed` with a domain-separating `salt`.
    #[must_use]
    pub fn new(seed: u64, salt: u64) -> Self {
        let mut rng = Self {
            state: seed.wrapping_add(salt),
        };
        // Mix twice so adjacent small seeds diverge cleanly.
        let _ = rng.next_u64();
        let _ = rng.next_u64();
        rng
    }

    /// Produces the next deterministic 64-bit word.
    pub fn next_u64(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.state;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    /// Uniform integer in `[lo, hi]` (inclusive). Swaps bounds if `lo > hi`.
    pub fn range_i64(&mut self, lo: i64, hi: i64) -> i64 {
        let (low, high) = if lo <= hi { (lo, hi) } else { (hi, lo) };
        let span = low.abs_diff(high);
        if span == u64::MAX {
            return i64::from_ne_bytes(self.next_u64().to_ne_bytes());
        }
        let offset = self.next_u64() % (span + 1);
        low.wrapping_add_unsigned(offset)
    }

    /// Uniform `usize` in `[lo, hi]` (inclusive).
    pub fn range_usize(&mut self, lo: usize, hi: usize) -> usize {
        let (low, high) = if lo <= hi { (lo, hi) } else { (hi, lo) };
        let span = (high - low) as u64;
        if span == u64::MAX {
            return self.next_u64() as usize;
        }
        low + (self.next_u64() % (span + 1)) as usize
    }

    /// Uniform nonzero integer in `[lo, hi]`, excluding zero.
    pub fn nonzero_i64(&mut self, lo: i64, hi: i64) -> i64 {
        let (low, high) = if lo <= hi { (lo, hi) } else { (hi, lo) };
        if low == 0 && high == 0 {
            return 1;
        }
        for _ in 0..16 {
            let value = self.range_i64(low, high);
            if value != 0 {
                return value;
            }
        }
        if high > 0 { 1 } else { -1 }
    }

    /// Returns true with approximately `percent`% probability (`0..=100`).
    pub fn chance(&mut self, percent: u8) -> bool {
        (self.next_u64() % 100) < u64::from(percent.min(100))
    }

    /// Picks a deterministic element from a non-empty slice.
    pub fn pick<'a, T>(&mut self, items: &'a [T]) -> Option<&'a T> {
        if items.is_empty() {
            return None;
        }
        let idx = (self.next_u64() as usize) % items.len();
        items.get(idx)
    }
}

/// Scales an integer bound monotonically from `scale_bps` in `0..=10_000` (pure integer).
#[must_use]
pub fn scaled_bound_bps(scale_bps: u32, min_bound: i64, max_bound: i64) -> i64 {
    if max_bound <= min_bound {
        return min_bound;
    }
    let bps = u128::from(scale_bps.min(10_000));
    let span = u128::from(min_bound.abs_diff(max_bound));
    let offset = ((span * bps + 5_000) / 10_000) as u64;
    min_bound
        .wrapping_add_unsigned(offset)
        .clamp(min_bound, max_bound)
}

/// Mixes wall-clock nanoseconds and process ID for `--random` sampling.
#[must_use]
pub fn system_entropy() -> u64 {
    let nanos = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_nanos() as u64)
        .unwrap_or(0x5eed_cafe);
    let pid = u64::from(std::process::id());
    let mut rng = Rng::new(nanos, pid.wrapping_mul(0x9e37_79b9_7f4a_7c15));
    rng.next_u64()
}

/// Samples a replayable seed log-uniformly across active tiers or a custom range (zero `f64`).
///
/// # Errors
///
/// Returns an error if `min_seed > max_seed` or if `[min_seed, max_seed]` does
/// not intersect the requested `tier_filter`.
pub fn sample_log_uniform(
    tier_filter: Option<Tier>,
    min_seed: Option<u64>,
    max_seed: Option<u64>,
    entropy: u64,
) -> Result<u64, String> {
    if let (Some(lo), Some(hi)) = (min_seed, max_seed)
        && lo > hi
    {
        return Err(format!("--min ({lo}) must be <= --max ({hi})"));
    }
    let mut rng = Rng::new(entropy, 0x51a7_7e57_a110_c8ed);
    if let Some(tier) = tier_filter {
        let lo = min_seed.map_or(tier.start(), |m| m.max(tier.start()));
        let hi = max_seed.map_or(tier.sample_end(), |m| m.min(tier.sample_end()));
        if lo > hi {
            return Err(format!(
                "bounds do not intersect tier {} ({}..={})",
                tier.code(),
                tier.start(),
                tier.sample_end()
            ));
        }
        return Ok(sample_span_uniform(&mut rng, lo, hi));
    }
    if min_seed.is_some() || max_seed.is_some() {
        let lo = min_seed.unwrap_or(0);
        let hi = max_seed.unwrap_or(i32::MAX as u64);
        if lo > hi {
            return Err(format!("--min ({lo}) must be <= --max ({hi})"));
        }
        return Ok(sample_log_span_int(&mut rng, lo, hi));
    }
    let active = Tier::active_tiers();
    let idx = (rng.next_u64() as usize) % active.len();
    let tier = active[idx];
    Ok(sample_span_uniform(
        &mut rng,
        tier.start(),
        tier.sample_end(),
    ))
}

fn sample_span_uniform(rng: &mut Rng, lo: u64, hi: u64) -> u64 {
    let (low, high) = if lo <= hi { (lo, hi) } else { (hi, lo) };
    let span = high.saturating_sub(low);
    if span == u64::MAX {
        return rng.next_u64();
    }
    low.saturating_add(rng.next_u64() % (span + 1))
}

/// Pure-integer octave-uniform sampler: picks a bit-length uniformly, then a value in that octave.
fn sample_log_span_int(rng: &mut Rng, lo: u64, hi: u64) -> u64 {
    let (low, high) = if lo <= hi { (lo, hi) } else { (hi, lo) };
    if low == high {
        return low;
    }
    let lo_bits = 64 - low.leading_zeros();
    let hi_bits = 64 - high.leading_zeros();
    let bits = rng.range_usize(lo_bits as usize, hi_bits as usize) as u32;
    let oct_lo = if bits == 0 { 0 } else { 1u64 << (bits - 1) };
    let oct_hi = if bits == 64 {
        u64::MAX
    } else {
        (1u64 << bits) - 1
    };
    let clamped_lo = oct_lo.max(low);
    let clamped_hi = oct_hi.min(high);
    sample_span_uniform(rng, clamped_lo, clamped_hi)
}
