//! Tiered deterministic problem generator for differential SymPy gap discovery.
//!
//! Tiers progress from basic arithmetic/linear/quadratic foundations (Tier 1)
//! through intermediate algebra/inequalities/systems (Tier 2), trigonometry
//! and calculus (Tier 3), to ODEs, series, matrices, and complex numbers (Tier 4).

use std::borrow::Cow;

use crate::{gap_tier1, gap_tier2, gap_tier3, gap_tier4};

/// One generated problem ready for differential evaluation against SymPy.
#[derive(Clone, Debug)]
pub struct GeneratedGapCase {
    /// Deterministic case identifier.
    pub id: String,
    /// Difficulty tier (`1..=4`).
    pub tier: u8,
    /// Broad topic bucket (`arith`, `linear`, `ode`, ...).
    pub topic: Cow<'static, str>,
    /// Corresponding subtopic in `docs/TOPIC-COVERAGE.md`.
    pub subtopic: Cow<'static, str>,
    /// Structural shape label used to cluster discovered gaps.
    pub pattern: Cow<'static, str>,
    /// Keyboard-protocol input string.
    pub input: String,
    /// Optional explicit target variable.
    pub target_var: Option<String>,
    /// Optional explicit system unknowns.
    pub system_vars: Option<Vec<String>>,
    /// Enables complex mode when appropriate.
    pub allow_complex: bool,
    /// Enables geometric area mode (`∫ |f| dx`).
    pub area_mode: bool,
    /// Optional forced solver method (e.g. `"matrix_inverse"`).
    pub method: Option<String>,
}

/// Topic specification registered for tiered generation.
#[derive(Clone, Copy, Debug)]
pub struct GapTopicSpec {
    /// Difficulty tier (`1..=4`).
    pub tier: u8,
    /// Topic identifier.
    pub topic: &'static str,
    /// Deterministic builder producing one case from `(rng, index)`.
    pub build: fn(&mut GapRng, usize) -> GeneratedGapCase,
}

/// Deterministic SplitMix64 PRNG (zero external dependencies).
#[derive(Clone, Debug)]
pub struct GapRng {
    state: u64,
}

impl GapRng {
    /// Creates a new deterministic PRNG from a 64-bit seed.
    #[must_use]
    pub const fn new(seed: u64) -> Self {
        Self {
            state: seed ^ 0x9e37_79b9_7f4a_7c15,
        }
    }

    /// Generates the next 64-bit pseudo-random integer.
    pub fn next_u64(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.state;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    /// Picks a uniform integer in `[lo, hi]` inclusive.
    pub fn range_i64(&mut self, lo: i64, hi: i64) -> i64 {
        if hi <= lo {
            return lo;
        }
        let span = lo.abs_diff(hi).saturating_add(1);
        let offset = i64::try_from(self.next_u64() % span).unwrap_or(0);
        lo.saturating_add(offset)
    }

    /// Picks a non-zero integer in `[lo, hi]`.
    pub fn nonzero_i64(&mut self, lo: i64, hi: i64) -> i64 {
        for _ in 0..16 {
            let val = self.range_i64(lo, hi);
            if val != 0 {
                return val;
            }
        }
        if hi >= 1 { 1 } else { -1 }
    }

    /// Picks an index in `0..len`.
    pub fn index(&mut self, len: usize) -> usize {
        if len <= 1 {
            return 0;
        }
        let raw = self.next_u64() % u64::try_from(len).unwrap_or(1);
        usize::try_from(raw).unwrap_or(0)
    }

    /// Picks one slice element deterministically.
    pub fn pick<'a, T>(&mut self, items: &'a [T]) -> Option<&'a T> {
        items.get(self.index(items.len()))
    }

    /// Picks a random boolean.
    pub fn coin(&mut self) -> bool {
        (self.next_u64() & 1) == 1
    }
}

/// Constructs a standard [`GeneratedGapCase`] with default solver options.
#[must_use]
pub fn make_case(
    tier: u8,
    topic: &'static str,
    subtopic: &'static str,
    pattern: &'static str,
    idx: usize,
    input: String,
) -> GeneratedGapCase {
    GeneratedGapCase {
        id: format!("t{tier}_{topic}_{idx:04}"),
        tier,
        topic: Cow::Borrowed(topic),
        subtopic: Cow::Borrowed(subtopic),
        pattern: Cow::Borrowed(pattern),
        input,
        target_var: None,
        system_vars: None,
        allow_complex: false,
        area_mode: false,
        method: None,
    }
}

/// Formats a signed linear expression `a*v + b` cleanly for protocol syntax.
#[must_use]
pub fn fmt_linear(a: i64, b: i64, v: &str) -> String {
    let lead = match a {
        0 => return b.to_string(),
        1 => v.to_owned(),
        -1 => format!("-{v}"),
        n => format!("{n}*{v}"),
    };
    if b == 0 {
        lead
    } else if b > 0 {
        format!("{lead}+{b}")
    } else {
        format!("{lead}{b}")
    }
}

/// Formats a signed quadratic `a*v^2 + b*v + c` cleanly for protocol syntax.
#[must_use]
pub fn fmt_quad(a: i64, b: i64, c: i64, v: &str) -> String {
    let mut parts = Vec::new();
    if a != 0 {
        parts.push(match a {
            1 => format!("{v}^2"),
            -1 => format!("-{v}^2"),
            n => format!("{n}*{v}^2"),
        });
    }
    if b != 0 {
        let term = match b {
            1 => v.to_owned(),
            -1 => format!("-{v}"),
            n => format!("{n}*{v}"),
        };
        if parts.is_empty() || b < 0 {
            parts.push(term);
        } else {
            parts.push(format!("+{term}"));
        }
    }
    if c != 0 || parts.is_empty() {
        if parts.is_empty() || c < 0 {
            parts.push(c.to_string());
        } else {
            parts.push(format!("+{c}"));
        }
    }
    parts.concat()
}

/// Formats a protocol fraction `frac({num},{den})`.
#[must_use]
pub fn frac(num: &str, den: &str) -> String {
    format!("frac({{{num}}},{{{den}}})")
}

/// Wraps a protocol body in `{...}`.
#[must_use]
pub fn wrap(body: &str) -> String {
    format!("{{{body}}}")
}

/// Returns all registered topic specifications across Tiers 1..=4.
#[must_use]
pub fn all_topics() -> Vec<GapTopicSpec> {
    let mut specs = Vec::new();
    specs.extend_from_slice(gap_tier1::TOPICS);
    specs.extend_from_slice(gap_tier2::TOPICS);
    specs.extend_from_slice(gap_tier3::TOPICS);
    specs.extend_from_slice(gap_tier4::TOPICS);
    specs
}

/// Generates a deterministic batch filtered by optional tier (`1..=4`) and topic name.
#[must_use]
pub fn generate_cases(
    seed: u64,
    tier_filter: Option<u8>,
    topic_filter: Option<&str>,
    per_topic: usize,
) -> Vec<GeneratedGapCase> {
    let mut out = Vec::new();
    for (topic_idx, spec) in all_topics().into_iter().enumerate() {
        if tier_filter.is_some_and(|t| spec.tier != t) {
            continue;
        }
        if topic_filter.is_some_and(|name| spec.topic != name) {
            continue;
        }
        let salt = u64::try_from(topic_idx)
            .unwrap_or(0)
            .wrapping_mul(0x517c_c1b7_2722_0a95);
        let mut rng = GapRng::new(seed ^ salt);
        for idx in 0..per_topic {
            out.push((spec.build)(&mut rng, idx));
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::{all_topics, generate_cases};

    #[test]
    fn generator_is_deterministic_and_covers_all_four_tiers() {
        assert_eq!(all_topics().len(), 16);
        let first = generate_cases(42, None, None, 3);
        let second = generate_cases(42, None, None, 3);
        assert_eq!(first.len(), 48);
        assert_eq!(
            first.iter().map(|c| &c.input).collect::<Vec<_>>(),
            second.iter().map(|c| &c.input).collect::<Vec<_>>()
        );
        for tier in 1..=4 {
            let sliced = generate_cases(42, Some(tier), None, 2);
            assert_eq!(sliced.len(), 8);
            assert!(sliced.iter().all(|c| c.tier == tier));
        }
        let filtered = generate_cases(7, None, Some("ode"), 4);
        assert_eq!(filtered.len(), 4);
        assert!(filtered.iter().all(|c| c.topic == "ode"));
    }
}
