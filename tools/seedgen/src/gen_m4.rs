//! M4 placeholder tier (`T7`: `100_000_000..=999_999_999`).
//!
//! Keeps seeds `0..=99_999_999` strictly immutable until Milestone 4 populates
//! series, matrices, complex numbers, combinatorics, conics, and ODEs here.

use crate::{GeneratedProblem, ProblemOpts, Tier, Topic, difficulty_score};

const M4_FAMILIES: &[&str] = &[
    "m4_series_convergence",
    "m4_matrix_operations",
    "m4_complex_numbers",
    "m4_combinatorics",
    "m4_conic_sections",
    "m4_function_properties",
    "m4_ode_first_order",
    "m4_ode_second_order",
];

/// Returns a deterministic `M4Pending` descriptor for any `T7` seed.
#[must_use]
pub fn generate_t7(seed: u64) -> GeneratedProblem {
    let idx = ((seed.saturating_sub(Tier::T7.start())) as usize) % M4_FAMILIES.len();
    GeneratedProblem {
        seed,
        tier: Tier::T7,
        difficulty_score: difficulty_score(seed),
        topic: Topic::M4Pending,
        subfamily: M4_FAMILIES[idx],
        protocol: String::new(),
        opts: ProblemOpts::default(),
        notes: Some("m4-pending"),
    }
}
