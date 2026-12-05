//! M4 reserved placeholder tier (`T7`: `100_000_000..=999_999_999`).

use crate::families::helpers::VARS_NONE;
use crate::registry::{FamilySpec, GenCtx, Tag};
use crate::truth::{BuiltCase, ExpectedOutcome, PlantedTruth};
use crate::types::{Tier, Topic};

const PENDING_TAGS: &[Tag] = &[Tag::Pending, Tag::BoundedSpace];

fn build_pending(_ctx: &mut GenCtx) -> BuiltCase {
    BuiltCase {
        protocol: String::new(),
        opts: Default::default(),
        expected: ExpectedOutcome::Pending,
        truth: PlantedTruth::StructuralOnly,
        var: None,
        notes: Some("m4-pending"),
    }
}

macro_rules! pending_slot {
    ($id:literal, $weight:literal) => {
        FamilySpec {
            id: $id,
            tier: Tier::T7,
            topic: Topic::M4Pending,
            difficulty_weight: $weight,
            expected_methods: &[],
            tags: PENDING_TAGS,
            allowed_vars: VARS_NONE,
            build: build_pending,
        }
    };
}

/// Eight reserved M4 placeholder families (series, matrices, complex, combinatorics, conics, ODEs).
pub const FAMILIES: &[FamilySpec] = &[
    pending_slot!("m4_series_convergence", 10),
    pending_slot!("m4_matrix_operations", 20),
    pending_slot!("m4_complex_numbers", 30),
    pending_slot!("m4_combinatorics", 40),
    pending_slot!("m4_conic_sections", 50),
    pending_slot!("m4_function_properties", 60),
    pending_slot!("m4_ode_first_order", 70),
    pending_slot!("m4_ode_second_order", 80),
];
