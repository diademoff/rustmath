//! `T7` M4 vector families with independent planted truth.
//!
//! Every entry below is derived from integer generator parameters with exact
//! integer arithmetic; nothing here calls the solver, parser, or verifier.

use math_core::MethodId;

use crate::families::helpers::VARS_NONE;
use crate::families::m4_matrix_vec::{mat_proto, matrix_case};
use crate::registry::{FamilySpec, GenCtx};
use crate::truth::BuiltCase;
use crate::types::{Tier, Topic};

/// All `T7` vector families.
pub const FAMILIES: &[FamilySpec] = &[
    FamilySpec {
        id: "m4_vector_dot",
        tier: Tier::T7,
        topic: Topic::Matrices,
        difficulty_weight: 70,
        expected_methods: &[MethodId::VectorOps],
        tags: &[],
        allowed_vars: VARS_NONE,
        build: build_dot,
    },
    FamilySpec {
        id: "m4_vector_cross_norm",
        tier: Tier::T7,
        topic: Topic::Matrices,
        difficulty_weight: 80,
        expected_methods: &[MethodId::VectorOps],
        tags: &[],
        allowed_vars: VARS_NONE,
        build: build_cross_norm,
    },
];

fn build_dot(ctx: &mut GenCtx) -> BuiltCase {
    let len = if ctx.local_seed.is_multiple_of(2) {
        2
    } else {
        4
    };
    let (left, right): (Vec<i64>, Vec<i64>) = (
        (0..len).map(|_| ctx.rng.range_i64(-5, 5)).collect(),
        (0..len).map(|_| ctx.rng.range_i64(-5, 5)).collect(),
    );
    let dot: i64 = left.iter().zip(&right).map(|(&a, &b)| a * b).sum();
    matrix_case(
        format!("{}*{}", mat_proto(&[left]), mat_proto(&[right])),
        vec![vec![dot as f64]],
        Some("vector_ops"),
    )
}

fn build_cross_norm(ctx: &mut GenCtx) -> BuiltCase {
    if ctx.local_seed.is_multiple_of(2) {
        let (left, right): (Vec<i64>, Vec<i64>) = (
            (0..3).map(|_| ctx.rng.range_i64(-4, 4)).collect(),
            (0..3).map(|_| ctx.rng.range_i64(-4, 4)).collect(),
        );
        let cross = [
            left[1] * right[2] - left[2] * right[1],
            left[2] * right[0] - left[0] * right[2],
            left[0] * right[1] - left[1] * right[0],
        ];
        let values = cross.into_iter().map(|v| vec![v as f64]).collect();
        matrix_case(
            format!("{}*{}", mat_proto(&[left]), mat_proto(&[right])),
            values,
            Some("vector_ops"),
        )
    } else {
        let col: Vec<i64> = (0..3).map(|_| ctx.rng.range_i64(-6, 6)).collect();
        let norm = col.iter().map(|&v| (v * v) as f64).sum::<f64>().sqrt();
        let column: Vec<Vec<i64>> = col.iter().map(|&v| vec![v]).collect();
        matrix_case(
            format!("abs({{{}}})", mat_proto(&column)),
            vec![vec![norm]],
            Some("vector_ops"),
        )
    }
}
