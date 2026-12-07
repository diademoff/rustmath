//! Additional `T7` M4 textbook families with independent planted truth.
//!
//! Truth values come from closed-form integer parameters only; nothing here
//! calls the solver, parser, or verifier.

use math_core::MethodId;
use math_core::ast::OdeForm;

use crate::families::helpers::VARS_NONE;
use crate::families::m4_matrix_vec::{mat_proto, matrix_case};
use crate::fmt_expr::wrap;
use crate::registry::{FamilySpec, GenCtx};
use crate::truth::{AnswerKind, BuiltCase, ExpectedOutcome, PlantedTruth};
use crate::types::{ProblemOpts, Tier, Topic};

/// Both added `T7` families.
pub const FAMILIES: &[FamilySpec] = &[
    FamilySpec {
        id: "m4_ode_linear_const_forcing",
        tier: Tier::T7,
        topic: Topic::Odes,
        difficulty_weight: 25,
        expected_methods: &[MethodId::OdeFirstOrder],
        tags: &[],
        allowed_vars: VARS_NONE,
        build: build_linear_const_forcing,
    },
    FamilySpec {
        id: "m4_matrix_inv_3x3",
        tier: Tier::T7,
        topic: Topic::Matrices,
        difficulty_weight: 45,
        expected_methods: &[MethodId::MatrixInverse],
        tags: &[],
        allowed_vars: VARS_NONE,
        build: build_matrix_inv_3x3,
    },
];

/// Formats `y' + a*y = b` for the linear integrating-factor class.
fn build_linear_const_forcing(ctx: &mut GenCtx) -> BuiltCase {
    // Cycle all 162 (coefficient, forcing) pairs so small local-seed batches stay diverse.
    let slot = ctx.local_seed % 162;
    let a = 1 + (slot % 9) as i64;
    let b = (slot / 9) as i64 - 9;
    let b = if b == 0 { 1 } else { b };
    let equation = format!("derivation_diff({{x}},{{y}})+{a}*y={b}");
    BuiltCase {
        protocol: wrap(&equation),
        opts: ProblemOpts::default(),
        expected: ExpectedOutcome::Solved(AnswerKind::Ode),
        truth: PlantedTruth::OdeExpect {
            form: OdeForm::Explicit,
            probes: Vec::new(),
            singular: Vec::new(),
            excluded: Vec::new(),
        },
        var: None,
        notes: None,
    }
}

/// Builds a 3x3 shear with determinant 1 and its exact integral inverse.
fn build_matrix_inv_3x3(ctx: &mut GenCtx) -> BuiltCase {
    let a = ctx.rng.range_i64(-3, 3);
    let b = ctx.rng.range_i64(-3, 3);
    let c = ctx.rng.range_i64(-3, 3);
    let (grid, inverse) = match ctx.local_seed % 2 {
        0 => (
            vec![vec![1, a, b], vec![0, 1, c], vec![0, 0, 1]],
            vec![vec![1, -a, a * c - b], vec![0, 1, -c], vec![0, 0, 1]],
        ),
        _ => (
            vec![vec![1, 0, 0], vec![a, 1, 0], vec![b, c, 1]],
            vec![vec![1, 0, 0], vec![-a, 1, 0], vec![a * c - b, -c, 1]],
        ),
    };
    let values = inverse
        .iter()
        .map(|row| row.iter().map(|&v| v as f64).collect())
        .collect();
    matrix_case(mat_proto(&grid), values, Some("matrix_inverse"))
}
