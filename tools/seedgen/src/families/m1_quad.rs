//! M1 `T2` (`1_000..=9_999`) families: quadratic equations (integer, rational, surd, no-real).

use math_core::MethodId;

use crate::families::helpers::{VARS_SINGLE, double_root, roots_sorted};
use crate::fmt_expr::{linear, quadratic, wrap};
use crate::registry::{FamilySpec, GenCtx, Tag};
use crate::truth::{AnswerKind, BuiltCase, ExpectedOutcome, PlantedTruth};
use crate::types::{Tier, Topic};

const M_QUAD_BOTH: &[MethodId] = &[
    MethodId::QuadraticFactoring,
    MethodId::QuadraticFormula,
    MethodId::QuadraticVieta,
    MethodId::QuadraticCompletingSquare,
];
const M_QUAD_FORMULA: &[MethodId] = &[
    MethodId::QuadraticFormula,
    MethodId::QuadraticCompletingSquare,
];

/// All `T2` M1 quadratic-equation families.
pub const FAMILIES: &[FamilySpec] = &[
    FamilySpec {
        id: "m1_quad_monic",
        tier: Tier::T2,
        topic: Topic::Quadratic,
        difficulty_weight: 10,
        expected_methods: M_QUAD_BOTH,
        tags: &[],
        allowed_vars: VARS_SINGLE,
        build: build_monic,
    },
    FamilySpec {
        id: "m1_quad_double_root",
        tier: Tier::T2,
        topic: Topic::Quadratic,
        difficulty_weight: 15,
        expected_methods: M_QUAD_BOTH,
        tags: &[],
        allowed_vars: VARS_SINGLE,
        build: build_double_root,
    },
    FamilySpec {
        id: "m1_quad_rational",
        tier: Tier::T2,
        topic: Topic::Quadratic,
        difficulty_weight: 20,
        expected_methods: M_QUAD_BOTH,
        tags: &[],
        allowed_vars: VARS_SINGLE,
        build: build_rational,
    },
    FamilySpec {
        id: "m1_quad_irrational",
        tier: Tier::T2,
        topic: Topic::Quadratic,
        difficulty_weight: 30,
        expected_methods: M_QUAD_FORMULA,
        tags: &[],
        allowed_vars: VARS_SINGLE,
        build: build_irrational,
    },
    FamilySpec {
        id: "m1_quad_no_real",
        tier: Tier::T2,
        topic: Topic::Quadratic,
        difficulty_weight: 40,
        expected_methods: M_QUAD_FORMULA,
        tags: &[Tag::NoSolution],
        allowed_vars: VARS_SINGLE,
        build: build_no_real,
    },
    FamilySpec {
        id: "m1_quad_unnormalized",
        tier: Tier::T2,
        topic: Topic::Quadratic,
        difficulty_weight: 50,
        expected_methods: M_QUAD_BOTH,
        tags: &[],
        allowed_vars: VARS_SINGLE,
        build: build_unnormalized,
    },
];

fn quad_roots_case(body: &str, var: &'static str, truth: PlantedTruth) -> BuiltCase {
    BuiltCase {
        protocol: wrap(body),
        opts: Default::default(),
        expected: ExpectedOutcome::Solved(AnswerKind::RootSet),
        truth,
        var: Some(var),
        notes: None,
    }
}

fn build_monic(ctx: &mut GenCtx) -> BuiltCase {
    let max_r = ctx.scaled(12, 20);
    let r1 = ctx.rng.nonzero_i64(-max_r, max_r);
    let r2 = ctx.rng.nonzero_i64(-max_r, max_r);
    let body = format!("{}=0", quadratic(1, -(r1 + r2), r1 * r2, ctx.var));
    let truth = if r1 == r2 {
        double_root(r1 as f64)
    } else {
        roots_sorted(vec![r1 as f64, r2 as f64])
    };
    quad_roots_case(&body, ctx.var, truth)
}

fn build_double_root(ctx: &mut GenCtx) -> BuiltCase {
    let max_c = ctx.scaled(6, 12);
    let a = ctx.rng.nonzero_i64(-3, 3);
    let p = ctx.rng.range_i64(1, 3);
    let q = ctx.rng.nonzero_i64(-max_c, max_c);
    // a*(p*v - q)^2 = (a*p^2)*v^2 - (2*a*p*q)*v + a*q^2 = 0.
    let body = format!(
        "{}=0",
        quadratic(a * p * p, -2 * a * p * q, a * q * q, ctx.var)
    );
    quad_roots_case(&body, ctx.var, double_root(q as f64 / p as f64))
}

fn build_rational(ctx: &mut GenCtx) -> BuiltCase {
    let max_c = ctx.scaled(5, 9);
    let p1 = ctx.rng.range_i64(2, 5);
    let q1 = ctx.rng.nonzero_i64(-max_c, max_c);
    let p2 = ctx.rng.range_i64(1, 4);
    let q2 = ctx.rng.nonzero_i64(-max_c, max_c);
    let a = p1 * p2;
    let b = -(p1 * q2 + p2 * q1);
    let c = q1 * q2;
    let body = format!("{}=0", quadratic(a, b, c, ctx.var));
    let truth = if q1 * p2 == q2 * p1 {
        double_root(q1 as f64 / p1 as f64)
    } else {
        roots_sorted(vec![q1 as f64 / p1 as f64, q2 as f64 / p2 as f64])
    };
    quad_roots_case(&body, ctx.var, truth)
}

fn build_irrational(ctx: &mut GenCtx) -> BuiltCase {
    let max_c = ctx.scaled(9, 15);
    let a = ctx.rng.range_i64(1, 3);
    let b = ctx.rng.nonzero_i64(-max_c, max_c);
    let mut c = -ctx.rng.range_i64(1, max_c);
    let disc = (b * b - 4 * a * c) as u64;
    let isq = disc.isqrt();
    if isq * isq == disc {
        c -= 1;
    }
    let final_disc = (b * b - 4 * a * c) as f64;
    let sqrt_d = final_disc.sqrt();
    let denom = (2 * a) as f64;
    let r1 = (-b as f64 - sqrt_d) / denom;
    let r2 = (-b as f64 + sqrt_d) / denom;
    let body = format!("{}=0", quadratic(a, b, c, ctx.var));
    quad_roots_case(&body, ctx.var, roots_sorted(vec![r1, r2]))
}

fn build_no_real(ctx: &mut GenCtx) -> BuiltCase {
    let max_c = ctx.scaled(5, 9);
    let a = ctx.rng.range_i64(1, 4);
    let b = ctx.rng.range_i64(-max_c, max_c);
    let min_c = (b * b) / (4 * a) + 1;
    let c = min_c + ctx.rng.range_i64(0, 5);
    BuiltCase {
        protocol: wrap(&format!("{}=0", quadratic(a, b, c, ctx.var))),
        opts: Default::default(),
        expected: ExpectedOutcome::NoSolution,
        truth: PlantedTruth::StructuralOnly,
        var: Some(ctx.var),
        notes: Some("no-solution"),
    }
}

fn build_unnormalized(ctx: &mut GenCtx) -> BuiltCase {
    let max_c = ctx.scaled(5, 9);
    let r1 = ctx.rng.nonzero_i64(-max_c, max_c);
    let r2 = ctx.rng.nonzero_i64(-max_c, max_c);
    let a = ctx.rng.range_i64(2, 4);
    let d = ctx.rng.nonzero_i64(-max_c, max_c);
    let e = ctx.rng.nonzero_i64(-max_c, max_c);
    let b = d - a * (r1 + r2);
    let c = e + a * r1 * r2;
    let rhs = linear(d, e, ctx.var);
    let body = format!("{}={rhs}", quadratic(a, b, c, ctx.var));
    let truth = if r1 == r2 {
        double_root(r1 as f64)
    } else {
        roots_sorted(vec![r1 as f64, r2 as f64])
    };
    quad_roots_case(&body, ctx.var, truth)
}
