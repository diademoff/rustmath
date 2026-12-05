//! M2 `T3` polynomial & rational expression simplification families.

use math_core::MethodId;

use crate::families::helpers::{VARS_SINGLE, expr_probes};
use crate::fmt_expr::{frac, linear, quadratic, wrap};
use crate::registry::{FamilySpec, GenCtx};
use crate::truth::{AnswerKind, BuiltCase, ExpectedOutcome};
use crate::types::{Tier, Topic};

const PROBE_PTS: &[f64] = &[-2.37, -0.61, 0.37, 1.71, 3.29];

/// `T3` M2 expression families.
pub const FAMILIES: &[FamilySpec] = &[
    FamilySpec {
        id: "m2_poly_expand",
        tier: Tier::T3,
        topic: Topic::Polynomials,
        difficulty_weight: 10,
        expected_methods: &[MethodId::PolyStandard],
        tags: &[],
        allowed_vars: VARS_SINGLE,
        build: build_poly_expand,
    },
    FamilySpec {
        id: "m2_poly_factor",
        tier: Tier::T3,
        topic: Topic::Polynomials,
        difficulty_weight: 20,
        expected_methods: &[MethodId::PolyStandard, MethodId::PolyFactoring],
        tags: &[],
        allowed_vars: VARS_SINGLE,
        build: build_poly_factor,
    },
    FamilySpec {
        id: "m2_rational_simplify",
        tier: Tier::T3,
        topic: Topic::Polynomials,
        difficulty_weight: 30,
        expected_methods: &[MethodId::RationalStandard],
        tags: &[],
        allowed_vars: VARS_SINGLE,
        build: build_rational_simplify,
    },
];

fn build_poly_expand(ctx: &mut GenCtx) -> BuiltCase {
    let max_c = ctx.scaled(5, 9);
    let a = ctx.rng.range_i64(1, 4);
    let b = ctx.rng.nonzero_i64(-max_c, max_c);
    let c = ctx.rng.range_i64(1, 4);
    let d = ctx.rng.nonzero_i64(-max_c, max_c);
    let (body, truth) = if ctx.rng.chance(35) {
        let body = format!("({})^2", linear(a, b, ctx.var));
        let truth = expr_probes(PROBE_PTS, |x| {
            let v = a as f64 * x + b as f64;
            v * v
        });
        (body, truth)
    } else {
        let body = format!("({})*({})", linear(a, b, ctx.var), linear(c, d, ctx.var));
        let truth = expr_probes(PROBE_PTS, |x| {
            (a as f64 * x + b as f64) * (c as f64 * x + d as f64)
        });
        (body, truth)
    };
    BuiltCase {
        protocol: wrap(&body),
        opts: Default::default(),
        expected: ExpectedOutcome::Solved(AnswerKind::Expr),
        truth,
        var: Some(ctx.var),
        notes: None,
    }
}

fn build_poly_factor(ctx: &mut GenCtx) -> BuiltCase {
    let max_c = ctx.scaled(10, 16);
    let (body, a, b, c) = if ctx.rng.chance(15) {
        let k = ctx.rng.range_i64(2, max_c);
        let lead = ctx.rng.range_i64(1, 5);
        let c = -(lead * lead * k * k);
        (quadratic(lead * lead, 0, c, ctx.var), lead * lead, 0, c)
    } else {
        let r1 = ctx.rng.nonzero_i64(-max_c, max_c);
        let r2 = ctx.rng.nonzero_i64(-max_c, max_c);
        let a = ctx.rng.range_i64(1, 4);
        let b = -a * (r1 + r2);
        let c = a * r1 * r2;
        (quadratic(a, b, c, ctx.var), a, b, c)
    };
    let truth = expr_probes(PROBE_PTS, |x| a as f64 * x * x + b as f64 * x + c as f64);
    BuiltCase {
        protocol: wrap(&body),
        opts: Default::default(),
        expected: ExpectedOutcome::Solved(AnswerKind::Expr),
        truth,
        var: Some(ctx.var),
        notes: None,
    }
}

fn build_rational_simplify(ctx: &mut GenCtx) -> BuiltCase {
    let max_c = ctx.scaled(5, 9);
    let r1 = ctx.rng.nonzero_i64(-max_c, max_c);
    let r2 = ctx.rng.nonzero_i64(-max_c, max_c);
    let mut r3 = ctx.rng.nonzero_i64(-max_c, max_c);
    if r3 == r2 {
        r3 = -r2;
    }
    let num = quadratic(1, -(r1 + r2), r1 * r2, ctx.var);
    let den = quadratic(1, -(r1 + r3), r1 * r3, ctx.var);
    // Non-integer probes stay >= 0.29 away from integer poles r1, r3.
    let truth = expr_probes(PROBE_PTS, |x| (x - r2 as f64) / (x - r3 as f64));
    BuiltCase {
        protocol: wrap(&frac(&num, &den)),
        opts: Default::default(),
        expected: ExpectedOutcome::Solved(AnswerKind::Expr),
        truth,
        var: Some(ctx.var),
        notes: None,
    }
}
