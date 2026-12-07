//! M1 `T1` (`100..=999`) families: linear equations, identities, and contradictions.

use math_core::MethodId;

use crate::families::helpers::{VARS_SINGLE, roots_sorted};
use crate::fmt_expr::{frac, linear, wrap};
use crate::registry::{FamilySpec, GenCtx, Tag};
use crate::truth::{AnswerKind, BuiltCase, ExpectedOutcome, PlantedTruth};
use crate::types::{Tier, Topic};

const M_LINEAR: &[MethodId] = &[MethodId::LinearStandard];

/// All `T1` M1 linear-equation families.
pub const FAMILIES: &[FamilySpec] = &[
    FamilySpec {
        id: "m1_linear_one_step",
        tier: Tier::T1,
        topic: Topic::Linear,
        difficulty_weight: 10,
        expected_methods: M_LINEAR,
        tags: &[],
        allowed_vars: VARS_SINGLE,
        build: build_one_step,
    },
    FamilySpec {
        id: "m1_linear_two_step",
        tier: Tier::T1,
        topic: Topic::Linear,
        difficulty_weight: 20,
        expected_methods: M_LINEAR,
        tags: &[],
        allowed_vars: VARS_SINGLE,
        build: build_two_step,
    },
    FamilySpec {
        id: "m1_linear_both_sides",
        tier: Tier::T1,
        topic: Topic::Linear,
        difficulty_weight: 30,
        expected_methods: M_LINEAR,
        tags: &[],
        allowed_vars: VARS_SINGLE,
        build: build_both_sides,
    },
    FamilySpec {
        id: "m1_linear_distributive",
        tier: Tier::T1,
        topic: Topic::Linear,
        difficulty_weight: 40,
        expected_methods: M_LINEAR,
        tags: &[],
        allowed_vars: VARS_SINGLE,
        build: build_distributive,
    },
    FamilySpec {
        id: "m1_linear_frac_edge",
        tier: Tier::T1,
        topic: Topic::Linear,
        difficulty_weight: 50,
        expected_methods: M_LINEAR,
        tags: &[Tag::Identity, Tag::NoSolution],
        allowed_vars: VARS_SINGLE,
        build: build_frac_edge,
    },
    FamilySpec {
        id: "m1_linear_nested_parens",
        tier: Tier::T1,
        topic: Topic::Linear,
        difficulty_weight: 45,
        expected_methods: M_LINEAR,
        tags: &[],
        allowed_vars: VARS_SINGLE,
        build: build_nested_parens,
    },
];

fn root_case(body: &str, var: &'static str, root: f64) -> BuiltCase {
    BuiltCase {
        protocol: wrap(body),
        opts: Default::default(),
        expected: ExpectedOutcome::Solved(AnswerKind::RootSet),
        truth: roots_sorted(vec![root]),
        var: Some(var),
        notes: None,
    }
}

fn build_one_step(ctx: &mut GenCtx) -> BuiltCase {
    let max_n = ctx.scaled(12, 24);
    let a = ctx.rng.nonzero_i64(-max_n, max_n);
    let b = ctx.rng.range_i64(-max_n, max_n);
    let body = format!("{}={b}", linear(1, a, ctx.var));
    root_case(&body, ctx.var, (b - a) as f64)
}

fn build_two_step(ctx: &mut GenCtx) -> BuiltCase {
    let max_n = ctx.scaled(10, 20);
    let a = ctx.rng.range_i64(2, (max_n / 2).max(5));
    let b = ctx.rng.nonzero_i64(-max_n, max_n);
    let c = if ctx.rng.chance(30) {
        0
    } else {
        ctx.rng.range_i64(-max_n, max_n)
    };
    let body = format!("{}={c}", linear(a, b, ctx.var));
    root_case(&body, ctx.var, (c - b) as f64 / a as f64)
}

fn build_both_sides(ctx: &mut GenCtx) -> BuiltCase {
    let max_n = ctx.scaled(8, 18);
    let a = ctx.rng.nonzero_i64(-max_n, max_n);
    let mut c = ctx.rng.nonzero_i64(-max_n, max_n);
    if c == a {
        c = if a > 0 { -a } else { a + 2 };
    }
    let b = ctx.rng.nonzero_i64(-max_n, max_n);
    let d = ctx.rng.range_i64(-max_n, max_n);
    let body = format!("{}={}", linear(a, b, ctx.var), linear(c, d, ctx.var));
    root_case(&body, ctx.var, (d - b) as f64 / (a - c) as f64)
}

fn build_distributive(ctx: &mut GenCtx) -> BuiltCase {
    let max_n = ctx.scaled(5, 11);
    let a = ctx.rng.range_i64(2, max_n.max(4));
    let b = ctx.rng.nonzero_i64(-4, 5);
    let c = ctx.rng.nonzero_i64(-max_n, max_n);
    let d = ctx.rng.range_i64(2, max_n.max(4));
    let mut e = ctx.rng.nonzero_i64(-4, 5);
    if a * b == d * e {
        e = -e;
    }
    let f = ctx.rng.nonzero_i64(-max_n, max_n);
    let body = format!(
        "{a}*({})={d}*({})",
        linear(b, c, ctx.var),
        linear(e, f, ctx.var)
    );
    let root = (d * f - a * c) as f64 / (a * b - d * e) as f64;
    root_case(&body, ctx.var, root)
}

fn build_frac_edge(ctx: &mut GenCtx) -> BuiltCase {
    let max_n = ctx.scaled(6, 14);
    let roll = ctx.rng.range_usize(0, 9);
    let a = ctx.rng.range_i64(2, max_n.max(5));
    let b = ctx.rng.nonzero_i64(-max_n, max_n);
    if roll == 0 {
        let lhs = linear(a, b, ctx.var);
        return BuiltCase {
            protocol: wrap(&format!("{lhs}={lhs}")),
            opts: Default::default(),
            expected: ExpectedOutcome::Identity,
            truth: PlantedTruth::StructuralOnly,
            var: Some(ctx.var),
            notes: Some("identity"),
        };
    }
    if roll == 1 {
        let shift = ctx.rng.range_i64(1, 7);
        let lhs = linear(a, b, ctx.var);
        let rhs = linear(a, b + shift, ctx.var);
        return BuiltCase {
            protocol: wrap(&format!("{lhs}={rhs}")),
            opts: Default::default(),
            expected: ExpectedOutcome::NoSolution,
            truth: PlantedTruth::StructuralOnly,
            var: Some(ctx.var),
            notes: Some("no-solution"),
        };
    }
    let d = ctx.rng.range_i64(2, 7);
    let rhs = ctx.rng.nonzero_i64(-max_n, max_n);
    let lhs = frac(&linear(a, b, ctx.var), &d.to_string());
    let root = (rhs * d - b) as f64 / a as f64;
    root_case(&format!("{lhs}={rhs}"), ctx.var, root)
}

fn build_nested_parens(ctx: &mut GenCtx) -> BuiltCase {
    let max_n = ctx.scaled(4, 9);
    let root = ctx.rng.nonzero_i64(-max_n, max_n);
    let outer = ctx.rng.nonzero_i64(-5, 5);
    let inner = ctx.rng.range_i64(2, max_n.max(3));
    let shift = ctx.rng.nonzero_i64(-max_n, max_n);
    let cut = ctx.rng.range_i64(1, max_n.max(2));
    let slope = outer * inner + ctx.rng.range_i64(1, 5);
    let inner_value = inner * root + shift - cut;
    let offset = outer * inner_value - slope * root;
    let lhs = format!("{outer}*(({}) - {cut})", linear(inner, shift, ctx.var));
    let rhs = linear(slope, offset, ctx.var);
    root_case(&format!("{lhs}={rhs}"), ctx.var, root as f64)
}
