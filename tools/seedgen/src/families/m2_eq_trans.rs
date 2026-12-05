//! M2 `T3` transcendental and absolute-value equation families.

use math_core::MethodId;

use crate::families::helpers::{VARS_SINGLE, roots_sorted};
use crate::fmt_expr::{linear, paren_linear, wrap};
use crate::registry::{FamilySpec, GenCtx, Tag};
use crate::truth::{AnswerKind, BuiltCase, ExpectedOutcome, PlantedTruth};
use crate::types::{Tier, Topic};

/// `T3` M2 abs, exponential, and logarithmic equation families.
pub const FAMILIES: &[FamilySpec] = &[
    FamilySpec {
        id: "m2_eq_abs",
        tier: Tier::T3,
        topic: Topic::AlgebraEquations,
        difficulty_weight: 70,
        expected_methods: &[MethodId::AbsoluteEqSplit],
        tags: &[Tag::NoSolution],
        allowed_vars: VARS_SINGLE,
        build: build_abs,
    },
    FamilySpec {
        id: "m2_eq_exp_log",
        tier: Tier::T3,
        topic: Topic::AlgebraEquations,
        difficulty_weight: 80,
        expected_methods: &[
            MethodId::ExponentialEqStandard,
            MethodId::LogarithmicEqStandard,
        ],
        tags: &[],
        allowed_vars: VARS_SINGLE,
        build: build_exp_log,
    },
];

fn build_abs(ctx: &mut GenCtx) -> BuiltCase {
    let max_c = ctx.scaled(5, 10);
    let a = ctx.rng.range_i64(1, 4);
    let b = ctx.rng.nonzero_i64(-max_c, max_c);
    if ctx.rng.chance(15) {
        let neg = -ctx.rng.range_i64(1, 6);
        return BuiltCase {
            protocol: wrap(&format!("abs({{{}}})={neg}", linear(a, b, ctx.var))),
            opts: Default::default(),
            expected: ExpectedOutcome::NoSolution,
            truth: PlantedTruth::StructuralOnly,
            var: Some(ctx.var),
            notes: Some("no-solution"),
        };
    }
    if ctx.rng.chance(45) {
        let c = ctx.rng.range_i64(1, 4);
        let mut d = ctx.rng.nonzero_i64(-max_c, max_c);
        if a == c && b == d {
            d += if d >= 0 { 1 } else { -1 };
        }
        let mut vals = vec![-(b + d) as f64 / (a + c) as f64];
        if a != c {
            vals.push((d - b) as f64 / (a - c) as f64);
        }
        let body = format!(
            "abs({{{}}})=abs({{{}}})",
            linear(a, b, ctx.var),
            linear(c, d, ctx.var)
        );
        return BuiltCase {
            protocol: wrap(&body),
            opts: Default::default(),
            expected: ExpectedOutcome::Solved(AnswerKind::RootSet),
            truth: roots_sorted(vals),
            var: Some(ctx.var),
            notes: None,
        };
    }
    let rhs = ctx.rng.range_i64(0, max_c);
    let vals = if rhs == 0 {
        vec![-b as f64 / a as f64]
    } else {
        vec![(-b - rhs) as f64 / a as f64, (-b + rhs) as f64 / a as f64]
    };
    BuiltCase {
        protocol: wrap(&format!("abs({{{}}})={rhs}", linear(a, b, ctx.var))),
        opts: Default::default(),
        expected: ExpectedOutcome::Solved(AnswerKind::RootSet),
        truth: roots_sorted(vals),
        var: Some(ctx.var),
        notes: None,
    }
}

fn build_exp_log(ctx: &mut GenCtx) -> BuiltCase {
    let max_c = ctx.scaled(5, 10);
    let bases = [2_i64, 3, 5];
    match ctx.rng.range_usize(0, 2) {
        0 => {
            let base = *ctx.rng.pick(&bases).unwrap_or(&2);
            let exp = ctx.rng.range_i64(1, 3);
            let rhs = base.pow(exp as u32);
            let shift = ctx.rng.range_i64(-max_c, max_c);
            let body = format!("{base}^{}={rhs}", paren_linear(1, shift, ctx.var));
            BuiltCase {
                protocol: wrap(&body),
                opts: Default::default(),
                expected: ExpectedOutcome::Solved(AnswerKind::RootSet),
                truth: roots_sorted(vec![(exp - shift) as f64]),
                var: Some(ctx.var),
                notes: None,
            }
        }
        1 => {
            let a = ctx.rng.range_i64(1, 4);
            let b = ctx.rng.range_i64(-max_c, max_c);
            let rhs = ctx.rng.range_i64(0, 3);
            let body = format!("ln({{{}}})={rhs}", linear(a, b, ctx.var));
            let root = ((rhs as f64).exp() - b as f64) / a as f64;
            BuiltCase {
                protocol: wrap(&body),
                opts: Default::default(),
                expected: ExpectedOutcome::Solved(AnswerKind::RootSet),
                truth: roots_sorted(vec![root]),
                var: Some(ctx.var),
                notes: None,
            }
        }
        _ => {
            let base = *ctx.rng.pick(&bases).unwrap_or(&2);
            let b = ctx.rng.range_i64(-max_c, max_c);
            let rhs = ctx.rng.range_i64(1, 3);
            let body = format!("log({{{}}},{{{base}}})={rhs}", linear(1, b, ctx.var));
            let root = (base.pow(rhs as u32) - b) as f64;
            BuiltCase {
                protocol: wrap(&body),
                opts: Default::default(),
                expected: ExpectedOutcome::Solved(AnswerKind::RootSet),
                truth: roots_sorted(vec![root]),
                var: Some(ctx.var),
                notes: None,
            }
        }
    }
}
