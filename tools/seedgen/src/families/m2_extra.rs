//! M2 `T3`/`T4` families: exponential quadratics, two-term radicals, and
//! even-multiplicity polynomial inequalities.

use math_core::MethodId;

use crate::families::helpers::{VARS_SINGLE, ineq_truth, roots_sorted};
use crate::fmt_expr::{linear, wrap};
use crate::registry::{FamilySpec, GenCtx, Tag};
use crate::truth::{AnswerKind, BuiltCase, ExpectedOutcome};
use crate::types::{Tier, Topic};

/// Exponential substitution reserves `t`, so only `x` and `s` are valid axes here.
const EXP_VARS: &[&str] = &["x", "s"];

/// M2 supplemental families.
pub const FAMILIES: &[FamilySpec] = &[
    FamilySpec {
        id: "m2_eq_exp_quad",
        tier: Tier::T3,
        topic: Topic::AlgebraEquations,
        difficulty_weight: 82,
        expected_methods: &[MethodId::ExponentialEqStandard],
        tags: &[],
        allowed_vars: EXP_VARS,
        build: build_exp_quad,
    },
    FamilySpec {
        id: "m2_eq_radical_two",
        tier: Tier::T3,
        topic: Topic::AlgebraEquations,
        difficulty_weight: 62,
        expected_methods: &[MethodId::RadicalEqIsolateSquare],
        tags: &[Tag::ExtraneousRoot],
        allowed_vars: VARS_SINGLE,
        build: build_radical_two,
    },
    FamilySpec {
        id: "m2_ineq_even_mult",
        tier: Tier::T4,
        topic: Topic::Inequalities,
        difficulty_weight: 26,
        expected_methods: &[MethodId::InequalitySignChart],
        tags: &[],
        allowed_vars: VARS_SINGLE,
        build: build_ineq_even_mult,
    },
];

fn build_exp_quad(ctx: &mut GenCtx) -> BuiltCase {
    let base = *ctx.rng.pick(&[2_i64, 3]).unwrap_or(&2);
    let first = ctx.rng.range_i64(1, 3);
    let mut second = ctx.rng.range_i64(1, 3);
    if second == first {
        second = if first == 3 { 1 } else { first + 1 };
    }
    let p = base.pow(u32::try_from(first).unwrap_or(1));
    let q = base.pow(u32::try_from(second).unwrap_or(1));
    let square = base * base;
    let mid = -(p + q);
    let scale = ctx.rng.range_i64(2, 200);
    let body = format!(
        "{scale}*({square}^{var}{mid}*{base}^{var}+{d})=0",
        var = ctx.var,
        d = p * q
    );
    BuiltCase {
        protocol: wrap(&body),
        opts: Default::default(),
        expected: ExpectedOutcome::Solved(AnswerKind::RootSet),
        truth: roots_sorted(vec![first as f64, second as f64]),
        var: Some(ctx.var),
        notes: None,
    }
}

fn build_radical_two(ctx: &mut GenCtx) -> BuiltCase {
    let a = ctx.rng.range_i64(1, 12);
    let k = ctx.rng.range_i64(1, 6);
    let coeff = ctx.rng.range_i64(1, 5);
    let rhs = coeff * k * k + k + coeff * a;
    let root = (k * k + a) as f64;
    let lhs = if coeff == 1 {
        ctx.var.to_owned()
    } else {
        format!("{coeff}*{}", ctx.var)
    };
    let body = format!("{lhs}+root2({{{}}})={rhs}", linear(1, -a, ctx.var));
    BuiltCase {
        protocol: wrap(&body),
        opts: Default::default(),
        expected: ExpectedOutcome::Solved(AnswerKind::RootSet),
        truth: roots_sorted(vec![root]),
        var: Some(ctx.var),
        notes: Some("extraneous-root"),
    }
}

fn build_ineq_even_mult(ctx: &mut GenCtx) -> BuiltCase {
    let a = ctx.rng.range_i64(1, 20);
    let b = a + ctx.rng.range_i64(1, 10);
    let body = match ctx.rng.range_usize(0, 2) {
        0 => {
            let op = if ctx.rng.chance(50) { ">=" } else { ">" };
            let inc = op == ">=";
            let bounds = vec![(a as f64, inc), (b as f64, inc)];
            let holds = move |x: f64| {
                let value = (x - a as f64) * (x - b as f64).powi(2);
                if inc { value >= 0.0 } else { value > 0.0 }
            };
            let body = format!("({0}-{a})*({0}-{b})^2{op}0", ctx.var);
            (body, ineq_truth(bounds, holds))
        }
        1 => {
            let body = format!("({0}-{a})^2*({0}-{b})^2>0", ctx.var);
            let holds = move |x: f64| (x - a as f64).powi(2) * (x - b as f64).powi(2) > 0.0;
            (
                body,
                ineq_truth(vec![(a as f64, false), (b as f64, false)], holds),
            )
        }
        _ => {
            let body = format!("({0}-{a})^2*({0}-{b})^2<=0", ctx.var);
            let holds = move |x: f64| (x - a as f64).powi(2) * (x - b as f64).powi(2) <= 0.0;
            (
                body,
                ineq_truth(vec![(a as f64, true), (b as f64, true)], holds),
            )
        }
    };
    BuiltCase {
        protocol: wrap(&body.0),
        opts: Default::default(),
        expected: ExpectedOutcome::Solved(AnswerKind::IntervalSet),
        truth: body.1,
        var: Some(ctx.var),
        notes: None,
    }
}
