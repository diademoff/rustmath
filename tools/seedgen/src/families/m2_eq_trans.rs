//! M2 `T3` transcendental and absolute-value equation families.

use math_core::MethodId;

use crate::families::helpers::{VARS_SINGLE, roots_sorted};
use crate::fmt_expr::{frac, linear, paren_linear, wrap};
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
    FamilySpec {
        id: "m2_eq_exp_ext",
        tier: Tier::T3,
        topic: Topic::AlgebraEquations,
        difficulty_weight: 84,
        expected_methods: &[MethodId::ExponentialEqStandard],
        tags: &[Tag::NoSolution],
        allowed_vars: VARS_SINGLE,
        build: build_exp_ext,
    },
    FamilySpec {
        id: "m2_eq_log_ext",
        tier: Tier::T3,
        topic: Topic::AlgebraEquations,
        difficulty_weight: 88,
        expected_methods: &[MethodId::LogarithmicEqStandard],
        tags: &[Tag::ExtraneousRoot],
        allowed_vars: VARS_SINGLE,
        build: build_log_ext,
    },
];

fn root_case(body: &str, var: &'static str, roots: Vec<f64>) -> BuiltCase {
    BuiltCase {
        protocol: wrap(body),
        opts: Default::default(),
        expected: ExpectedOutcome::Solved(AnswerKind::RootSet),
        truth: roots_sorted(roots),
        var: Some(var),
        notes: None,
    }
}

fn no_sol_case(body: &str, var: &'static str) -> BuiltCase {
    BuiltCase {
        protocol: wrap(body),
        opts: Default::default(),
        expected: ExpectedOutcome::NoSolution,
        truth: PlantedTruth::StructuralOnly,
        var: Some(var),
        notes: Some("no-solution"),
    }
}

fn build_abs(ctx: &mut GenCtx) -> BuiltCase {
    let max_c = ctx.scaled(5, 10);
    let a = ctx.rng.range_i64(1, 4);
    let b = ctx.rng.nonzero_i64(-max_c, max_c);
    if ctx.rng.chance(15) {
        let neg = -ctx.rng.range_i64(1, 6);
        return no_sol_case(
            &format!("abs({{{}}})={neg}", linear(a, b, ctx.var)),
            ctx.var,
        );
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
        return root_case(&body, ctx.var, vals);
    }
    let rhs = ctx.rng.range_i64(0, max_c);
    let vals = if rhs == 0 {
        vec![-b as f64 / a as f64]
    } else {
        vec![(-b - rhs) as f64 / a as f64, (-b + rhs) as f64 / a as f64]
    };
    root_case(
        &format!("abs({{{}}})={rhs}", linear(a, b, ctx.var)),
        ctx.var,
        vals,
    )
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
            root_case(&body, ctx.var, vec![(exp - shift) as f64])
        }
        1 => {
            let a = ctx.rng.range_i64(1, 4);
            let b = ctx.rng.range_i64(-max_c, max_c);
            let rhs = ctx.rng.range_i64(0, 3);
            let body = format!("ln({{{}}})={rhs}", linear(a, b, ctx.var));
            let root = ((rhs as f64).exp() - b as f64) / a as f64;
            root_case(&body, ctx.var, vec![root])
        }
        _ => {
            let base = *ctx.rng.pick(&bases).unwrap_or(&2);
            let b = ctx.rng.range_i64(-max_c, max_c);
            let rhs = ctx.rng.range_i64(1, 3);
            let body = format!("log({{{}}},{{{base}}})={rhs}", linear(1, b, ctx.var));
            let root = (base.pow(rhs as u32) - b) as f64;
            root_case(&body, ctx.var, vec![root])
        }
    }
}

fn build_exp_ext(ctx: &mut GenCtx) -> BuiltCase {
    let max_c = ctx.scaled(6, 12);
    let base = *ctx.rng.pick(&[2_i64, 3, 5]).unwrap_or(&2);
    let a = ctx.rng.range_i64(1, 3);
    let b = ctx.rng.range_i64(-max_c, max_c);
    if ctx.rng.chance(20) {
        let neg = -ctx.rng.range_i64(1, max_c);
        let body = format!("{base}^{}={neg}", paren_linear(a, b, ctx.var));
        return no_sol_case(&body, ctx.var);
    }
    if ctx.rng.chance(50) {
        let k = ctx.rng.range_i64(1, 3);
        let rhs = frac("1", &base.pow(k as u32).to_string());
        let body = format!("{base}^{}={rhs}", paren_linear(a, b, ctx.var));
        let root = (-k - b) as f64 / a as f64;
        root_case(&body, ctx.var, vec![root])
    } else {
        let k = ctx.rng.range_i64(2, max_c + 2);
        let body = format!("\\e^{}={k}", paren_linear(a, b, ctx.var));
        let root = ((k as f64).ln() - b as f64) / a as f64;
        root_case(&body, ctx.var, vec![root])
    }
}

fn build_log_ext(ctx: &mut GenCtx) -> BuiltCase {
    let max_c = ctx.scaled(12, 20);
    let v = ctx.var;
    match ctx.rng.range_usize(0, 2) {
        0 => {
            let a = ctx.rng.range_i64(1, 5);
            let b = ctx.rng.range_i64(-max_c, max_c);
            let k = ctx.rng.range_i64(1, 3);
            let body = format!("log10({{{}}})={k}", linear(a, b, v));
            let root = (10_i64.pow(k as u32) - b) as f64 / a as f64;
            root_case(&body, v, vec![root])
        }
        1 => {
            let a = ctx.rng.range_i64(2, 6);
            let c = ctx.rng.range_i64(1, a - 1);
            let r = ctx.rng.range_i64(-6, 8);
            let pos = ctx.rng.range_i64(1, max_c);
            let (b, d) = (pos - a * r, pos - c * r);
            let body = format!("ln({{{}}})=ln({{{}}})", linear(a, b, v), linear(c, d, v));
            root_case(&body, v, vec![r as f64])
        }
        _ => {
            let base = *ctx.rng.pick(&[2_i64, 3, 5]).unwrap_or(&2);
            let p1 = ctx.rng.range_i64(1, 4);
            let p2 = ctx.rng.range_i64(0, p1 - 1);
            let r = base.pow(p1 as u32);
            let rem = base.pow(p2 as u32);
            let d = r - rem;
            let k = p1 + p2;
            // v*(v - d) = base^k => v = r (> d) valid; v = -rem (< 0) extraneous.
            let body = format!(
                "log({{{v}}},{{{base}}})+log({{{}}},{{{base}}})={k}",
                linear(1, -d, v)
            );
            BuiltCase {
                notes: Some("extraneous-root"),
                ..root_case(&body, v, vec![r as f64])
            }
        }
    }
}
