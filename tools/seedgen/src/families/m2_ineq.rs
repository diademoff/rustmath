//! M2 `T4` inequality families with planted interior probes and exact boundary checks.

use math_core::MethodId;

use crate::families::helpers::{VARS_SINGLE, eval_ineq_op, eval_poly, ineq_truth, op_inclusive};
use crate::fmt_expr::{frac, linear, poly_desc, quadratic, wrap};
use crate::registry::{FamilySpec, GenCtx};
use crate::truth::{AnswerKind, BuiltCase, ExpectedOutcome};
use crate::types::{Tier, Topic};

const INEQ_OPS: &[&str] = &["<", "<=", ">", ">="];

/// `T4` M2 non-parametric inequality families.
pub const FAMILIES: &[FamilySpec] = &[
    FamilySpec {
        id: "m2_ineq_linear",
        tier: Tier::T4,
        topic: Topic::Inequalities,
        difficulty_weight: 10,
        expected_methods: &[MethodId::InequalityLinear],
        tags: &[],
        allowed_vars: VARS_SINGLE,
        build: build_linear,
    },
    FamilySpec {
        id: "m2_ineq_poly",
        tier: Tier::T4,
        topic: Topic::Inequalities,
        difficulty_weight: 20,
        expected_methods: &[MethodId::InequalitySignChart],
        tags: &[],
        allowed_vars: VARS_SINGLE,
        build: build_poly,
    },
    FamilySpec {
        id: "m2_ineq_rational",
        tier: Tier::T4,
        topic: Topic::Inequalities,
        difficulty_weight: 30,
        expected_methods: &[MethodId::InequalitySignChart],
        tags: &[],
        allowed_vars: VARS_SINGLE,
        build: build_rational,
    },
    FamilySpec {
        id: "m2_ineq_abs_trans",
        tier: Tier::T4,
        topic: Topic::Inequalities,
        difficulty_weight: 40,
        expected_methods: &[
            MethodId::InequalityAbsSplit,
            MethodId::InequalityTranscendental,
        ],
        tags: &[],
        allowed_vars: VARS_SINGLE,
        build: build_abs_trans,
    },
];

fn ineq_case(body: &str, var: &'static str, truth: crate::truth::PlantedTruth) -> BuiltCase {
    BuiltCase {
        protocol: wrap(body),
        opts: Default::default(),
        expected: ExpectedOutcome::Solved(AnswerKind::IntervalSet),
        truth,
        var: Some(var),
        notes: None,
    }
}

fn build_linear(ctx: &mut GenCtx) -> BuiltCase {
    let max_c = ctx.scaled(5, 9);
    let op = *ctx.rng.pick(INEQ_OPS).unwrap_or(&"<=");
    let a = ctx.rng.nonzero_i64(-max_c, max_c);
    let mut c = ctx.rng.nonzero_i64(-max_c, max_c);
    if c == a {
        c = a + 2;
    }
    let b = ctx.rng.range_i64(-max_c, max_c);
    let d = ctx.rng.range_i64(-max_c, max_c);
    let root = (d - b) as f64 / (a - c) as f64;
    let body = format!("{}{op}{}", linear(a, b, ctx.var), linear(c, d, ctx.var));
    let truth = ineq_truth(vec![(root, op_inclusive(op))], |x| {
        eval_ineq_op(a as f64 * x + b as f64, op, c as f64 * x + d as f64)
    });
    ineq_case(&body, ctx.var, truth)
}

fn build_poly(ctx: &mut GenCtx) -> BuiltCase {
    let cap = ctx.scaled(7, 10);
    let op = *ctx.rng.pick(INEQ_OPS).unwrap_or(&"<=");
    let inc = op_inclusive(op);
    let r1 = ctx.rng.range_i64(-cap, 1);
    let r2 = r1 + ctx.rng.range_i64(1, cap);
    if ctx.rng.chance(40) {
        let r3 = r2 + ctx.rng.range_i64(1, 5);
        let coeffs = [
            1,
            -(r1 + r2 + r3),
            r1 * r2 + r1 * r3 + r2 * r3,
            -(r1 * r2 * r3),
        ];
        let body = format!("{}{op}0", poly_desc(&coeffs, ctx.var));
        let truth = ineq_truth(
            vec![(r1 as f64, inc), (r2 as f64, inc), (r3 as f64, inc)],
            |x| eval_ineq_op(eval_poly(&coeffs, x), op, 0.0),
        );
        ineq_case(&body, ctx.var, truth)
    } else {
        let coeffs = [1, -(r1 + r2), r1 * r2];
        let body = format!("{}{op}0", quadratic(1, coeffs[1], coeffs[2], ctx.var));
        let truth = ineq_truth(vec![(r1 as f64, inc), (r2 as f64, inc)], |x| {
            eval_ineq_op(eval_poly(&coeffs, x), op, 0.0)
        });
        ineq_case(&body, ctx.var, truth)
    }
}

fn build_rational(ctx: &mut GenCtx) -> BuiltCase {
    let max_c = ctx.scaled(5, 9);
    let op = *ctx.rng.pick(INEQ_OPS).unwrap_or(&"<=");
    let inc = op_inclusive(op);
    let r1 = ctx.rng.nonzero_i64(-max_c, max_c);
    let mut r2 = ctx.rng.nonzero_i64(-max_c, max_c);
    if r2 == r1 {
        r2 = -r1;
    }
    let num = linear(1, -r1, ctx.var);
    let den = linear(1, -r2, ctx.var);
    if ctx.rng.chance(40) {
        let k = ctx.rng.range_i64(1, 3);
        let body = format!("{}{op}{k}", frac(&num, &den));
        let mut bounds = vec![(r2 as f64, false)];
        if k != 1 {
            // (x - r1)/(x - r2) = k  =>  (1 - k)x = r1 - k*r2 => x = (k*r2 - r1)/(k - 1).
            bounds.push(((k * r2 - r1) as f64 / (k - 1) as f64, inc));
        }
        let truth = ineq_truth(bounds, |x| {
            eval_ineq_op((x - r1 as f64) / (x - r2 as f64), op, k as f64)
        });
        ineq_case(&body, ctx.var, truth)
    } else {
        let body = format!("{}{op}0", frac(&num, &den));
        let truth = ineq_truth(vec![(r1 as f64, inc), (r2 as f64, false)], |x| {
            eval_ineq_op((x - r1 as f64) / (x - r2 as f64), op, 0.0)
        });
        ineq_case(&body, ctx.var, truth)
    }
}

fn build_abs_trans(ctx: &mut GenCtx) -> BuiltCase {
    let max_c = ctx.scaled(5, 9);
    let op = *ctx.rng.pick(INEQ_OPS).unwrap_or(&"<=");
    let inc = op_inclusive(op);
    match ctx.rng.range_usize(0, 2) {
        0 => {
            let a = ctx.rng.range_i64(1, 4);
            let b = ctx.rng.nonzero_i64(-max_c, max_c);
            let c = ctx.rng.range_i64(1, max_c);
            let r_lo = (-b - c) as f64 / a as f64;
            let r_hi = (-b + c) as f64 / a as f64;
            let body = format!("abs({{{}}}){op}{c}", linear(a, b, ctx.var));
            let truth = ineq_truth(vec![(r_lo, inc), (r_hi, inc)], |x| {
                eval_ineq_op((a as f64 * x + b as f64).abs(), op, c as f64)
            });
            ineq_case(&body, ctx.var, truth)
        }
        1 => {
            let base = *ctx.rng.pick(&[2_i64, 3, 5]).unwrap_or(&2);
            let exp = ctx.rng.range_i64(1, 3);
            let rhs = base.pow(exp as u32);
            let shift = ctx.rng.range_i64(-3, 3);
            let body = format!("{base}^({}){op}{rhs}", linear(1, shift, ctx.var));
            let root = (exp - shift) as f64;
            let truth = ineq_truth(vec![(root, inc)], |x| eval_ineq_op(x, op, root));
            ineq_case(&body, ctx.var, truth)
        }
        _ => {
            let base = *ctx.rng.pick(&[2_i64, 3]).unwrap_or(&2);
            let rhs = ctx.rng.range_i64(1, 3);
            let shift = ctx.rng.range_i64(-3, 3);
            let body = format!("log({{{}}},{{{base}}}){op}{rhs}", linear(1, shift, ctx.var));
            let dom_lo = -shift as f64;
            let root = (base.pow(rhs as u32) - shift) as f64;
            let truth = ineq_truth(vec![(dom_lo, false), (root, inc)], |x| {
                let arg = x + shift as f64;
                arg > 0.0 && eval_ineq_op(arg.ln() / (base as f64).ln(), op, rhs as f64)
            });
            ineq_case(&body, ctx.var, truth)
        }
    }
}
