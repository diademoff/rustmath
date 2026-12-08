//! M2 `T4` inequality families with planted interior probes and exact boundary checks.

use math_core::MethodId;

use crate::families::helpers::{VARS_SINGLE, eval_ineq_op, eval_poly, ineq_truth, op_inclusive};
use crate::fmt_expr::{frac, linear, poly_desc, quadratic, wrap};
use crate::registry::{FamilySpec, GenCtx, Tag};
use crate::truth::{AnswerKind, BuiltCase, ExpectedOutcome, PlantedTruth};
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
        id: "m2_ineq_poly_signed",
        tier: Tier::T4,
        topic: Topic::Inequalities,
        difficulty_weight: 25,
        expected_methods: &[MethodId::InequalitySignChart],
        tags: &[Tag::NoSolution],
        allowed_vars: VARS_SINGLE,
        build: build_poly_signed,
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
    FamilySpec {
        id: "m2_ineq_radical_log",
        tier: Tier::T4,
        topic: Topic::Inequalities,
        difficulty_weight: 45,
        expected_methods: &[MethodId::InequalityTranscendental],
        tags: &[],
        allowed_vars: VARS_SINGLE,
        build: build_radical_log,
    },
    FamilySpec {
        id: "m2_ineq_system",
        tier: Tier::T4,
        topic: Topic::Inequalities,
        difficulty_weight: 30,
        expected_methods: &[MethodId::InequalitySystem],
        tags: &[],
        allowed_vars: VARS_SINGLE,
        build: build_system,
    },
];

fn build_system(ctx: &mut GenCtx) -> BuiltCase {
    let cap = ctx.scaled(6, 10);
    let lo = ctx.rng.range_i64(-cap, 0);
    let hi = lo + ctx.rng.range_i64(1, cap);
    let a1 = ctx.rng.nonzero_i64(-3, 3);
    let a2 = ctx.rng.nonzero_i64(-3, 3);
    let lo_op = *ctx.rng.pick(&[">", ">="]).unwrap_or(&">=");
    let hi_op = *ctx.rng.pick(&["<", "<="]).unwrap_or(&"<=");
    if ctx.rng.chance(30) {
        let first = half_line(a1, hi, lo_op, ctx.var);
        let second = half_line(a2, lo, hi_op, ctx.var);
        let body = format!("system({{{first}}},{{{second}}})");
        return BuiltCase {
            protocol: wrap(&body),
            opts: Default::default(),
            expected: ExpectedOutcome::NoSolution,
            truth: PlantedTruth::StructuralOnly,
            var: Some(ctx.var),
            notes: Some("empty intersection"),
        };
    }
    let first = half_line(a1, lo, lo_op, ctx.var);
    let second = half_line(a2, hi, hi_op, ctx.var);
    let body = format!("system({{{first}}},{{{second}}})");
    let truth = ineq_truth(
        vec![(lo as f64, lo_op == ">="), (hi as f64, hi_op == "<=")],
        |x| eval_ineq_op(x, lo_op, lo as f64) && eval_ineq_op(x, hi_op, hi as f64),
    );
    ineq_case(&body, ctx.var, truth)
}

/// Builds a linear half-line with the requested root and direction.
fn half_line(a: i64, root: i64, op: &str, var: &str) -> String {
    let body = linear(a, -a * root, var);
    let base = op.trim_end_matches('=');
    let want_greater = base == ">";
    let directed = if want_greater == (a > 0) { ">" } else { "<" };
    let inclusive = op.ends_with('=');
    let symbol = match (directed, inclusive) {
        (">", true) => ">=",
        (">", false) => ">",
        ("<", true) => "<=",
        _ => "<",
    };
    format!("{body}{symbol}0")
}

fn ineq_case(body: &str, var: &'static str, truth: PlantedTruth) -> BuiltCase {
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

fn build_poly_signed(ctx: &mut GenCtx) -> BuiltCase {
    let cap = ctx.scaled(12, 20);
    let op = *ctx.rng.pick(INEQ_OPS).unwrap_or(&"<=");
    let inc = op_inclusive(op);
    match ctx.rng.range_usize(0, 2) {
        0 => {
            let a = ctx.rng.range_i64(1, 6);
            let r1 = ctx.rng.range_i64(-cap, 1);
            let r2 = r1 + ctx.rng.range_i64(1, cap);
            let coeffs = [-a, a * (r1 + r2), -a * r1 * r2];
            let body = format!(
                "{}{op}0",
                quadratic(coeffs[0], coeffs[1], coeffs[2], ctx.var)
            );
            let truth = ineq_truth(vec![(r1 as f64, inc), (r2 as f64, inc)], |x| {
                eval_ineq_op(eval_poly(&coeffs, x), op, 0.0)
            });
            ineq_case(&body, ctx.var, truth)
        }
        1 => {
            let a = ctx.rng.range_i64(1, 6);
            let r = ctx.rng.range_i64(1, cap);
            let body = format!("{}!=0", quadratic(a, 0, -a * r * r, ctx.var));
            let truth = ineq_truth(
                vec![-(r as f64), r as f64]
                    .into_iter()
                    .map(|v| (v, false))
                    .collect(),
                |x| (x.abs() - r as f64).abs() > 1e-9,
            );
            ineq_case(&body, ctx.var, truth)
        }
        _ => {
            let a = ctx.rng.range_i64(1, 5);
            let r = ctx.rng.nonzero_i64(-cap, cap);
            let body = format!("{}{op}0", quadratic(a, -2 * a * r, a * r * r, ctx.var));
            if op == "<" {
                return BuiltCase {
                    protocol: wrap(&body),
                    opts: Default::default(),
                    expected: ExpectedOutcome::NoSolution,
                    truth: PlantedTruth::StructuralOnly,
                    var: Some(ctx.var),
                    notes: Some("no-solution"),
                };
            }
            let bounds = if op == ">=" {
                vec![]
            } else {
                vec![(r as f64, inc)]
            };
            let truth = ineq_truth(bounds, |x| {
                eval_ineq_op(a as f64 * (x - r as f64).powi(2), op, 0.0)
            });
            ineq_case(&body, ctx.var, truth)
        }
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
            // (x - r1)/(x - r2) = k  =>  x = (k*r2 - r1)/(k - 1).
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

fn build_radical_log(ctx: &mut GenCtx) -> BuiltCase {
    let max_c = ctx.scaled(6, 12);
    let op = *ctx.rng.pick(INEQ_OPS).unwrap_or(&"<=");
    let inc = op_inclusive(op);
    if ctx.rng.chance(55) {
        let a = ctx.rng.range_i64(1, 3);
        let b = ctx.rng.range_i64(-max_c, max_c);
        let c = ctx.rng.range_i64(1, 5);
        let dom = -b as f64 / a as f64;
        let crit = (c * c - b) as f64 / a as f64;
        // At x = dom, sqrt(a*x+b) = 0 < c, so dom is included iff op is `<` or `<=`.
        let dom_inc = matches!(op, "<" | "<=");
        let body = format!("root2({{{}}}){op}{c}", linear(a, b, ctx.var));
        let truth = ineq_truth(vec![(dom, dom_inc), (crit, inc)], |x| {
            let arg = a as f64 * x + b as f64;
            arg >= 0.0 && eval_ineq_op(arg.sqrt(), op, c as f64)
        });
        ineq_case(&body, ctx.var, truth)
    } else {
        let a = ctx.rng.range_i64(1, 4);
        let b = ctx.rng.range_i64(-max_c, max_c);
        let dom = -b as f64 / a as f64;
        if ctx.rng.chance(50) {
            let k = ctx.rng.range_i64(0, 2);
            let crit = (10_i64.pow(k as u32) - b) as f64 / a as f64;
            let body = format!("log10({{{}}}){op}{k}", linear(a, b, ctx.var));
            let truth = ineq_truth(vec![(dom, false), (crit, inc)], |x| {
                let arg = a as f64 * x + b as f64;
                arg > 0.0 && eval_ineq_op(arg.log10(), op, k as f64)
            });
            ineq_case(&body, ctx.var, truth)
        } else {
            // ln(a*x+b) op 0 keeps the exact rational endpoint (1-b)/a within QuadSurd scope.
            let crit = (1 - b) as f64 / a as f64;
            let body = format!("ln({{{}}}){op}0", linear(a, b, ctx.var));
            let truth = ineq_truth(vec![(dom, false), (crit, inc)], |x| {
                let arg = a as f64 * x + b as f64;
                arg > 0.0 && eval_ineq_op(arg.ln(), op, 0.0)
            });
            ineq_case(&body, ctx.var, truth)
        }
    }
}
