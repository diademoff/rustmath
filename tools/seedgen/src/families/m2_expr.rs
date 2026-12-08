//! M2 `T3` polynomial, rational expression, and powers/logarithms simplification families.

use math_core::MethodId;

use crate::families::helpers::{VARS_SINGLE, expr_probes};
use crate::fmt_expr::{frac, linear, mul_coeff, paren_linear, poly_desc, quadratic, wrap};
use crate::registry::{FamilySpec, GenCtx};
use crate::truth::{AnswerKind, BuiltCase, ExpectedOutcome};
use crate::types::{Tier, Topic};

const PROBE_PTS: &[f64] = &[-2.37, -0.61, 0.37, 1.71, 3.29];
const POS_PROBES: &[f64] = &[0.37, 0.83, 1.29, 1.71, 2.13];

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
    FamilySpec {
        id: "m2_rational_combine",
        tier: Tier::T3,
        topic: Topic::Polynomials,
        difficulty_weight: 34,
        expected_methods: &[MethodId::RationalStandard],
        tags: &[],
        allowed_vars: VARS_SINGLE,
        build: build_rational_combine,
    },
    FamilySpec {
        id: "m2_powers_logs",
        tier: Tier::T3,
        topic: Topic::Polynomials,
        difficulty_weight: 37,
        expected_methods: &[MethodId::PowersLogsStandard],
        tags: &[],
        allowed_vars: VARS_SINGLE,
        build: build_powers_logs,
    },
    FamilySpec {
        id: "m2_poly_long_div",
        tier: Tier::T3,
        topic: Topic::Polynomials,
        difficulty_weight: 40,
        expected_methods: &[MethodId::RationalStandard],
        tags: &[],
        allowed_vars: VARS_SINGLE,
        build: build_poly_long_div,
    },
];

fn build_poly_long_div(ctx: &mut GenCtx) -> BuiltCase {
    let max_c = ctx.scaled(6, 10);
    let r1 = ctx.rng.range_i64(-max_c, max_c);
    let r2 = r1 + ctx.rng.range_i64(1, max_c);
    let r3 = r2 + ctx.rng.range_i64(1, max_c);
    let mut r0 = ctx.rng.range_i64(-max_c, max_c);
    while r0 == r1 || r0 == r2 || r0 == r3 {
        r0 += 1;
    }
    let coeffs = [
        1,
        -(r1 + r2 + r3),
        r1 * r2 + r1 * r3 + r2 * r3,
        -(r1 * r2 * r3),
    ];
    let num = poly_desc(&coeffs, ctx.var);
    let den = linear(1, -r0, ctx.var);
    let truth = expr_probes(PROBE_PTS, |x| {
        let numerator = ((x - r1 as f64) * (x - r2 as f64)) * (x - r3 as f64);
        numerator / (x - r0 as f64)
    });
    BuiltCase {
        protocol: wrap(&frac(&num, &den)),
        opts: Default::default(),
        expected: ExpectedOutcome::Solved(AnswerKind::Expr),
        truth,
        var: Some(ctx.var),
        notes: None,
    }
}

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

fn build_rational_combine(ctx: &mut GenCtx) -> BuiltCase {
    let max_c = ctx.scaled(6, 12);
    let a = ctx.rng.range_i64(1, max_c);
    let c = ctx.rng.range_i64(1, max_c);
    let b = ctx.rng.nonzero_i64(-max_c, max_c);
    let mut d = ctx.rng.nonzero_i64(-max_c, max_c);
    if d == b {
        d = -b;
    }
    let sub = ctx.rng.chance(50);
    let f1 = frac(&a.to_string(), &linear(1, b, ctx.var));
    let f2 = frac(&c.to_string(), &linear(1, d, ctx.var));
    let body = if sub {
        format!("{f1}-{f2}")
    } else {
        format!("{f1}+{f2}")
    };
    let truth = expr_probes(PROBE_PTS, |x| {
        let t1 = a as f64 / (x + b as f64);
        let t2 = c as f64 / (x + d as f64);
        if sub { t1 - t2 } else { t1 + t2 }
    });
    BuiltCase {
        protocol: wrap(&body),
        opts: Default::default(),
        expected: ExpectedOutcome::Solved(AnswerKind::Expr),
        truth,
        var: Some(ctx.var),
        notes: None,
    }
}

fn build_powers_logs(ctx: &mut GenCtx) -> BuiltCase {
    let max_c = ctx.scaled(8, 16);
    let v = ctx.var;
    let (body, truth) = match ctx.rng.range_usize(0, 3) {
        0 => build_pl_same_base(ctx, max_c, v),
        1 => {
            let (a, c) = (ctx.rng.range_i64(2, max_c), ctx.rng.range_i64(1, 6));
            let k = ctx.rng.range_i64(2, max_c);
            let body = format!(
                "abs({{({})^2}})+root({{3}},{{{}^3}})+root2({{{}}})",
                linear(a, 0, v),
                paren_linear(c, 0, v),
                k * k
            );
            let truth = expr_probes(POS_PROBES, move |x| {
                (a * a) as f64 * x * x + c as f64 * x + k as f64
            });
            (body, truth)
        }
        2 => {
            let base = *ctx.rng.pick(&[2_i64, 3, 5]).unwrap_or(&2);
            let (e, c) = (ctx.rng.range_i64(1, 3), ctx.rng.range_i64(1, max_c));
            let body = format!("log({{{}*({v}^2+{c})}},{{{base}}})", base.pow(e as u32));
            let bf = base as f64;
            let truth = expr_probes(POS_PROBES, move |x| {
                e as f64 + (x * x + c as f64).ln() / bf.ln()
            });
            (body, truth)
        }
        _ => {
            let (a, m) = (ctx.rng.range_i64(2, max_c), ctx.rng.range_i64(2, max_c));
            let k = ctx.rng.range_i64(1, max_c);
            let body = format!(
                "exp({{ln({{{m}}})}})+abs({{{}}})+exp({{0}})+{k}",
                mul_coeff(a, &format!("{v}^2"))
            );
            let truth = expr_probes(POS_PROBES, move |x| (m + 1 + k) as f64 + a as f64 * x * x);
            (body, truth)
        }
    };
    BuiltCase {
        protocol: wrap(&body),
        opts: Default::default(),
        expected: ExpectedOutcome::Solved(AnswerKind::Expr),
        truth,
        var: Some(v),
        notes: None,
    }
}

fn build_pl_same_base(
    ctx: &mut GenCtx,
    max_c: i64,
    v: &'static str,
) -> (String, crate::truth::PlantedTruth) {
    let base = *ctx.rng.pick(&[2_i64, 3, 5]).unwrap_or(&2);
    let (e, m) = (ctx.rng.range_i64(1, 3), ctx.rng.range_i64(1, 4));
    let k = ctx.rng.range_i64(1, max_c);
    let body = format!(
        "{base}^{v}*{base}^{e}+log({{{}}},{{{base}}})+{k}",
        base.pow(m as u32)
    );
    let bf = base as f64;
    let truth = expr_probes(POS_PROBES, move |x| bf.powf(x + e as f64) + (m + k) as f64);
    (body, truth)
}
