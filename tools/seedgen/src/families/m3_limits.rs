//! M3 `T5` limit families: direct, 0/0 algebraic, L'Hopital/Taylor, infinity, and poles.

use math_core::{DivergenceKind, MethodId};

use crate::families::helpers::{VARS_SINGLE, eval_poly};
use crate::fmt_expr::{frac, linear, mul_coeff, quadratic, wrap};
use crate::registry::{FamilySpec, GenCtx, Tag};
use crate::truth::{AnswerKind, BuiltCase, ExpectedOutcome, PlantedTruth};
use crate::types::{Tier, Topic};

/// `T5` M3 limit families.
pub const FAMILIES: &[FamilySpec] = &[
    FamilySpec {
        id: "m3_limit_direct",
        tier: Tier::T5,
        topic: Topic::Limits,
        difficulty_weight: 70,
        expected_methods: &[MethodId::LimitDirect],
        tags: &[],
        allowed_vars: VARS_SINGLE,
        build: build_direct,
    },
    FamilySpec {
        id: "m3_limit_zero_over_zero",
        tier: Tier::T5,
        topic: Topic::Limits,
        difficulty_weight: 75,
        expected_methods: &[MethodId::LimitAlgebraic],
        tags: &[],
        allowed_vars: VARS_SINGLE,
        build: build_zero_over_zero,
    },
    FamilySpec {
        id: "m3_limit_lhopital_taylor",
        tier: Tier::T5,
        topic: Topic::Limits,
        difficulty_weight: 80,
        expected_methods: &[MethodId::LimitLHopital],
        tags: &[],
        allowed_vars: VARS_SINGLE,
        build: build_lhopital_taylor,
    },
    FamilySpec {
        id: "m3_limit_taylor_adv",
        tier: Tier::T5,
        topic: Topic::Limits,
        difficulty_weight: 82,
        expected_methods: &[MethodId::LimitLHopital, MethodId::LimitAlgebraic],
        tags: &[],
        allowed_vars: VARS_SINGLE,
        build: build_taylor_adv,
    },
    FamilySpec {
        id: "m3_limit_inf_pole",
        tier: Tier::T5,
        topic: Topic::Limits,
        difficulty_weight: 85,
        expected_methods: &[
            MethodId::LimitAlgebraic,
            MethodId::LimitDirect,
            MethodId::LimitTaylor,
        ],
        tags: &[Tag::Diverges],
        allowed_vars: VARS_SINGLE,
        build: build_inf_pole,
    },
];

fn lim_val(body: &str, var: &'static str, val: f64) -> BuiltCase {
    BuiltCase {
        protocol: wrap(body),
        opts: Default::default(),
        expected: ExpectedOutcome::Solved(AnswerKind::Expr),
        truth: PlantedTruth::ExactValue(val),
        var: Some(var),
        notes: None,
    }
}

fn lim_div(body: &str, var: &'static str, kind: DivergenceKind) -> BuiltCase {
    BuiltCase {
        protocol: wrap(body),
        opts: Default::default(),
        expected: ExpectedOutcome::Diverges(kind),
        truth: PlantedTruth::StructuralOnly,
        var: Some(var),
        notes: Some("diverges"),
    }
}

fn build_direct(ctx: &mut GenCtx) -> BuiltCase {
    let max_c = ctx.scaled(4, 8);
    let pt = ctx.rng.range_i64(-3, 4);
    let a = ctx.rng.range_i64(1, max_c);
    let b = ctx.rng.nonzero_i64(-max_c, max_c);
    let c = ctx.rng.range_i64(-max_c, max_c);
    let q = quadratic(a, b, c, ctx.var);
    let body = format!("lim({{{}}},{{{pt}}},{{{q}}})", ctx.var);
    lim_val(&body, ctx.var, eval_poly(&[a, b, c], pt as f64))
}

fn build_zero_over_zero(ctx: &mut GenCtx) -> BuiltCase {
    let max_c = ctx.scaled(14, 22);
    let v = ctx.var;
    if ctx.rng.chance(30) {
        let a = ctx.rng.range_i64(1, max_c);
        let k = ctx.rng.range_i64(1, 14);
        let num = if k == 1 {
            format!("root2({{{}+{v}}})-{a}", a * a)
        } else {
            format!("{k}*(root2({{{}+{v}}})-{a})", a * a)
        };
        let body = format!("lim({{{v}}},{{0}},{{{}}})", frac(&num, v));
        lim_val(&body, v, k as f64 / (2 * a) as f64)
    } else {
        let a = ctx.rng.range_i64(1, max_c);
        let mut b = ctx.rng.nonzero_i64(-max_c, max_c);
        if b == a {
            b = -a;
        }
        let num = quadratic(1, -(a + b), a * b, v);
        let den = linear(1, -a, v);
        let body = format!("lim({{{v}}},{{{a}}},{{{}}})", frac(&num, &den));
        lim_val(&body, v, (a - b) as f64)
    }
}

fn build_lhopital_taylor(ctx: &mut GenCtx) -> BuiltCase {
    let max_c = ctx.scaled(10, 16);
    let a = ctx.rng.range_i64(1, max_c);
    let b = ctx.rng.range_i64(1, max_c);
    let v = ctx.var;
    match ctx.rng.range_usize(0, 3) {
        0 => {
            let f = frac(&format!("sin({{{}}})", linear(a, 0, v)), &linear(b, 0, v));
            lim_val(
                &format!("lim({{{v}}},{{0}},{{{f}}})"),
                v,
                a as f64 / b as f64,
            )
        }
        1 => {
            let f = frac(&format!("\\e^({})-1", linear(a, 0, v)), &linear(b, 0, v));
            lim_val(
                &format!("lim({{{v}}},{{0}},{{{f}}})"),
                v,
                a as f64 / b as f64,
            )
        }
        2 => {
            let f = frac(
                &format!("1-cos({{{}}})", linear(a, 0, v)),
                &mul_coeff(b, &format!("{v}^2")),
            );
            lim_val(
                &format!("lim({{{v}}},{{0}},{{{f}}})"),
                v,
                (a * a) as f64 / (2 * b) as f64,
            )
        }
        _ => {
            let k = ctx.rng.range_i64(1, 6);
            let m = ctx.rng.range_i64(1, 6);
            let mk = m * k;
            let f = frac(
                &format!(
                    "{}-{}",
                    mul_coeff(m, &format!("sin({{{}}})", linear(k, 0, v))),
                    linear(mk, 0, v)
                ),
                &mul_coeff(b, &format!("{v}^3")),
            );
            lim_val(
                &format!("lim({{{v}}},{{0}},{{{f}}})"),
                v,
                -((m * k * k * k) as f64) / (6 * b) as f64,
            )
        }
    }
}

fn build_taylor_adv(ctx: &mut GenCtx) -> BuiltCase {
    let max_c = ctx.scaled(8, 14);
    let b = ctx.rng.range_i64(1, max_c);
    let v = ctx.var;
    match ctx.rng.range_usize(0, 3) {
        0 => {
            let a = ctx.rng.range_i64(1, 5);
            let ax = linear(a, 0, v);
            let f = frac(
                &format!("tan({{{ax}}})-sin({{{ax}}})"),
                &mul_coeff(b, &format!("{v}^3")),
            );
            lim_val(
                &format!("lim({{{v}}},{{0}},{{{f}}})"),
                v,
                (a * a * a) as f64 / (2 * b) as f64,
            )
        }
        1 => {
            let a = ctx.rng.range_i64(1, 6);
            let ax = linear(a, 0, v);
            let f = frac(
                &format!("\\e^({ax})-1-{ax}"),
                &mul_coeff(b, &format!("{v}^2")),
            );
            lim_val(
                &format!("lim({{{v}}},{{0}},{{{f}}})"),
                v,
                (a * a) as f64 / (2 * b) as f64,
            )
        }
        2 => {
            let a = ctx.rng.range_i64(1, max_c);
            let f = frac(&format!("ln({{1+{}}})", linear(a, 0, v)), &linear(b, 0, v));
            lim_val(
                &format!("lim({{{v}}},{{0}},{{{f}}})"),
                v,
                a as f64 / b as f64,
            )
        }
        _ => {
            let a = ctx.rng.range_i64(1, max_c);
            let decay = ctx.rng.range_i64(1, 6);
            let c = ctx.rng.nonzero_i64(-max_c, max_c);
            let term = mul_coeff(a, &format!("\\e^({})", linear(-decay, 0, v)));
            let expr = if c > 0 {
                format!("{term}+{c}")
            } else {
                format!("{term}{c}")
            };
            lim_val(&format!("lim({{{v}}},{{inf}},{{{expr}}})"), v, c as f64)
        }
    }
}

fn build_inf_pole(ctx: &mut GenCtx) -> BuiltCase {
    let max_c = ctx.scaled(12, 20);
    let a = ctx.rng.range_i64(1, max_c);
    let b = ctx.rng.nonzero_i64(-max_c, max_c);
    let c = ctx.rng.range_i64(1, max_c);
    let shift = ctx.rng.range_i64(-8, 8);
    let v = ctx.var;
    match ctx.rng.range_usize(0, 4) {
        0 => {
            let f = frac(&quadratic(a, b, 1, v), &quadratic(c, -b, 2, v));
            lim_val(
                &format!("lim({{{v}}},{{inf}},{{{f}}})"),
                v,
                a as f64 / c as f64,
            )
        }
        1 => {
            let k = ctx.rng.range_i64(1, 6);
            let num = a.min(8);
            let f = frac(&num.to_string(), v);
            let expr = mul_coeff(k, &format!("(1+{f})^{v}"));
            lim_val(
                &format!("lim({{{v}}},{{inf}},{{{expr}}})"),
                v,
                k as f64 * (num as f64).exp(),
            )
        }
        2 => {
            let f = frac(&a.to_string(), &linear(1, -shift, v));
            lim_div(
                &format!("lim_right({{{v}}},{{{shift}}},{{{f}}})"),
                v,
                DivergenceKind::PosInfinity,
            )
        }
        3 => {
            let f = frac(&a.to_string(), &linear(1, -shift, v));
            lim_div(
                &format!("lim_left({{{v}}},{{{shift}}},{{{f}}})"),
                v,
                DivergenceKind::NegInfinity,
            )
        }
        _ => {
            let f = frac(&a.to_string(), &linear(1, -shift, v));
            lim_div(
                &format!("lim({{{v}}},{{{shift}}},{{{f}}})"),
                v,
                DivergenceKind::DoesNotExist,
            )
        }
    }
}
