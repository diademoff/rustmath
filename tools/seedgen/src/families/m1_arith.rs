//! M1 `T0` (`0..=99`) families: exact integer, fraction, mixed/decimal, and power-root arithmetic.

use math_core::MethodId;

use crate::families::helpers::VARS_NONE;
use crate::fmt_expr::{frac, wrap};
use crate::registry::{FamilySpec, GenCtx};
use crate::truth::{AnswerKind, BuiltCase, ExpectedOutcome, PlantedTruth};
use crate::types::{Tier, Topic};

const M_ARITH: &[MethodId] = &[MethodId::ArithmeticStandard];

/// All `T0` M1 arithmetic families.
pub const FAMILIES: &[FamilySpec] = &[
    FamilySpec {
        id: "m1_arith_basic",
        tier: Tier::T0,
        topic: Topic::Arithmetic,
        difficulty_weight: 10,
        expected_methods: M_ARITH,
        tags: &[],
        allowed_vars: VARS_NONE,
        build: build_basic,
    },
    FamilySpec {
        id: "m1_arith_multi_term",
        tier: Tier::T0,
        topic: Topic::Arithmetic,
        difficulty_weight: 20,
        expected_methods: M_ARITH,
        tags: &[],
        allowed_vars: VARS_NONE,
        build: build_multi_term,
    },
    FamilySpec {
        id: "m1_arith_frac",
        tier: Tier::T0,
        topic: Topic::Arithmetic,
        difficulty_weight: 30,
        expected_methods: M_ARITH,
        tags: &[],
        allowed_vars: VARS_NONE,
        build: build_frac,
    },
    FamilySpec {
        id: "m1_arith_mixed_div",
        tier: Tier::T0,
        topic: Topic::Arithmetic,
        difficulty_weight: 35,
        expected_methods: M_ARITH,
        tags: &[],
        allowed_vars: VARS_NONE,
        build: build_mixed_div,
    },
    FamilySpec {
        id: "m1_arith_decimal",
        tier: Tier::T0,
        topic: Topic::Arithmetic,
        difficulty_weight: 38,
        expected_methods: M_ARITH,
        tags: &[],
        allowed_vars: VARS_NONE,
        build: build_decimal,
    },
    FamilySpec {
        id: "m1_arith_power_root",
        tier: Tier::T0,
        topic: Topic::Arithmetic,
        difficulty_weight: 40,
        expected_methods: &[MethodId::ArithmeticStandard, MethodId::PowersLogsStandard],
        tags: &[],
        allowed_vars: VARS_NONE,
        build: build_power_root,
    },
    FamilySpec {
        id: "m1_arith_signed_frac",
        tier: Tier::T0,
        topic: Topic::Arithmetic,
        difficulty_weight: 41,
        expected_methods: M_ARITH,
        tags: &[],
        allowed_vars: VARS_NONE,
        build: build_signed_frac,
    },
];

fn arith_case(body: &str, expected_val: f64) -> BuiltCase {
    BuiltCase {
        protocol: wrap(body),
        opts: Default::default(),
        expected: ExpectedOutcome::Solved(AnswerKind::Expr),
        truth: PlantedTruth::ExactValue(expected_val),
        var: None,
        notes: None,
    }
}

fn build_basic(ctx: &mut GenCtx) -> BuiltCase {
    if ctx.local_seed == 0 && ctx.scale_bps == 0 {
        return arith_case("2+3", 5.0);
    }
    let max_n = ctx.scaled(12, 35);
    let a = ctx.rng.range_i64(1, max_n);
    let b = ctx.rng.range_i64(1, max_n);
    let (body, val) = match ctx.rng.range_usize(0, 2) {
        0 => (format!("{a}+{b}"), (a + b) as f64),
        1 => (format!("{a}-{b}"), (a - b) as f64),
        _ => (format!("{a}*{b}"), (a * b) as f64),
    };
    arith_case(&body, val)
}

fn build_multi_term(ctx: &mut GenCtx) -> BuiltCase {
    let max_n = ctx.scaled(8, 25);
    let a = ctx.rng.nonzero_i64(-max_n, max_n);
    let b = ctx.rng.range_i64(2, (max_n / 2).max(4));
    let c = ctx.rng.range_i64(1, max_n);
    let d = ctx.rng.range_i64(1, max_n);
    if ctx.rng.chance(50) {
        arith_case(&format!("{a}*{b}+{c}-{d}"), (a * b + c - d) as f64)
    } else {
        arith_case(&format!("({a}+{c})*{b}-{d}"), ((a + c) * b - d) as f64)
    }
}

fn build_frac(ctx: &mut GenCtx) -> BuiltCase {
    let max_n = ctx.scaled(6, 15);
    let a = ctx.rng.nonzero_i64(-max_n, max_n);
    let b = ctx.rng.range_i64(2, max_n.max(4));
    let c = ctx.rng.range_i64(1, max_n);
    let d = ctx.rng.range_i64(2, max_n.max(4));
    let f1 = frac(&a.to_string(), &b.to_string());
    let f2 = frac(&c.to_string(), &d.to_string());
    let (v1, v2) = (a as f64 / b as f64, c as f64 / d as f64);
    let (body, val) = match ctx.rng.range_usize(0, 2) {
        0 => (format!("{f1}+{f2}"), v1 + v2),
        1 => (format!("{f1}-{f2}"), v1 - v2),
        _ => (format!("{f1}*{f2}"), v1 * v2),
    };
    arith_case(&body, val)
}

fn build_mixed_div(ctx: &mut GenCtx) -> BuiltCase {
    let max_n = ctx.scaled(6, 14);
    if ctx.rng.chance(50) {
        let w = ctx.rng.range_i64(1, max_n);
        let d = ctx.rng.range_i64(2, 9);
        let n = ctx.rng.range_i64(1, d - 1);
        let a = ctx.rng.range_i64(1, max_n);
        let b = ctx.rng.range_i64(2, 9);
        let body = format!(
            "mfrac({{{w}}},{{{n}}},{{{d}}})+{}",
            frac(&a.to_string(), &b.to_string())
        );
        let val = w as f64 + n as f64 / d as f64 + a as f64 / b as f64;
        arith_case(&body, val)
    } else {
        let a = ctx.rng.nonzero_i64(-max_n, max_n);
        let b = ctx.rng.range_i64(2, 9);
        let c = ctx.rng.range_i64(1, max_n);
        let d = ctx.rng.range_i64(2, 9);
        let f1 = frac(&a.to_string(), &b.to_string());
        let f2 = frac(&c.to_string(), &d.to_string());
        arith_case(&format!("{f1}/{f2}"), (a * d) as f64 / (b * c) as f64)
    }
}

fn build_decimal(ctx: &mut GenCtx) -> BuiltCase {
    let max_w = ctx.scaled(6, 18);
    let w1 = ctx.rng.range_i64(0, max_w);
    let mut f1 = ctx.rng.range_i64(1, 99);
    if f1 % 10 == 0 {
        f1 += 1;
    }
    let w2 = ctx.rng.range_i64(0, max_w);
    let mut f2 = ctx.rng.range_i64(1, 99);
    if f2 % 10 == 0 {
        f2 += 1;
    }
    // Format purely from integer hundredths (zero f64 in protocol generation).
    let s1 = format!("{w1}.{f1:02}");
    let s2 = format!("{w2}.{f2:02}");
    let v1 = (w1 * 100 + f1) as f64 / 100.0;
    let v2 = (w2 * 100 + f2) as f64 / 100.0;
    let (body, val) = match ctx.rng.range_usize(0, 2) {
        0 => (format!("{s1}+{s2}"), v1 + v2),
        1 => (format!("{s1}-{s2}"), v1 - v2),
        _ => (format!("{s1}*{s2}"), v1 * v2),
    };
    arith_case(&body, val)
}

fn build_signed_frac(ctx: &mut GenCtx) -> BuiltCase {
    let max_n = ctx.scaled(8, 20);
    let factor = ctx.rng.range_i64(2, 9);
    let numerator = ctx.rng.nonzero_i64(-max_n, max_n) * factor;
    let denominator = ctx.rng.range_i64(2, max_n.max(3)) * factor;
    let (numerator, denominator) = if ctx.rng.chance(50) {
        (numerator, denominator)
    } else {
        (numerator, -denominator)
    };
    let body = frac(&numerator.to_string(), &denominator.to_string());
    arith_case(&body, numerator as f64 / denominator as f64)
}

fn build_power_root(ctx: &mut GenCtx) -> BuiltCase {
    let max_n = ctx.scaled(5, 12);
    let a = ctx.rng.range_i64(1, max_n);
    let b = ctx.rng.range_i64(1, (max_n / 2).max(3));
    let k = ctx.rng.range_i64(2, 9);
    let num = ctx.rng.range_i64(1, max_n);
    let den = ctx.rng.range_i64(2, max_n.max(4));
    let tail = frac(&num.to_string(), &den.to_string());
    let tail_v = num as f64 / den as f64;
    if ctx.rng.chance(50) {
        let body = format!("({a}+{b})^2-root2({{{}}})+{tail}", k * k);
        let val = ((a + b) * (a + b) - k) as f64 + tail_v;
        arith_case(&body, val)
    } else {
        let exp = ctx.rng.range_i64(2, 3) as u32;
        let body = format!("{a}*(({b}+1)^{exp}-{k})+{tail}");
        let val = (a * ((b + 1).pow(exp) - k)) as f64 + tail_v;
        arith_case(&body, val)
    }
}
