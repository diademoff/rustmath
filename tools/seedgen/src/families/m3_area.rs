//! M3 `T6` geometric area-under-curve families (`area_mode = true`).

use math_core::MethodId;

use crate::families::helpers::VARS_SINGLE;
use crate::fmt_expr::{mul_coeff, quadratic, wrap};
use crate::registry::{FamilySpec, GenCtx, Tag};
use crate::truth::{AnswerKind, BuiltCase, ExpectedOutcome, PlantedTruth};
use crate::types::{ProblemOpts, Tier, Topic};

const M_AREA: &[MethodId] = &[MethodId::AreaSplitZeros];

/// `T6` M3 geometric area families.
pub const FAMILIES: &[FamilySpec] = &[
    FamilySpec {
        id: "m3_area_poly",
        tier: Tier::T6,
        topic: Topic::Area,
        difficulty_weight: 80,
        expected_methods: M_AREA,
        tags: &[Tag::Area],
        allowed_vars: VARS_SINGLE,
        build: build_poly,
    },
    FamilySpec {
        id: "m3_area_trig",
        tier: Tier::T6,
        topic: Topic::Area,
        difficulty_weight: 90,
        expected_methods: M_AREA,
        tags: &[Tag::Area, Tag::BoundedSpace],
        allowed_vars: VARS_SINGLE,
        build: build_trig,
    },
];

fn area_case(body: &str, var: &'static str, area: f64) -> BuiltCase {
    BuiltCase {
        protocol: wrap(body),
        opts: ProblemOpts {
            area_mode: true,
            ..ProblemOpts::default()
        },
        expected: ExpectedOutcome::Solved(AnswerKind::Expr),
        truth: PlantedTruth::ExactValue(area),
        var: Some(var),
        notes: None,
    }
}

fn build_poly(ctx: &mut GenCtx) -> BuiltCase {
    let max_c = ctx.scaled(8, 12);
    let v = ctx.var;
    if ctx.rng.chance(65) {
        let r = ctx.rng.range_i64(1, max_c);
        let extra = ctx.rng.range_i64(1, 7);
        let hi = r + extra;
        let k = ctx.rng.range_i64(1, 12);
        let q = quadratic(k, 0, -(k * r * r), v);
        // 2 * k * (int_0^r (r^2 - t^2) dt + int_r^hi (t^2 - r^2) dt).
        let rf = r as f64;
        let hf = hi as f64;
        let inner =
            (2.0 / 3.0) * rf.powi(3) + (hf.powi(3) - rf.powi(3)) / 3.0 - rf * rf * (hf - rf);
        let body = format!("integral_def({{-{hi}}},{{{hi}}},{{{q}}},{{{v}}})");
        area_case(&body, v, 2.0 * k as f64 * inner)
    } else {
        let hi = ctx.rng.range_i64(1, 9);
        let k = ctx.rng.range_i64(1, max_c + 8);
        let body = format!(
            "integral_def({{-{hi}}},{{{hi}}},{{{}}},{{{v}}})",
            mul_coeff(k, &format!("{v}^3"))
        );
        let area = 0.5 * (k as f64) * (hi as f64).powi(4);
        area_case(&body, v, area)
    }
}

fn build_trig(ctx: &mut GenCtx) -> BuiltCase {
    let max_c = ctx.scaled(3, 6);
    let k = ctx.rng.range_i64(1, max_c);
    let periods = ctx.rng.range_i64(1, 2);
    let v = ctx.var;
    let hi = if periods == 1 {
        "pi".to_owned()
    } else {
        format!("{periods}*pi")
    };
    let body = format!(
        "integral_def({{0}},{{{hi}}},{{{}}},{{{v}}})",
        mul_coeff(k, &format!("sin({{{v}}})"))
    );
    area_case(&body, v, (2 * k * periods) as f64)
}
