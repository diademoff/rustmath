//! M3 `T6` definite, evaluation-bar, improper, interior-pole, and double integral families.

use core::f64::consts::PI;

use math_core::{DivergenceKind, MethodId};

use crate::families::helpers::{VARS_NONE, VARS_SINGLE};
use crate::fmt_expr::{frac, lin2, linear, mul_coeff, quadratic, wrap};
use crate::registry::{FamilySpec, GenCtx, Tag};
use crate::truth::{AnswerKind, BuiltCase, ExpectedOutcome, PlantedTruth};
use crate::types::{Tier, Topic};

/// `T6` M3 definite, improper, and iterated double integral families.
pub const FAMILIES: &[FamilySpec] = &[
    FamilySpec {
        id: "m3_int_definite",
        tier: Tier::T6,
        topic: Topic::Integrals,
        difficulty_weight: 50,
        expected_methods: &[MethodId::IntegralDefinite],
        tags: &[],
        allowed_vars: VARS_SINGLE,
        build: build_definite,
    },
    FamilySpec {
        id: "m3_int_interior_pole",
        tier: Tier::T6,
        topic: Topic::Integrals,
        difficulty_weight: 55,
        expected_methods: &[],
        tags: &[Tag::InteriorPole, Tag::OutOfScope],
        allowed_vars: VARS_SINGLE,
        build: build_interior_pole,
    },
    FamilySpec {
        id: "m3_int_improper",
        tier: Tier::T6,
        topic: Topic::Integrals,
        difficulty_weight: 60,
        expected_methods: &[MethodId::IntegralImproper],
        tags: &[Tag::Diverges],
        allowed_vars: VARS_SINGLE,
        build: build_improper,
    },
    FamilySpec {
        id: "m3_int_endpoint_rev",
        tier: Tier::T6,
        topic: Topic::Integrals,
        difficulty_weight: 65,
        expected_methods: &[MethodId::IntegralImproper, MethodId::IntegralDefinite],
        tags: &[],
        allowed_vars: VARS_SINGLE,
        build: build_endpoint_rev,
    },
    FamilySpec {
        id: "m3_int_double",
        tier: Tier::T6,
        topic: Topic::Integrals,
        difficulty_weight: 70,
        expected_methods: &[MethodId::IntegralDefinite],
        tags: &[],
        allowed_vars: VARS_NONE,
        build: build_double,
    },
];

fn def_val(body: &str, var: Option<&'static str>, val: f64) -> BuiltCase {
    BuiltCase {
        protocol: wrap(body),
        opts: Default::default(),
        expected: ExpectedOutcome::Solved(AnswerKind::Expr),
        truth: PlantedTruth::ExactValue(val),
        var,
        notes: None,
    }
}

fn build_definite(ctx: &mut GenCtx) -> BuiltCase {
    let max_c = ctx.scaled(9, 15);
    let a = ctx.rng.range_i64(0, 4);
    let b = a + ctx.rng.range_i64(1, 5);
    let c = ctx.rng.range_i64(1, max_c);
    let d = ctx.rng.range_i64(1, max_c);
    let v = ctx.var;
    if ctx.rng.chance(30) {
        let body = quadratic(c, d, 0, v);
        let val = (c * b * b + d * b - (c * a * a + d * a)) as f64;
        return def_val(
            &format!("integralrightdash({{{body}}},{{{v}}},{{{a}}},{{{b}}})"),
            Some(v),
            val,
        );
    }
    match ctx.rng.range_usize(0, 2) {
        0 => {
            let q = quadratic(c, -1, d, v);
            let ant = |x: i64| {
                let xf = x as f64;
                c as f64 * xf.powi(3) / 3.0 - 0.5 * xf * xf + d as f64 * xf
            };
            def_val(
                &format!("integral_def({{{a}}},{{{b}}},{{{q}}},{{{v}}})"),
                Some(v),
                ant(b) - ant(a),
            )
        }
        1 => {
            let shift = ctx.rng.range_i64(1, 6);
            let term = mul_coeff(c, &format!("sin({{{v}}})"));
            def_val(
                &format!("integral_def({{0}},{{frac({{pi}},{{2}})}},{{{term}+{shift}}},{{{v}}})"),
                Some(v),
                c as f64 + shift as f64 * PI * 0.5,
            )
        }
        _ => {
            let hi = ctx.rng.range_i64(1, 3);
            let shift = ctx.rng.range_i64(1, 6);
            let term = mul_coeff(c, &format!("\\e^{v}"));
            def_val(
                &format!("integral_def({{0}},{{{hi}}},{{{term}+{shift}}},{{{v}}})"),
                Some(v),
                c as f64 * ((hi as f64).exp() - 1.0) + (shift * hi) as f64,
            )
        }
    }
}

fn build_interior_pole(ctx: &mut GenCtx) -> BuiltCase {
    let max_c = ctx.scaled(9, 14);
    let lo = -ctx.rng.range_i64(1, max_c);
    let hi = ctx.rng.range_i64(1, max_c);
    let k = ctx.rng.range_i64(1, max_c);
    let v = ctx.var;
    let f = frac(&k.to_string(), &format!("{v}^2"));
    BuiltCase {
        protocol: wrap(&format!("integral_def({{{lo}}},{{{hi}}},{{{f}}},{{{v}}})")),
        opts: Default::default(),
        expected: ExpectedOutcome::OutOfScope,
        truth: PlantedTruth::StructuralOnly,
        var: Some(v),
        notes: Some("interior-pole"),
    }
}

fn build_improper(ctx: &mut GenCtx) -> BuiltCase {
    let max_c = ctx.scaled(16, 24);
    let a = ctx.rng.range_i64(1, max_c);
    let k = ctx.rng.range_i64(1, 14);
    let v = ctx.var;
    match ctx.rng.range_usize(0, 3) {
        0 => {
            let lo = ctx.rng.range_i64(1, 6);
            let f = frac(&a.to_string(), &format!("{v}^2"));
            def_val(
                &format!("integral_def({{{lo}}},{{inf}},{{{f}}},{{{v}}})"),
                Some(v),
                a as f64 / lo as f64,
            )
        }
        1 => def_val(
            &format!(
                "integral_def({{0}},{{inf}},{{{}}},{{{v}}})",
                mul_coeff(k, &format!("\\e^({})", linear(-a, 0, v)))
            ),
            Some(v),
            k as f64 / a as f64,
        ),
        2 => {
            let f = frac(&k.to_string(), &quadratic(1, 0, a * a, v));
            def_val(
                &format!("integral_def({{0}},{{inf}},{{{f}}},{{{v}}})"),
                Some(v),
                k as f64 * PI / (2 * a) as f64,
            )
        }
        _ => {
            let lo = ctx.rng.range_i64(1, 8);
            let f = frac(&a.to_string(), v);
            BuiltCase {
                protocol: wrap(&format!("integral_def({{{lo}}},{{inf}},{{{f}}},{{{v}}})")),
                opts: Default::default(),
                expected: ExpectedOutcome::Diverges(DivergenceKind::PosInfinity),
                truth: PlantedTruth::StructuralOnly,
                var: Some(v),
                notes: Some("diverges"),
            }
        }
    }
}

fn build_endpoint_rev(ctx: &mut GenCtx) -> BuiltCase {
    let max_c = ctx.scaled(8, 14);
    let v = ctx.var;
    if ctx.rng.chance(45) {
        let a = ctx.rng.range_i64(1, 5);
        let k = ctx.rng.range_i64(1, max_c);
        let f = frac(&k.to_string(), &format!("root2({{{v}}})"));
        return def_val(
            &format!("integral_def({{0}},{{{}}},{{{f}}},{{{v}}})", a * a),
            Some(v),
            (2 * k * a) as f64,
        );
    }
    // Reversed bounds hi > lo flip the definite integral sign.
    let lo = ctx.rng.range_i64(0, 3);
    let hi = lo + ctx.rng.range_i64(1, 5);
    let c = ctx.rng.range_i64(1, max_c);
    let b = ctx.rng.nonzero_i64(-max_c, max_c);
    let d = ctx.rng.range_i64(1, max_c);
    let q = quadratic(c, b, d, v);
    let ant = |x: i64| {
        let xf = x as f64;
        c as f64 * xf.powi(3) / 3.0 + 0.5 * b as f64 * xf * xf + d as f64 * xf
    };
    def_val(
        &format!("integral_def({{{hi}}},{{{lo}}},{{{q}}},{{{v}}})"),
        Some(v),
        ant(lo) - ant(hi),
    )
}

fn build_double(ctx: &mut GenCtx) -> BuiltCase {
    let max_c = ctx.scaled(5, 8);
    let a = ctx.rng.range_i64(0, 2);
    let b = a + ctx.rng.range_i64(1, 3);
    let c = ctx.rng.range_i64(0, 2);
    let d = c + ctx.rng.range_i64(1, 3);
    let p = ctx.rng.range_i64(1, max_c);
    let q = ctx.rng.range_i64(1, max_c);
    // Inner integrates y over [c, d]; outer integrates x over [a, b].
    let val = (d - c) as f64 * p as f64 * (b * b - a * a) as f64 * 0.5
        + (b - a) as f64 * q as f64 * (d * d - c * c) as f64 * 0.5;
    let body = format!(
        "integral_def({{{a}}},{{{b}}},{{integral_def({{{c}}},{{{d}}},{{{}}},{{y}})}},{{x}})",
        lin2(p, q)
    );
    def_val(&body, None, val)
}
