//! M3 `T5` exact trigonometric, inverse-trig, and hyperbolic evaluation families.

use core::f64::consts::PI;

use math_core::MethodId;

use crate::families::helpers::VARS_NONE;
use crate::fmt_expr::{mul_coeff, wrap};
use crate::registry::{FamilySpec, GenCtx, Tag};
use crate::truth::{AnswerKind, BuiltCase, ExpectedOutcome, PlantedTruth};
use crate::types::{Tier, Topic};

const M_TRIG: &[MethodId] = &[MethodId::TrigStandard];

/// `(protocol, num, den)` representing `num * pi / den`.
const EXACT_ANGLES: &[(&str, i64, i64)] = &[
    ("0", 0, 1),
    ("frac({pi},{6})", 1, 6),
    ("frac({pi},{4})", 1, 4),
    ("frac({pi},{3})", 1, 3),
    ("frac({pi},{2})", 1, 2),
    ("frac({2*pi},{3})", 2, 3),
    ("frac({3*pi},{4})", 3, 4),
    ("frac({5*pi},{6})", 5, 6),
    ("pi", 1, 1),
    ("frac({7*pi},{6})", 7, 6),
    ("frac({5*pi},{4})", 5, 4),
    ("frac({4*pi},{3})", 4, 3),
    ("frac({3*pi},{2})", 3, 2),
    ("frac({5*pi},{3})", 5, 3),
    ("frac({7*pi},{4})", 7, 4),
    ("frac({11*pi},{6})", 11, 6),
];

const TAN_SAFE_ANGLES: &[(&str, i64, i64)] = &[
    ("0", 0, 1),
    ("frac({pi},{6})", 1, 6),
    ("frac({pi},{4})", 1, 4),
    ("frac({pi},{3})", 1, 3),
    ("frac({2*pi},{3})", 2, 3),
    ("frac({3*pi},{4})", 3, 4),
    ("frac({5*pi},{6})", 5, 6),
    ("pi", 1, 1),
];

/// `T5` M3 trigonometry families.
pub const FAMILIES: &[FamilySpec] = &[
    FamilySpec {
        id: "m3_trig_exact",
        tier: Tier::T5,
        topic: Topic::Trigonometry,
        difficulty_weight: 10,
        expected_methods: M_TRIG,
        tags: &[Tag::BoundedSpace],
        allowed_vars: VARS_NONE,
        build: build_exact,
    },
    FamilySpec {
        id: "m3_trig_inverse",
        tier: Tier::T5,
        topic: Topic::Trigonometry,
        difficulty_weight: 15,
        expected_methods: M_TRIG,
        tags: &[Tag::BoundedSpace],
        allowed_vars: VARS_NONE,
        build: build_inverse,
    },
    FamilySpec {
        id: "m3_trig_hyp_sum",
        tier: Tier::T5,
        topic: Topic::Trigonometry,
        difficulty_weight: 20,
        expected_methods: M_TRIG,
        tags: &[],
        allowed_vars: VARS_NONE,
        build: build_hyp_sum,
    },
    FamilySpec {
        id: "m3_trig_deg_recip",
        tier: Tier::T5,
        topic: Topic::Trigonometry,
        difficulty_weight: 25,
        expected_methods: M_TRIG,
        tags: &[],
        allowed_vars: VARS_NONE,
        build: build_deg_recip,
    },
];

fn trig_case(body: &str, value: f64) -> BuiltCase {
    BuiltCase {
        protocol: wrap(body),
        opts: Default::default(),
        expected: ExpectedOutcome::Solved(AnswerKind::Expr),
        truth: PlantedTruth::ExactValue(value),
        var: None,
        notes: None,
    }
}

fn rad(num: i64, den: i64) -> f64 {
    (num as f64) * PI / (den as f64)
}

fn build_exact(ctx: &mut GenCtx) -> BuiltCase {
    match ctx.rng.range_usize(0, 2) {
        0 => {
            let &(s, n, d) = ctx.rng.pick(EXACT_ANGLES).unwrap_or(&EXACT_ANGLES[1]);
            trig_case(&format!("sin({{{s}}})"), rad(n, d).sin())
        }
        1 => {
            let &(s, n, d) = ctx.rng.pick(EXACT_ANGLES).unwrap_or(&EXACT_ANGLES[1]);
            trig_case(&format!("cos({{{s}}})"), rad(n, d).cos())
        }
        _ => {
            let &(s, n, d) = ctx.rng.pick(TAN_SAFE_ANGLES).unwrap_or(&TAN_SAFE_ANGLES[2]);
            trig_case(&format!("tan({{{s}}})"), rad(n, d).tan())
        }
    }
}

fn build_inverse(ctx: &mut GenCtx) -> BuiltCase {
    let sc: &[(&str, f64)] = &[
        ("0", 0.0),
        ("frac({1},{2})", 0.5),
        ("frac({-1},{2})", -0.5),
        ("1", 1.0),
        ("-1", -1.0),
    ];
    let at: &[(&str, f64)] = &[
        ("0", 0.0),
        ("1", 1.0),
        ("-1", -1.0),
        ("root2({3})", 3.0_f64.sqrt()),
        ("-root2({3})", -(3.0_f64.sqrt())),
    ];
    match ctx.rng.range_usize(0, 2) {
        0 => {
            let &(s, v) = ctx.rng.pick(sc).unwrap_or(&sc[1]);
            trig_case(&format!("asin({{{s}}})"), v.asin())
        }
        1 => {
            let &(s, v) = ctx.rng.pick(sc).unwrap_or(&sc[1]);
            trig_case(&format!("acos({{{s}}})"), v.acos())
        }
        _ => {
            let &(s, v) = ctx.rng.pick(at).unwrap_or(&at[1]);
            trig_case(&format!("atan({{{s}}})"), v.atan())
        }
    }
}

fn build_hyp_sum(ctx: &mut GenCtx) -> BuiltCase {
    let &(s1, n1, d1) = ctx.rng.pick(EXACT_ANGLES).unwrap_or(&EXACT_ANGLES[1]);
    let &(s2, n2, d2) = ctx.rng.pick(EXACT_ANGLES).unwrap_or(&EXACT_ANGLES[3]);
    let k = ctx.rng.range_i64(1, ctx.scaled(3, 6));
    if ctx.rng.chance(15) {
        let hyp: &[(&str, f64)] = &[
            ("cosh({0})", 1.0),
            ("sinh({0})", 0.0),
            ("tanh({0})", 0.0),
            ("asinh({0})", 0.0),
            ("atanh({0})", 0.0),
            ("cosh({0})+sinh({0})", 1.0),
        ];
        let &(h, hv) = ctx.rng.pick(hyp).unwrap_or(&hyp[0]);
        let term = mul_coeff(k, &format!("sin({{{s1}}})"));
        trig_case(&format!("{term}+{h}"), k as f64 * rad(n1, d1).sin() + hv)
    } else {
        let term = mul_coeff(k, &format!("sin({{{s1}}})"));
        let body = format!("{term}+cos({{{s2}}})");
        let val = k as f64 * rad(n1, d1).sin() + rad(n2, d2).cos();
        trig_case(&body, val)
    }
}

fn build_deg_recip(ctx: &mut GenCtx) -> BuiltCase {
    const DEG_ANGLES: &[i64] = &[-60, -45, -30, 0, 30, 45, 60, 120, 135, 150, 180];
    const RECIP_ANGLES: &[(&str, i64, i64)] = &[
        ("frac({pi},{6})", 1, 6),
        ("frac({pi},{4})", 1, 4),
        ("frac({pi},{3})", 1, 3),
        ("frac({2*pi},{3})", 2, 3),
        ("frac({3*pi},{4})", 3, 4),
        ("frac({5*pi},{6})", 5, 6),
    ];
    let max_k = ctx.scaled(5, 10);
    let k = ctx.rng.range_i64(1, max_k);
    let shift = ctx.rng.range_i64(-max_k, max_k);
    match ctx.rng.range_usize(0, 2) {
        0 => {
            let deg = *ctx.rng.pick(DEG_ANGLES).unwrap_or(&30);
            let r = (deg as f64) * PI / 180.0;
            let (fn_name, val) = match ctx.rng.range_usize(0, 2) {
                0 => ("sin", r.sin()),
                1 => ("cos", r.cos()),
                _ => ("tan", r.tan()),
            };
            let term = mul_coeff(k, &format!("{fn_name}({{deg({{{deg}}})}})"));
            let body = if shift == 0 {
                term
            } else if shift > 0 {
                format!("{term}+{shift}")
            } else {
                format!("{term}{shift}")
            };
            trig_case(&body, k as f64 * val + shift as f64)
        }
        1 => {
            let &(s, n, d) = ctx.rng.pick(RECIP_ANGLES).unwrap_or(&RECIP_ANGLES[0]);
            let r = rad(n, d);
            let (fn_name, val) = match ctx.rng.range_usize(0, 2) {
                0 => ("sec", 1.0 / r.cos()),
                1 => ("csc", 1.0 / r.sin()),
                _ => ("cot", r.cos() / r.sin()),
            };
            let term = mul_coeff(k, &format!("{fn_name}({{{s}}})"));
            let body = if shift == 0 {
                term
            } else if shift > 0 {
                format!("{term}+{shift}")
            } else {
                format!("{term}{shift}")
            };
            trig_case(&body, k as f64 * val + shift as f64)
        }
        _ => {
            let deg = *ctx.rng.pick(DEG_ANGLES).unwrap_or(&45);
            let &(s, n, d) = ctx.rng.pick(RECIP_ANGLES).unwrap_or(&RECIP_ANGLES[1]);
            let r_deg = (deg as f64) * PI / 180.0;
            let term = mul_coeff(k, &format!("sin({{deg({{{deg}}})}})"));
            let body = format!("{term}+sec({{{s}}})");
            trig_case(&body, k as f64 * r_deg.sin() + 1.0 / rad(n, d).cos())
        }
    }
}
