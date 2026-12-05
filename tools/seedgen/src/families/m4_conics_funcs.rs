//! `T7` M4 conic-section and function-analysis families with independent planted truth.
//!
//! Every kind, center, intercept, and parity below is derived from integer
//! generator parameters; nothing here calls the solver, parser, or verifier.

use math_core::MethodId;
use math_core::ast::{AnalysisMode, ConicKind, Parity};

use crate::families::helpers::VARS_NONE;
use crate::fmt_expr::wrap;
use crate::registry::{FamilySpec, GenCtx, Tag};
use crate::truth::{AnswerKind, BuiltCase, ExpectedOutcome, PlantedTruth};
use crate::types::{ProblemOpts, Tier, Topic};

/// All `T7` conic-section and function-analysis families.
pub const FAMILIES: &[FamilySpec] = &[
    FamilySpec {
        id: "m4_conic_central",
        tier: Tier::T7,
        topic: Topic::Conics,
        difficulty_weight: 10,
        expected_methods: &[MethodId::ConicClassify],
        tags: &[],
        allowed_vars: VARS_NONE,
        build: build_central,
    },
    FamilySpec {
        id: "m4_conic_parhyp",
        tier: Tier::T7,
        topic: Topic::Conics,
        difficulty_weight: 20,
        expected_methods: &[MethodId::ConicClassify],
        tags: &[],
        allowed_vars: VARS_NONE,
        build: build_parhyp,
    },
    FamilySpec {
        id: "m4_conic_degenerate",
        tier: Tier::T7,
        topic: Topic::Conics,
        difficulty_weight: 30,
        expected_methods: &[MethodId::ConicClassify],
        tags: &[Tag::BoundedSpace],
        allowed_vars: VARS_NONE,
        build: build_degenerate,
    },
    FamilySpec {
        id: "m4_func_poly",
        tier: Tier::T7,
        topic: Topic::Functions,
        difficulty_weight: 40,
        expected_methods: &[MethodId::FunctionAnalyze],
        tags: &[],
        allowed_vars: VARS_NONE,
        build: build_func_poly,
    },
    FamilySpec {
        id: "m4_func_rational",
        tier: Tier::T7,
        topic: Topic::Functions,
        difficulty_weight: 50,
        expected_methods: &[MethodId::FunctionAnalyze],
        tags: &[Tag::BoundedSpace],
        allowed_vars: VARS_NONE,
        build: build_func_rational,
    },
];

/// Formats `(v-h)^2` in keyboard-protocol syntax.
fn sq(var: &str, h: i64) -> String {
    if h == 0 {
        format!("{var}^2")
    } else if h > 0 {
        format!("({var}-{h})^2")
    } else {
        format!("({var}+{})^2", -h)
    }
}

fn conic_opts() -> ProblemOpts {
    ProblemOpts {
        analysis_mode: Some(AnalysisMode::ConicSection),
        ..ProblemOpts::default()
    }
}

fn conic_case(body: String, kind: ConicKind, center: Option<(f64, f64)>) -> BuiltCase {
    BuiltCase {
        protocol: wrap(&format!("{body}=0")),
        opts: conic_opts(),
        expected: ExpectedOutcome::Solved(AnswerKind::Conic),
        truth: PlantedTruth::ConicExpect { kind, center },
        var: None,
        notes: None,
    }
}

fn build_central(ctx: &mut GenCtx) -> BuiltCase {
    let index = ctx.local_seed / 2;
    let h = (index % 7) as i64 - 3;
    let w = (index / 7 % 7) as i64 - 3;
    if ctx.local_seed.is_multiple_of(2) {
        let r = 1 + (index / 49 % 4) as i64;
        conic_case(
            format!("{}+{}-{}", sq("x", h), sq("y", w), r * r),
            ConicKind::Circle,
            Some((h as f64, w as f64)),
        )
    } else {
        let a = 1 + (index / 49 % 3) as i64;
        let b = 1 + (index / 147 % 3) as i64;
        let (a, b) = if a == b { (a, b % 3 + 1) } else { (a, b) };
        conic_case(
            format!(
                "frac({{{}}},{{{}}})+frac({{{}}},{{{}}})-1",
                sq("x", h),
                a * a,
                sq("y", w),
                b * b
            ),
            ConicKind::Ellipse,
            Some((h as f64, w as f64)),
        )
    }
}

fn signed_term(coeff: i64, var: &str) -> String {
    if coeff > 0 {
        format!("-{coeff}*{var}")
    } else {
        format!("+{}*{var}", -coeff)
    }
}

fn build_parhyp(ctx: &mut GenCtx) -> BuiltCase {
    let index = ctx.local_seed / 3;
    match ctx.local_seed % 3 {
        0 => {
            let mag = 1 + (index % 9) as i64;
            let c = if index % 18 < 9 { mag } else { -mag };
            conic_case(
                format!("x^2{}", signed_term(c, "y")),
                ConicKind::Parabola,
                None,
            )
        }
        1 => {
            let mag = 1 + (index % 9) as i64;
            let c = if index % 18 < 9 { mag } else { -mag };
            conic_case(
                format!("y^2{}", signed_term(c, "x")),
                ConicKind::Parabola,
                None,
            )
        }
        _ => {
            let slot = index % 450;
            if slot < 441 {
                let h = (slot % 7) as i64 - 3;
                let w = (slot / 7 % 7) as i64 - 3;
                let a = 1 + (slot / 49 % 3) as i64;
                let b = 1 + (slot / 147 % 3) as i64;
                conic_case(
                    format!(
                        "frac({{{}}},{{{}}})-frac({{{}}},{{{}}})-1",
                        sq("x", h),
                        a * a,
                        sq("y", w),
                        b * b
                    ),
                    ConicKind::Hyperbola,
                    Some((h as f64, w as f64)),
                )
            } else {
                let c = 1 + (slot - 441) as i64;
                conic_case(format!("x*y-{c}"), ConicKind::Hyperbola, None)
            }
        }
    }
}

fn build_degenerate(ctx: &mut GenCtx) -> BuiltCase {
    let (body, kind) = match ctx.local_seed % 3 {
        0 => ("x^2+y^2", ConicKind::DegeneratePoint),
        1 => ("x^2-y^2", ConicKind::DegenerateLines),
        _ => ("x^2+y^2+1", ConicKind::DegenerateEmpty),
    };
    conic_case(body.to_owned(), kind, None)
}

fn func_opts() -> ProblemOpts {
    ProblemOpts {
        analysis_mode: Some(AnalysisMode::FunctionProperties),
        ..ProblemOpts::default()
    }
}

fn func_case(
    body: String,
    parity: Parity,
    x_intercepts: Vec<f64>,
    y_intercept: Option<f64>,
) -> BuiltCase {
    BuiltCase {
        protocol: wrap(&body),
        opts: func_opts(),
        expected: ExpectedOutcome::Solved(AnswerKind::FunctionAnalysis),
        truth: PlantedTruth::FuncExpect {
            parity,
            x_intercepts,
            y_intercept,
        },
        var: None,
        notes: None,
    }
}

fn build_func_poly(ctx: &mut GenCtx) -> BuiltCase {
    let index = ctx.local_seed / 4;
    match ctx.local_seed % 4 {
        0 => {
            let r = 1 + (index % 18) as i64;
            func_case(
                format!("x^2-{}", r * r),
                Parity::Even,
                vec![-(r as f64), r as f64],
                Some(-(r * r) as f64),
            )
        }
        1 => {
            let r1 = (index % 19) as i64 - 9;
            let r2 = r1 + 1;
            let (b, c) = (-(r1 + r2), r1 * r2);
            let mut poly = String::from("x^2");
            if b != 0 {
                poly.push_str(if b > 0 { "+" } else { "-" });
                poly.push_str(&format!("{}*x", b.abs()));
            }
            if c != 0 {
                poly.push_str(if c > 0 { "+" } else { "-" });
                poly.push_str(&c.abs().to_string());
            }
            let mut roots = vec![r1 as f64, r2 as f64];
            roots.sort_by(f64::total_cmp);
            func_case(poly, Parity::Neither, roots, Some(c as f64))
        }
        2 => {
            let r = 1 + (index % 18) as i64;
            func_case(
                format!("x^3-{}*x", r * r),
                Parity::Odd,
                vec![-(r as f64), 0.0, r as f64],
                Some(0.0),
            )
        }
        _ => {
            let r1 = (index % 19) as i64 - 9;
            let (r2, r3) = (r1 + 1, r1 + 3);
            let b = -(r1 + r2 + r3);
            let c = r1 * r2 + r1 * r3 + r2 * r3;
            let d = -(r1 * r2 * r3);
            let mut poly = String::from("x^3");
            for (coeff, suffix) in [(b, "*x^2"), (c, "*x"), (d, "")] {
                if coeff != 0 {
                    poly.push_str(if coeff > 0 { "+" } else { "-" });
                    if suffix == "*x^2" || suffix == "*x" {
                        poly.push_str(&format!("{}{suffix}", coeff.abs()));
                    } else {
                        poly.push_str(&coeff.abs().to_string());
                    }
                }
            }
            let mut roots = vec![r1 as f64, r2 as f64, r3 as f64];
            roots.sort_by(f64::total_cmp);
            func_case(poly, Parity::Neither, roots, Some(d as f64))
        }
    }
}

fn build_func_rational(ctx: &mut GenCtx) -> BuiltCase {
    let slot = ctx.local_seed % 11;
    if slot < 10 {
        let mag = 1 + (slot % 5) as i64;
        let a = if slot < 5 { mag } else { -mag };
        let den = if a > 0 {
            format!("x-{a}")
        } else {
            format!("x+{}", -a)
        };
        func_case(
            format!("frac({{1}},{{{den}}})"),
            Parity::Neither,
            Vec::new(),
            Some(-1.0 / a as f64),
        )
    } else {
        func_case(
            "frac({x},{x^2+1})".to_owned(),
            Parity::Odd,
            vec![0.0],
            Some(0.0),
        )
    }
}
