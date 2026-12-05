//! `T7` M4 finite-sum and series families with independent planted truth.
//!
//! Every sum, verdict, and radius below is derived from integer generator
//! parameters with plain `f64` arithmetic; nothing here calls the solver,
//! parser, or verifier.

use math_core::MethodId;
use math_core::ast::ConvergenceVerdict;

use crate::families::helpers::VARS_NONE;
use crate::fmt_expr::wrap;
use crate::registry::{FamilySpec, GenCtx};
use crate::truth::{AnswerKind, BuiltCase, ExpectedOutcome, PlantedTruth};
use crate::types::{ProblemOpts, Tier, Topic};

/// All `T7` finite-sum and series families.
pub const FAMILIES: &[FamilySpec] = &[
    FamilySpec {
        id: "m4_series_finite",
        tier: Tier::T7,
        topic: Topic::Series,
        difficulty_weight: 10,
        expected_methods: &[MethodId::SumFinite],
        tags: &[],
        allowed_vars: VARS_NONE,
        build: build_finite,
    },
    FamilySpec {
        id: "m4_series_converge",
        tier: Tier::T7,
        topic: Topic::Series,
        difficulty_weight: 20,
        expected_methods: &[MethodId::SeriesConvergence],
        tags: &[],
        allowed_vars: VARS_NONE,
        build: build_converge,
    },
    FamilySpec {
        id: "m4_series_radius",
        tier: Tier::T7,
        topic: Topic::Series,
        difficulty_weight: 30,
        expected_methods: &[MethodId::SeriesRadius],
        tags: &[],
        allowed_vars: VARS_NONE,
        build: build_radius,
    },
];

fn sigma(var: &str, lower: i64, upper: &str, body: &str) -> String {
    wrap(&format!(
        "sigma_def({{{var}}},{{{lower}}},{{{upper}}},{{{body}}})"
    ))
}

fn finite_case(protocol: String, sum: f64) -> BuiltCase {
    BuiltCase {
        protocol,
        opts: ProblemOpts::default(),
        expected: ExpectedOutcome::Solved(AnswerKind::Expr),
        truth: PlantedTruth::ExactValue(sum),
        var: None,
        notes: None,
    }
}

fn build_finite(ctx: &mut GenCtx) -> BuiltCase {
    let index = ctx.local_seed / 3;
    match ctx.local_seed % 3 {
        0 => {
            let upper = 4 + (index % 37) as i64;
            let square = index.is_multiple_of(2);
            let body = if square { "k^2" } else { "k" };
            let sum: f64 = (1..=upper)
                .map(|k| {
                    let v = k as f64;
                    if square { v * v } else { v }
                })
                .sum();
            finite_case(sigma("k", 1, &upper.to_string(), body), sum)
        }
        1 => {
            let upper = 4 + (index % 21) as i64;
            let avals: [i64; 8] = [-4, -3, -2, -1, 1, 2, 3, 4];
            let a = avals[(index / 21 % 8) as usize];
            let b = (index / 168 % 11) as i64 - 5;
            let body = crate::fmt_expr::linear(a, b, "k");
            let sum: f64 = (1..=upper).map(|k| a as f64 * k as f64 + b as f64).sum();
            finite_case(sigma("k", 1, &upper.to_string(), &body), sum)
        }
        _ => {
            let inner = index % 131;
            if inner % 13 < 2 {
                let ratio = 2 + (inner / 13 % 2) as i64;
                let upper = 3 + (inner % 10) as i64;
                let sum: f64 = (0..=upper).map(|k| (ratio as f64).powi(k as i32)).sum();
                finite_case(
                    sigma("k", 0, &upper.to_string(), &format!("{ratio}^k")),
                    sum,
                )
            } else {
                let shift = 1 + (inner / 13 % 3) as i64;
                let upper = 4 + (inner % 13) as i64;
                let sum: f64 = (1..=upper)
                    .map(|k| 1.0 / (k as f64 * (k + shift) as f64))
                    .sum();
                let body = format!("frac({{1}},{{k*(k+{shift})}})");
                finite_case(sigma("k", 1, &upper.to_string(), &body), sum)
            }
        }
    }
}

/// `(numerator, denominator)` ratio catalog: ten convergent, three divergent.
const RATIOS: [(i64, i64); 13] = [
    (1, 2),
    (1, 3),
    (1, 4),
    (2, 3),
    (3, 4),
    (1, 5),
    (-1, 2),
    (-1, 3),
    (-1, 4),
    (2, 1),
    (3, 1),
    (-2, 1),
    (4, 1),
];

fn ratio_body(num: i64, den: i64) -> String {
    if den == 1 {
        if num < 0 {
            format!("({num})^n")
        } else {
            format!("{num}^n")
        }
    } else {
        format!("(frac({{{num}}},{{{den}}}))^n")
    }
}

fn converge_case(protocol: String, verdict: ConvergenceVerdict, sum: Option<f64>) -> BuiltCase {
    BuiltCase {
        protocol,
        opts: ProblemOpts::default(),
        expected: ExpectedOutcome::Solved(AnswerKind::Series),
        truth: PlantedTruth::SeriesExpect {
            verdict: Some(verdict),
            radius: None,
            sum,
        },
        var: None,
        notes: None,
    }
}

fn build_converge(ctx: &mut GenCtx) -> BuiltCase {
    let index = ctx.local_seed / 2;
    match ctx.local_seed % 2 {
        0 => {
            let slot = index % 52;
            let (num, den) = RATIOS[(slot % 13) as usize];
            let lower = (slot / 13) as i64;
            let ratio = num as f64 / den as f64;
            let (verdict, sum) = if ratio.abs() < 1.0 {
                let total = ratio.powi(lower as i32) / (1.0 - ratio);
                (ConvergenceVerdict::ConvergesAbsolutely, Some(total))
            } else {
                (ConvergenceVerdict::Diverges, None)
            };
            converge_case(
                sigma("n", lower, "inf", &ratio_body(num, den)),
                verdict,
                sum,
            )
        }
        _ => {
            let slot = index % 56;
            if slot < 36 {
                let coeff = 1 + (slot % 12) as i64;
                let power = 2 + (slot / 12 % 3) as i64;
                let body = format!("frac({{{coeff}}},{{n^{power}}})");
                converge_case(
                    sigma("n", 1, "inf", &body),
                    ConvergenceVerdict::ConvergesAbsolutely,
                    None,
                )
            } else {
                let inner = slot - 36;
                let lower = (inner / 5) as i64;
                let body = match inner % 5 {
                    0 => "n",
                    1 => "n^2",
                    2 => "n^3",
                    3 => "2^n",
                    _ => "3^n",
                };
                converge_case(
                    sigma("n", lower, "inf", body),
                    ConvergenceVerdict::Diverges,
                    None,
                )
            }
        }
    }
}

fn build_radius(ctx: &mut GenCtx) -> BuiltCase {
    let index = ctx.local_seed / 2;
    let (body, radius, lower) = match ctx.local_seed % 2 {
        0 => {
            let slot = index % 30;
            let mag = 1 + (slot % 5) as i64;
            let center = if slot % 10 < 5 { mag } else { -mag };
            let lower = (slot / 10) as i64;
            let body = if center > 0 {
                format!("(x-{center})^n")
            } else {
                format!("(x+{})^n", -center)
            };
            (body, 1.0, lower)
        }
        _ => {
            let slot = index % 28;
            if slot < 4 {
                ("x^n".to_owned(), 1.0, slot as i64)
            } else {
                let inner = slot - 4;
                let mag = 6 + (inner % 4) as i64;
                let center = if inner % 8 < 4 { mag } else { -mag };
                let lower = (inner / 8) as i64;
                let body = if center > 0 {
                    format!("(x-{center})^n")
                } else {
                    format!("(x+{})^n", -center)
                };
                (body, 1.0, lower)
            }
        }
    };
    BuiltCase {
        protocol: sigma("n", lower, "inf", &body),
        opts: ProblemOpts {
            forced_method: Some("series_radius"),
            ..ProblemOpts::default()
        },
        expected: ExpectedOutcome::Solved(AnswerKind::Series),
        truth: PlantedTruth::SeriesExpect {
            verdict: None,
            radius: Some(radius),
            sum: None,
        },
        var: None,
        notes: None,
    }
}
