//! M2 `T3` algebraic equation families: higher-degree polynomials, rational, and radical.

use math_core::MethodId;

use crate::families::helpers::{VARS_SINGLE, roots_sorted, roots_with_mult};
use crate::fmt_expr::{frac, linear, poly_desc, wrap};
use crate::registry::{FamilySpec, GenCtx, Tag};
use crate::truth::{AnswerKind, BuiltCase, ExpectedOutcome, PlantedTruth};
use crate::types::{Tier, Topic};

/// `T3` M2 algebraic equation families.
pub const FAMILIES: &[FamilySpec] = &[
    FamilySpec {
        id: "m2_eq_higher_poly",
        tier: Tier::T3,
        topic: Topic::AlgebraEquations,
        difficulty_weight: 40,
        expected_methods: &[MethodId::HigherPolyRationalRoots],
        tags: &[],
        allowed_vars: VARS_SINGLE,
        build: build_higher_poly,
    },
    FamilySpec {
        id: "m2_eq_rational",
        tier: Tier::T3,
        topic: Topic::AlgebraEquations,
        difficulty_weight: 50,
        expected_methods: &[MethodId::RationalEqStandard],
        tags: &[Tag::NoSolution],
        allowed_vars: VARS_SINGLE,
        build: build_rational,
    },
    FamilySpec {
        id: "m2_eq_two_frac",
        tier: Tier::T3,
        topic: Topic::AlgebraEquations,
        difficulty_weight: 55,
        expected_methods: &[MethodId::RationalEqStandard],
        tags: &[],
        allowed_vars: VARS_SINGLE,
        build: build_two_frac,
    },
    FamilySpec {
        id: "m2_eq_radical",
        tier: Tier::T3,
        topic: Topic::AlgebraEquations,
        difficulty_weight: 60,
        expected_methods: &[MethodId::RadicalEqIsolateSquare],
        tags: &[Tag::NoSolution, Tag::ExtraneousRoot],
        allowed_vars: VARS_SINGLE,
        build: build_radical,
    },
];

fn build_higher_poly(ctx: &mut GenCtx) -> BuiltCase {
    let cap = ctx.scaled(6, 9);
    if ctx.rng.chance(20) {
        let r1 = ctx.rng.range_i64(1, cap);
        let r2 = ctx.rng.range_i64(1, cap);
        let b = -(r1 * r1 + r2 * r2);
        let c = r1 * r1 * r2 * r2;
        let poly = poly_desc(&[1, 0, b, 0, c], ctx.var);
        let vals = vec![-(r1 as f64), -(r2 as f64), r1 as f64, r2 as f64];
        BuiltCase {
            protocol: wrap(&format!("{poly}=0")),
            opts: Default::default(),
            expected: ExpectedOutcome::Solved(AnswerKind::RootSet),
            truth: roots_with_mult(vals),
            var: Some(ctx.var),
            notes: None,
        }
    } else {
        let r1 = ctx.rng.range_i64(-cap, cap);
        let r2 = ctx.rng.nonzero_i64(-cap, cap);
        let r3 = ctx.rng.nonzero_i64(-cap, cap);
        let c2 = -(r1 + r2 + r3);
        let c1 = r1 * r2 + r1 * r3 + r2 * r3;
        let c0 = -(r1 * r2 * r3);
        let poly = poly_desc(&[1, c2, c1, c0], ctx.var);
        let vals = vec![r1 as f64, r2 as f64, r3 as f64];
        BuiltCase {
            protocol: wrap(&format!("{poly}=0")),
            opts: Default::default(),
            expected: ExpectedOutcome::Solved(AnswerKind::RootSet),
            truth: roots_with_mult(vals),
            var: Some(ctx.var),
            notes: None,
        }
    }
}

fn build_rational(ctx: &mut GenCtx) -> BuiltCase {
    let max_c = ctx.scaled(5, 9);
    let pole = ctx.rng.nonzero_i64(-max_c, max_c);
    if ctx.rng.chance(15) {
        let lin = linear(1, -pole, ctx.var);
        return BuiltCase {
            protocol: wrap(&format!("{}=0", frac(&lin, &lin))),
            opts: Default::default(),
            expected: ExpectedOutcome::NoSolution,
            truth: PlantedTruth::StructuralOnly,
            var: Some(ctx.var),
            notes: Some("no-solution"),
        };
    }
    let a = ctx.rng.range_i64(1, 4);
    let mut b = ctx.rng.nonzero_i64(-max_c, max_c);
    if a * pole + b == 0 {
        b += if b >= 0 { 1 } else { -1 };
    }
    let mut d = ctx.rng.nonzero_i64(-4, 4);
    if d == a {
        d = a + 1;
    }
    let lhs = frac(&linear(a, b, ctx.var), &linear(1, -pole, ctx.var));
    // (a*x + b)/(x - pole) = d  =>  (a - d)*x = -d*pole - b.
    let root = (-d * pole - b) as f64 / (a - d) as f64;
    BuiltCase {
        protocol: wrap(&format!("{lhs}={d}")),
        opts: Default::default(),
        expected: ExpectedOutcome::Solved(AnswerKind::RootSet),
        truth: roots_sorted(vec![root]),
        var: Some(ctx.var),
        notes: None,
    }
}

fn build_two_frac(ctx: &mut GenCtx) -> BuiltCase {
    let max_c = ctx.scaled(6, 12);
    let p1 = ctx.rng.nonzero_i64(-max_c, max_c);
    let mut p2 = ctx.rng.nonzero_i64(-max_c, max_c);
    if p2 == p1 {
        p2 = -p1;
    }
    let a = ctx.rng.nonzero_i64(-6, 6);
    let mut b = ctx.rng.nonzero_i64(-6, 6);
    if a + b == 0 {
        b += if b > 0 { 1 } else { -1 };
    }
    // a/(v - p1) + b/(v - p2) = 0 => v = (a*p2 + b*p1)/(a + b), never equal to p1 or p2.
    let f1 = frac(&a.to_string(), &linear(1, -p1, ctx.var));
    let f2 = frac(&b.to_string(), &linear(1, -p2, ctx.var));
    let root = (a * p2 + b * p1) as f64 / (a + b) as f64;
    BuiltCase {
        protocol: wrap(&format!("{f1}+{f2}=0")),
        opts: Default::default(),
        expected: ExpectedOutcome::Solved(AnswerKind::RootSet),
        truth: roots_sorted(vec![root]),
        var: Some(ctx.var),
        notes: None,
    }
}

fn build_radical(ctx: &mut GenCtx) -> BuiltCase {
    let max_c = ctx.scaled(10, 16);
    if ctx.rng.chance(15) {
        let b = ctx.rng.range_i64(1, max_c);
        let neg = -ctx.rng.range_i64(1, 10);
        let body = format!("root2({{{}}})={neg}", linear(1, b, ctx.var));
        return BuiltCase {
            protocol: wrap(&body),
            opts: Default::default(),
            expected: ExpectedOutcome::NoSolution,
            truth: PlantedTruth::StructuralOnly,
            var: Some(ctx.var),
            notes: Some("no-solution"),
        };
    }
    if ctx.rng.chance(40) {
        return build_radical_linear_rhs(ctx, max_c);
    }
    let a = ctx.rng.range_i64(1, 6);
    let b = ctx.rng.range_i64(-max_c, max_c);
    let rhs = ctx.rng.range_i64(1, 10);
    let body = format!("root2({{{}}})={rhs}", linear(a, b, ctx.var));
    let root = (rhs * rhs - b) as f64 / a as f64;
    BuiltCase {
        protocol: wrap(&body),
        opts: Default::default(),
        expected: ExpectedOutcome::Solved(AnswerKind::RootSet),
        truth: roots_sorted(vec![root]),
        var: Some(ctx.var),
        notes: None,
    }
}

fn build_radical_linear_rhs(ctx: &mut GenCtx, max_c: i64) -> BuiltCase {
    let k = ctx.rng.range_i64(1, max_c);
    let m = ctx.rng.range_i64(-6, 5);
    let body = format!(
        "root2({{{}}})={}",
        linear(1, k, ctx.var),
        linear(1, m, ctx.var)
    );
    // x + k = (x + m)^2 => x^2 + (2m - 1)x + (m^2 - k) = 0, with x + m >= 0.
    let disc = 4 * k - 4 * m + 1;
    let mut valid = Vec::new();
    if disc >= 0 {
        let sd = (disc as f64).sqrt();
        let b = (2 * m - 1) as f64;
        for r in [(-b - sd) * 0.5, (-b + sd) * 0.5] {
            if r + m as f64 >= -1e-12 {
                valid.push(r);
            }
        }
    }
    let (expected, truth) = if valid.is_empty() {
        (ExpectedOutcome::NoSolution, PlantedTruth::StructuralOnly)
    } else {
        (
            ExpectedOutcome::Solved(AnswerKind::RootSet),
            roots_sorted(valid),
        )
    };
    BuiltCase {
        protocol: wrap(&body),
        opts: Default::default(),
        expected,
        truth,
        var: Some(ctx.var),
        notes: Some("extraneous-root"),
    }
}
