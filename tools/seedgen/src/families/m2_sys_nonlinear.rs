//! M2 nonlinear system families: circle+line, symmetric Vieta, and no-solution.

use std::collections::BTreeMap;

use math_core::MethodId;

use crate::families::helpers::VARS_NONE;
use crate::fmt_expr::wrap;
use crate::registry::{FamilySpec, GenCtx, Tag};
use crate::truth::{AnswerKind, BuiltCase, ExpectedOutcome, PlantedTruth};
use crate::types::{ProblemOpts, Tier, Topic};

const M_SYS_NONLINEAR: &[MethodId] = &[MethodId::SystemNonlinear];

/// `T4` multi-solution nonlinear system families.
pub const FAMILIES: &[FamilySpec] = &[
    FamilySpec {
        id: "m2_sys_nonlinear_circle_line",
        tier: Tier::T4,
        topic: Topic::Systems,
        difficulty_weight: 74,
        expected_methods: M_SYS_NONLINEAR,
        tags: &[],
        allowed_vars: VARS_NONE,
        build: build_circle_line,
    },
    FamilySpec {
        id: "m2_sys_nonlinear_elim",
        tier: Tier::T4,
        topic: Topic::Systems,
        difficulty_weight: 75,
        expected_methods: M_SYS_NONLINEAR,
        tags: &[],
        allowed_vars: VARS_NONE,
        build: build_elimination,
    },
    FamilySpec {
        id: "m2_sys_nonlinear_symmetric",
        tier: Tier::T4,
        topic: Topic::Systems,
        difficulty_weight: 76,
        expected_methods: M_SYS_NONLINEAR,
        tags: &[],
        allowed_vars: VARS_NONE,
        build: build_symmetric,
    },
    FamilySpec {
        id: "m2_sys_nonlinear_no_solution",
        tier: Tier::T4,
        topic: Topic::Systems,
        difficulty_weight: 78,
        expected_methods: M_SYS_NONLINEAR,
        tags: &[Tag::NoSolution],
        allowed_vars: VARS_NONE,
        build: build_no_solution,
    },
];

fn opts_vars() -> ProblemOpts {
    ProblemOpts {
        system_vars: Some(vec!["x".to_owned(), "y".to_owned()]),
        ..ProblemOpts::default()
    }
}

fn circle_line(radius: i64, sum: i64) -> String {
    wrap(&format!(
        "system({{=({{x^2+y^2}},{{{radius}}})}},{{=({{x+y}},{{{sum}}})}})"
    ))
}

fn symmetric_protocol(sum: i64, product: i64) -> String {
    wrap(&format!(
        "system({{=({{x+y}},{{{sum}}})}},{{=({{x*y}},{{{product}}})}})"
    ))
}

fn no_solution_protocol(radius: i64, sum: i64) -> String {
    circle_line(radius * radius, sum)
}

fn tuple(x: i64, y: i64) -> BTreeMap<&'static str, f64> {
    BTreeMap::from([("x", x as f64), ("y", y as f64)])
}

fn distinct_pair(ctx: &mut GenCtx) -> (i64, i64) {
    let upper = ctx.scaled(20, 60).max(12);
    let bound = ctx.rng.range_i64(10, upper);
    let x0 = ctx.rng.nonzero_i64(-bound, bound);
    let mut y0 = ctx.rng.nonzero_i64(-bound, bound);
    while y0 == x0 {
        y0 += 1;
    }
    (x0, y0)
}

fn planted_pairs(x0: i64, y0: i64) -> Vec<BTreeMap<&'static str, f64>> {
    let first = tuple(x0, y0);
    let second = tuple(y0, x0);
    if x0 < y0 {
        vec![first, second]
    } else {
        vec![second, first]
    }
}

fn build_circle_line(ctx: &mut GenCtx) -> BuiltCase {
    let (x0, y0) = distinct_pair(ctx);
    let radius = x0 * x0 + y0 * y0;
    let sum = x0 + y0;
    BuiltCase {
        protocol: circle_line(radius, sum),
        opts: opts_vars(),
        expected: ExpectedOutcome::Solved(AnswerKind::SolutionTuples),
        truth: PlantedTruth::SolutionTuples(planted_pairs(x0, y0)),
        var: None,
        notes: Some("circle-line"),
    }
}

fn build_symmetric(ctx: &mut GenCtx) -> BuiltCase {
    let (x0, y0) = distinct_pair(ctx);
    let sum = x0 + y0;
    let product = x0 * y0;
    BuiltCase {
        protocol: symmetric_protocol(sum, product),
        opts: opts_vars(),
        expected: ExpectedOutcome::Solved(AnswerKind::SolutionTuples),
        truth: PlantedTruth::SolutionTuples(planted_pairs(x0, y0)),
        var: None,
        notes: Some("symmetric"),
    }
}

fn build_no_solution(ctx: &mut GenCtx) -> BuiltCase {
    let radius = ctx.rng.range_i64(2, ctx.scaled(60, 200).max(10));
    let sum = 2 * radius + ctx.rng.range_i64(1, ctx.scaled(20, 80).max(5));
    BuiltCase {
        protocol: no_solution_protocol(radius, sum),
        opts: opts_vars(),
        expected: ExpectedOutcome::NoSolution,
        truth: PlantedTruth::StructuralOnly,
        var: None,
        notes: Some("no-solution"),
    }
}

fn build_elimination(ctx: &mut GenCtx) -> BuiltCase {
    let upper = ctx.scaled(20, 60).max(12);
    let bound = ctx.rng.range_i64(10, upper);
    let x0 = ctx.rng.range_i64(-bound, bound);
    let mut y0 = ctx.rng.nonzero_i64(-bound, bound);
    if y0 == 0 {
        y0 = 1;
    }
    let radius = x0 * x0 + y0 * y0;
    let shifted = radius + 2 * x0;
    let first = BTreeMap::from([("x", x0 as f64), ("y", y0 as f64)]);
    let second = BTreeMap::from([("x", x0 as f64), ("y", (-y0) as f64)]);
    let tuples = if y0 < 0 {
        vec![first, second]
    } else {
        vec![second, first]
    };
    BuiltCase {
        protocol: wrap(&format!(
            "system({{=({{x^2+y^2}},{{{radius}}})}},{{=({{x^2+y^2+2x}},{{{shifted}}})}})"
        )),
        opts: opts_vars(),
        expected: ExpectedOutcome::Solved(AnswerKind::SolutionTuples),
        truth: PlantedTruth::SolutionTuples(tuples),
        var: None,
        notes: Some("elimination"),
    }
}
