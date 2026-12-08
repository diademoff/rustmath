//! M3 trigonometric equation and basic inequality families.

use math_core::MethodId;

use crate::families::helpers::VARS_SINGLE;
use crate::fmt_expr::wrap;
use crate::registry::{FamilySpec, GenCtx, Tag};
use crate::truth::{AnswerKind, BuiltCase, ExpectedOutcome, PlantedTruth};
use crate::types::{Tier, Topic};

/// `T5` trigonometric equation and inequality families.
pub const FAMILIES: &[FamilySpec] = &[
    FamilySpec {
        id: "m3_trig_eq_basic",
        tier: Tier::T5,
        topic: Topic::Trigonometry,
        difficulty_weight: 30,
        expected_methods: &[MethodId::TrigEquation],
        tags: &[Tag::BoundedSpace],
        allowed_vars: VARS_SINGLE,
        build: |ctx| equation(ctx, "sin({var})=frac({1},{2})"),
    },
    FamilySpec {
        id: "m3_trig_eq_quadratic",
        tier: Tier::T5,
        topic: Topic::Trigonometry,
        difficulty_weight: 45,
        expected_methods: &[MethodId::TrigEquation],
        tags: &[Tag::BoundedSpace],
        allowed_vars: VARS_SINGLE,
        build: |ctx| equation(ctx, "sin({var})^2+sin({var})-2=0"),
    },
    FamilySpec {
        id: "m3_trig_eq_homogeneous",
        tier: Tier::T5,
        topic: Topic::Trigonometry,
        difficulty_weight: 40,
        expected_methods: &[MethodId::TrigEquation],
        tags: &[Tag::BoundedSpace],
        allowed_vars: VARS_SINGLE,
        build: |ctx| equation(ctx, "sin({var})+cos({var})=0"),
    },
    FamilySpec {
        id: "m3_trig_eq_auxiliary",
        tier: Tier::T5,
        topic: Topic::Trigonometry,
        difficulty_weight: 50,
        expected_methods: &[MethodId::TrigEquation],
        tags: &[Tag::BoundedSpace],
        allowed_vars: VARS_SINGLE,
        build: |ctx| equation(ctx, "sin({var})+cos({var})=1"),
    },
    FamilySpec {
        id: "m3_trig_eq_no_solution",
        tier: Tier::T5,
        topic: Topic::Trigonometry,
        difficulty_weight: 35,
        expected_methods: &[MethodId::TrigEquation],
        tags: &[Tag::NoSolution, Tag::BoundedSpace],
        allowed_vars: VARS_SINGLE,
        build: no_solution,
    },
    FamilySpec {
        id: "m3_trig_ineq_basic",
        tier: Tier::T5,
        topic: Topic::Trigonometry,
        difficulty_weight: 40,
        expected_methods: &[MethodId::TrigInequality],
        tags: &[Tag::BoundedSpace],
        allowed_vars: VARS_SINGLE,
        build: inequality,
    },
];

fn case(ctx: &GenCtx, body: &str, expected: ExpectedOutcome) -> BuiltCase {
    let argument = format!("{{{}}}", ctx.var);
    BuiltCase {
        protocol: wrap(&body.replace("{var}", &argument)),
        opts: Default::default(),
        expected,
        truth: PlantedTruth::PeriodicOnly,
        var: Some(ctx.var),
        notes: None,
    }
}

fn equation(ctx: &mut GenCtx, body: &str) -> BuiltCase {
    case(ctx, body, ExpectedOutcome::Solved(AnswerKind::PeriodicSet))
}

fn no_solution(ctx: &mut GenCtx) -> BuiltCase {
    BuiltCase {
        protocol: wrap(&format!("sin({{{}}})=2", ctx.var)),
        opts: Default::default(),
        expected: ExpectedOutcome::NoSolution,
        truth: PlantedTruth::PeriodicOnly,
        var: Some(ctx.var),
        notes: None,
    }
}

fn inequality(ctx: &mut GenCtx) -> BuiltCase {
    case(
        ctx,
        "sin({var})>frac({1},{2})",
        ExpectedOutcome::Solved(AnswerKind::PeriodicIntervalSet),
    )
}
