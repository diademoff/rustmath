//! M2 `T4` 2x2 and 3x3 linear system families (unique, inconsistent, underdetermined, parametric).

use std::collections::BTreeMap;

use math_core::MethodId;

use crate::families::helpers::VARS_NONE;
use crate::fmt_expr::{lin2, lin3, wrap};
use crate::registry::{FamilySpec, GenCtx, Tag};
use crate::truth::{AnswerKind, BuiltCase, ExpectedOutcome, ParamCase, PlantedLinEq, PlantedTruth};
use crate::types::{ProblemOpts, Tier, Topic};

const M_SYS_2X2: &[MethodId] = &[
    MethodId::SystemGaussian,
    MethodId::SystemSubstitution,
    MethodId::SystemElimination,
    MethodId::SystemCramer,
    MethodId::SystemMatrixInverse,
];

/// `T4` M2 linear system families.
pub const FAMILIES: &[FamilySpec] = &[
    FamilySpec {
        id: "m2_sys_2x2_unique",
        tier: Tier::T4,
        topic: Topic::Systems,
        difficulty_weight: 70,
        expected_methods: M_SYS_2X2,
        tags: &[],
        allowed_vars: VARS_NONE,
        build: build_2x2_unique,
    },
    FamilySpec {
        id: "m2_sys_2x2_edge",
        tier: Tier::T4,
        topic: Topic::Systems,
        difficulty_weight: 75,
        expected_methods: &[MethodId::SystemGaussian, MethodId::SystemParametric],
        tags: &[Tag::NoSolution, Tag::Underdetermined, Tag::Parametric],
        allowed_vars: VARS_NONE,
        build: build_2x2_edge,
    },
    FamilySpec {
        id: "m2_sys_3x3_unique",
        tier: Tier::T4,
        topic: Topic::Systems,
        difficulty_weight: 80,
        expected_methods: M_SYS_2X2,
        tags: &[],
        allowed_vars: VARS_NONE,
        build: build_3x3_unique,
    },
    FamilySpec {
        id: "m2_sys_3x3_edge",
        tier: Tier::T4,
        topic: Topic::Systems,
        difficulty_weight: 85,
        expected_methods: &[MethodId::SystemGaussian],
        tags: &[Tag::NoSolution, Tag::Underdetermined],
        allowed_vars: VARS_NONE,
        build: build_3x3_edge,
    },
];

fn opts_vars(vars: &[&str]) -> ProblemOpts {
    ProblemOpts {
        system_vars: Some(vars.iter().map(|&s| s.to_owned()).collect()),
        ..ProblemOpts::default()
    }
}

fn build_2x2_unique(ctx: &mut GenCtx) -> BuiltCase {
    let max_c = ctx.scaled(4, 8);
    let a = ctx.rng.range_i64(1, 4);
    let x0 = ctx.rng.range_i64(-max_c, max_c);
    let y0 = ctx.rng.range_i64(-max_c, max_c);
    let k = ctx.rng.nonzero_i64(-3, 3);
    // [[1, k], [a, a*k + 1]] has determinant +1.
    let (a1, b1) = (1, k);
    let (a2, b2) = (a, a * k + 1);
    let r1 = a1 * x0 + b1 * y0;
    let r2 = a2 * x0 + b2 * y0;
    let body = format!(
        "system({{=({{{}}},{{{r1}}})}},{{=({{{}}},{{{r2}}})}})",
        lin2(a1, b1),
        lin2(a2, b2)
    );
    BuiltCase {
        protocol: wrap(&body),
        opts: opts_vars(&["x", "y"]),
        expected: ExpectedOutcome::Solved(AnswerKind::SystemSolution),
        truth: PlantedTruth::SystemValues(BTreeMap::from([("x", x0 as f64), ("y", y0 as f64)])),
        var: None,
        notes: None,
    }
}

fn build_2x2_edge(ctx: &mut GenCtx) -> BuiltCase {
    let max_c = ctx.scaled(4, 8);
    let a = ctx.rng.range_i64(1, 5);
    let b = ctx.rng.nonzero_i64(-5, 5);
    match ctx.rng.range_usize(0, 2) {
        0 => build_2x2_parametric(ctx, max_c),
        1 => {
            let r1 = ctx.rng.range_i64(-max_c, max_c);
            let r2 = r1 + ctx.rng.range_i64(1, 5);
            let eq = lin2(a, b);
            let body = format!("system({{=({{{eq}}},{{{r1}}})}},{{=({{{eq}}},{{{r2}}})}})");
            BuiltCase {
                protocol: wrap(&body),
                opts: opts_vars(&["x", "y"]),
                expected: ExpectedOutcome::NoSolution,
                truth: PlantedTruth::StructuralOnly,
                var: None,
                notes: Some("no-solution"),
            }
        }
        _ => {
            let r1 = ctx.rng.range_i64(-max_c, max_c);
            let k = ctx.rng.range_i64(2, 4);
            let body = format!(
                "system({{=({{{}}},{{{r1}}})}},{{=({{{}}},{{{}}})}})",
                lin2(a, b),
                lin2(k * a, k * b),
                k * r1
            );
            BuiltCase {
                protocol: wrap(&body),
                opts: opts_vars(&["x", "y"]),
                expected: ExpectedOutcome::Solved(AnswerKind::SystemSolution),
                truth: PlantedTruth::SystemUnderdetermined {
                    free_count: 1,
                    equations: vec![PlantedLinEq {
                        coeffs: vec![("x", a), ("y", b)],
                        rhs: r1,
                    }],
                },
                var: None,
                notes: Some("underdetermined"),
            }
        }
    }
}

fn build_2x2_parametric(ctx: &mut GenCtx, max_c: i64) -> BuiltCase {
    let cap = max_c.max(10);
    let r1 = ctx.rng.nonzero_i64(-cap, cap);
    let r2 = ctx.rng.nonzero_i64(-cap, cap);
    let c = ctx.rng.range_i64(1, 5);
    let cy = if c == 1 {
        "y".to_owned()
    } else {
        format!("{c}*y")
    };
    let body = format!("system({{=({{a*x+{cy}}},{{{r1}}})}},{{=({{x+{cy}}},{{{r2}}})}})");
    let sys_ok = ExpectedOutcome::Solved(AnswerKind::SystemSolution);
    let at_one = if r1 == r2 {
        ParamCase {
            param_value: 1.0,
            expected: sys_ok,
            truth: Box::new(PlantedTruth::SystemUnderdetermined {
                free_count: 1,
                equations: vec![PlantedLinEq {
                    coeffs: vec![("x", 1), ("y", c)],
                    rhs: r2,
                }],
            }),
        }
    } else {
        ParamCase {
            param_value: 1.0,
            expected: ExpectedOutcome::NoSolution,
            truth: Box::new(PlantedTruth::StructuralOnly),
        }
    };
    let unique_at = |av: f64| {
        let xv = (r1 - r2) as f64 / (av - 1.0);
        let yv = (r2 as f64 - xv) / c as f64;
        ParamCase {
            param_value: av,
            expected: sys_ok,
            truth: Box::new(PlantedTruth::SystemValues(BTreeMap::from([
                ("x", xv),
                ("y", yv),
            ]))),
        }
    };
    BuiltCase {
        protocol: wrap(&body),
        opts: opts_vars(&["x", "y"]),
        expected: ExpectedOutcome::Solved(AnswerKind::Conditional),
        truth: PlantedTruth::Parametric {
            param: "a",
            cases: vec![at_one, unique_at(2.0), unique_at(-2.0)],
        },
        var: None,
        notes: None,
    }
}

fn build_3x3_unique(ctx: &mut GenCtx) -> BuiltCase {
    let max_c = ctx.scaled(3, 7);
    let x0 = ctx.rng.range_i64(-max_c, max_c);
    let y0 = ctx.rng.range_i64(-max_c, max_c);
    let z0 = ctx.rng.range_i64(-max_c, max_c);
    let k1 = ctx.rng.nonzero_i64(-2, 2);
    let k2 = ctx.rng.nonzero_i64(-2, 2);
    let (a1, b1, c1) = (1, k1, 1);
    let (a2, b2, c2) = (k2, k1 * k2 + 1, k2);
    let (a3, b3, c3) = (1, k1 + 1, 2);
    let r1 = a1 * x0 + b1 * y0 + c1 * z0;
    let r2 = a2 * x0 + b2 * y0 + c2 * z0;
    let r3 = a3 * x0 + b3 * y0 + c3 * z0;
    let body = format!(
        "system({{=({{{}}},{{{r1}}})}},{{=({{{}}},{{{r2}}})}},{{=({{{}}},{{{r3}}})}})",
        lin3(a1, b1, c1),
        lin3(a2, b2, c2),
        lin3(a3, b3, c3)
    );
    BuiltCase {
        protocol: wrap(&body),
        opts: opts_vars(&["x", "y", "z"]),
        expected: ExpectedOutcome::Solved(AnswerKind::SystemSolution),
        truth: PlantedTruth::SystemValues(BTreeMap::from([
            ("x", x0 as f64),
            ("y", y0 as f64),
            ("z", z0 as f64),
        ])),
        var: None,
        notes: None,
    }
}

fn build_3x3_edge(ctx: &mut GenCtx) -> BuiltCase {
    let max_c = ctx.scaled(4, 9);
    let r1 = ctx.rng.range_i64(1, max_c);
    let c = ctx.rng.nonzero_i64(-3, 3);
    let r3 = ctx.rng.range_i64(-4, 4);
    if ctx.rng.chance(50) {
        let shift = ctx.rng.range_i64(1, 4);
        let body = format!(
            "system({{=({{{}}},{{{r1}}})}},{{=({{{}}},{{{}}})}},{{=({{x-y}},{{{r3}}})}})",
            lin3(1, 1, c),
            lin3(1, 1, c),
            r1 + shift
        );
        BuiltCase {
            protocol: wrap(&body),
            opts: opts_vars(&["x", "y", "z"]),
            expected: ExpectedOutcome::NoSolution,
            truth: PlantedTruth::StructuralOnly,
            var: None,
            notes: Some("no-solution"),
        }
    } else {
        let k = ctx.rng.range_i64(2, 3);
        let body = format!(
            "system({{=({{{}}},{{{r1}}})}},{{=({{{}}},{{{}}})}},{{=({{x-y}},{{{r3}}})}})",
            lin3(1, 1, c),
            lin3(k, k, k * c),
            k * r1
        );
        BuiltCase {
            protocol: wrap(&body),
            opts: opts_vars(&["x", "y", "z"]),
            expected: ExpectedOutcome::Solved(AnswerKind::SystemSolution),
            truth: PlantedTruth::SystemUnderdetermined {
                free_count: 1,
                equations: vec![
                    PlantedLinEq {
                        coeffs: vec![("x", 1), ("y", 1), ("z", c)],
                        rhs: r1,
                    },
                    PlantedLinEq {
                        coeffs: vec![("x", 1), ("y", -1)],
                        rhs: r3,
                    },
                ],
            },
            var: None,
            notes: Some("underdetermined"),
        }
    }
}
