//! M2 `T4` parametric equation and inequality families.

use math_core::MethodId;

use crate::families::helpers::{VARS_SINGLE, double_root, ineq_truth, roots_sorted};
use crate::fmt_expr::wrap;
use crate::registry::{FamilySpec, GenCtx, Tag};
use crate::truth::{AnswerKind, BuiltCase, ExpectedOutcome, ParamCase, PlantedTruth};
use crate::types::{ProblemOpts, Tier, Topic};

/// `T4` M2 parametric equation and inequality families.
pub const FAMILIES: &[FamilySpec] = &[
    FamilySpec {
        id: "m2_param_linear_eq",
        tier: Tier::T4,
        topic: Topic::Parametric,
        difficulty_weight: 50,
        expected_methods: &[MethodId::ParametricStandard],
        tags: &[Tag::Parametric],
        allowed_vars: VARS_SINGLE,
        build: build_param_linear_eq,
    },
    FamilySpec {
        id: "m2_param_quad_eq",
        tier: Tier::T4,
        topic: Topic::Parametric,
        difficulty_weight: 55,
        expected_methods: &[MethodId::ParametricStandard],
        tags: &[Tag::Parametric],
        allowed_vars: VARS_SINGLE,
        build: build_param_quad_eq,
    },
    FamilySpec {
        id: "m2_param_linear_ineq",
        tier: Tier::T4,
        topic: Topic::Parametric,
        difficulty_weight: 60,
        expected_methods: &[MethodId::InequalityParametric],
        tags: &[Tag::Parametric],
        allowed_vars: VARS_SINGLE,
        build: build_param_linear_ineq,
    },
    FamilySpec {
        id: "m2_param_quad_ineq",
        tier: Tier::T4,
        topic: Topic::Parametric,
        difficulty_weight: 65,
        expected_methods: &[MethodId::InequalityParametric],
        tags: &[Tag::Parametric, Tag::BoundedSpace],
        allowed_vars: VARS_SINGLE,
        build: build_param_quad_ineq,
    },
];

fn param_opts(var: &str) -> ProblemOpts {
    ProblemOpts {
        target_var: Some(var.to_owned()),
        ..ProblemOpts::default()
    }
}

fn pcase(param_value: f64, expected: ExpectedOutcome, truth: PlantedTruth) -> ParamCase {
    ParamCase {
        param_value,
        expected,
        truth: Box::new(truth),
    }
}

fn build_param_linear_eq(ctx: &mut GenCtx) -> BuiltCase {
    let bound = ctx.scaled(12, 22);
    let b = ctx.rng.nonzero_i64(-bound, bound);
    let mut rhs = ctx.rng.range_i64(-bound, bound);
    if rhs == b {
        rhs += 1;
    }
    let body = if b > 0 {
        format!("a*{}+{b}={rhs}", ctx.var)
    } else {
        format!("a*{}{b}={rhs}", ctx.var)
    };
    let solved = ExpectedOutcome::Solved(AnswerKind::RootSet);
    let cases = vec![
        pcase(
            0.0,
            ExpectedOutcome::NoSolution,
            PlantedTruth::StructuralOnly,
        ),
        pcase(2.0, solved, roots_sorted(vec![(rhs - b) as f64 / 2.0])),
        pcase(-3.0, solved, roots_sorted(vec![(rhs - b) as f64 / -3.0])),
    ];
    BuiltCase {
        protocol: wrap(&body),
        opts: param_opts(ctx.var),
        expected: ExpectedOutcome::Solved(AnswerKind::Conditional),
        truth: PlantedTruth::Parametric { param: "a", cases },
        var: Some(ctx.var),
        notes: None,
    }
}

fn build_param_quad_eq(ctx: &mut GenCtx) -> BuiltCase {
    let max_s = ctx.scaled(14, 20);
    let s = ctx.rng.range_i64(1, max_s);
    let k = ctx.rng.range_i64(1, 10);
    let m = *ctx.rng.pick(&[1_i64, 2, 4]).unwrap_or(&1);
    let c = k * s * s;
    // k*v^2 + m*a*v + k*s^2 = 0 => D = (m*a)^2 - (2*k*s)^2, exact binary-rational crit = 2*k*s/m.
    let lead = if k == 1 {
        format!("{}^2", ctx.var)
    } else {
        format!("{k}*{}^2", ctx.var)
    };
    let mid = if m == 1 {
        format!("a*{}", ctx.var)
    } else {
        format!("{m}*a*{}", ctx.var)
    };
    let body = format!("{lead}+{mid}+{c}=0");
    let crit = (2 * k * s) as f64 / m as f64;
    let solved = ExpectedOutcome::Solved(AnswerKind::RootSet);
    let denom = 2.0 * k as f64;
    let two_roots = |a_val: f64| {
        let b_val = m as f64 * a_val;
        let d_val = (b_val * b_val - 4.0 * k as f64 * c as f64).sqrt();
        pcase(
            a_val,
            solved,
            roots_sorted(vec![(-b_val - d_val) / denom, (-b_val + d_val) / denom]),
        )
    };
    let cases = vec![
        pcase(
            0.0,
            ExpectedOutcome::NoSolution,
            PlantedTruth::StructuralOnly,
        ),
        pcase(crit, solved, double_root(-(m as f64 * crit) / denom)),
        two_roots(crit + 2.0),
        two_roots(-(crit + 2.0)),
    ];
    BuiltCase {
        protocol: wrap(&body),
        opts: param_opts(ctx.var),
        expected: ExpectedOutcome::Solved(AnswerKind::Conditional),
        truth: PlantedTruth::Parametric { param: "a", cases },
        var: Some(ctx.var),
        notes: None,
    }
}

fn build_param_linear_ineq(ctx: &mut GenCtx) -> BuiltCase {
    let bound = ctx.scaled(12, 22);
    let b = ctx.rng.nonzero_i64(-bound, bound);
    let mut d = ctx.rng.range_i64(-bound, bound);
    if d == b {
        d += 1;
    }
    let c = d - b;
    let op = if ctx.rng.chance(50) { ">" } else { ">=" };
    let inc = op == ">=";
    let lhs = if b > 0 {
        format!("a*{}+{b}", ctx.var)
    } else {
        format!("a*{}{b}", ctx.var)
    };
    let body = format!("{lhs}{op}{d}");
    let iset = ExpectedOutcome::Solved(AnswerKind::IntervalSet);
    let zero_case = if c < 0 {
        pcase(0.0, iset, ineq_truth(vec![], |_| true))
    } else {
        pcase(
            0.0,
            ExpectedOutcome::NoSolution,
            PlantedTruth::StructuralOnly,
        )
    };
    let cases = vec![
        zero_case,
        pcase(
            2.0,
            iset,
            ineq_truth(vec![(c as f64 / 2.0, inc)], |x| {
                if inc {
                    2.0 * x >= c as f64
                } else {
                    2.0 * x > c as f64
                }
            }),
        ),
        pcase(
            -2.0,
            iset,
            ineq_truth(vec![(-c as f64 / 2.0, inc)], |x| {
                if inc {
                    -2.0 * x >= c as f64
                } else {
                    -2.0 * x > c as f64
                }
            }),
        ),
    ];
    BuiltCase {
        protocol: wrap(&body),
        opts: param_opts(ctx.var),
        expected: ExpectedOutcome::Solved(AnswerKind::Conditional),
        truth: PlantedTruth::Parametric { param: "a", cases },
        var: Some(ctx.var),
        notes: None,
    }
}

fn build_param_quad_ineq(ctx: &mut GenCtx) -> BuiltCase {
    let op = *ctx.rng.pick(&[">", ">=", "<", "<="]).unwrap_or(&">");
    let inc = matches!(op, ">=" | "<=");
    let body = format!("{}^2{op}a", ctx.var);
    let iset = ExpectedOutcome::Solved(AnswerKind::IntervalSet);
    let check = |a_val: f64| -> ParamCase {
        let holds = move |x: f64| match op {
            ">" => x * x > a_val,
            ">=" => x * x >= a_val,
            "<" => x * x < a_val,
            _ => x * x <= a_val,
        };
        if a_val < 0.0 {
            if matches!(op, ">" | ">=") {
                pcase(a_val, iset, ineq_truth(vec![], holds))
            } else {
                pcase(
                    a_val,
                    ExpectedOutcome::NoSolution,
                    PlantedTruth::StructuralOnly,
                )
            }
        } else if a_val == 0.0 {
            match op {
                "<" => pcase(
                    0.0,
                    ExpectedOutcome::NoSolution,
                    PlantedTruth::StructuralOnly,
                ),
                ">=" => pcase(0.0, iset, ineq_truth(vec![], holds)),
                ">" => pcase(0.0, iset, ineq_truth(vec![(0.0, false)], holds)),
                _ => pcase(0.0, iset, ineq_truth(vec![(0.0, true)], holds)),
            }
        } else {
            let r = a_val.sqrt();
            pcase(a_val, iset, ineq_truth(vec![(-r, inc), (r, inc)], holds))
        }
    };
    let cases = vec![check(-2.0), check(0.0), check(4.0)];
    BuiltCase {
        protocol: wrap(&body),
        opts: param_opts(ctx.var),
        expected: ExpectedOutcome::Solved(AnswerKind::Conditional),
        truth: PlantedTruth::Parametric { param: "a", cases },
        var: Some(ctx.var),
        notes: None,
    }
}
