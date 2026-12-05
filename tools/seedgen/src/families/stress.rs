//! `T8` (`1_000_000_000..`) procedural multi-step stress families with exact planted truth.

use std::collections::BTreeMap;

use math_core::MethodId;
use math_core::ast::Expr;

use crate::families::helpers::{
    VARS_NONE, VARS_SINGLE, ast_cos, ast_exp, ast_poly, deriv_cos_ax, deriv_exp_ax, deriv_recip_x,
    deriv_sin_ax, eval_ineq_op, eval_poly, expr_probes, ineq_truth, op_inclusive,
    poly_deriv_coeffs,
};
use crate::fmt_expr::{frac, lin3, linear, mul_coeff, poly_desc, quadratic, wrap};
use crate::registry::{FamilySpec, GenCtx, Tag};
use crate::truth::{AnswerKind, BuiltCase, ExpectedOutcome, FD_POINTS_DEFAULT, PlantedTruth};
use crate::types::{ProblemOpts, Tier, Topic};

const HIGHER_PROBES: &[f64] = &[0.37, 0.83, 1.29, 1.71, 2.13];

/// `T8` procedural stress families.
pub const FAMILIES: &[FamilySpec] = &[
    FamilySpec {
        id: "stress_multi_integrand",
        tier: Tier::T8,
        topic: Topic::Stress,
        difficulty_weight: 10,
        expected_methods: &[MethodId::IntegralTable],
        tags: &[Tag::Stress],
        allowed_vars: VARS_SINGLE,
        build: build_multi_integrand,
    },
    FamilySpec {
        id: "stress_higher_deriv",
        tier: Tier::T8,
        topic: Topic::Stress,
        difficulty_weight: 20,
        expected_methods: &[MethodId::DerivHigherOrder],
        tags: &[Tag::Stress, Tag::HigherOrder],
        allowed_vars: VARS_SINGLE,
        build: build_higher_deriv,
    },
    FamilySpec {
        id: "stress_limit",
        tier: Tier::T8,
        topic: Topic::Stress,
        difficulty_weight: 30,
        expected_methods: &[MethodId::LimitAlgebraic, MethodId::LimitLHopital],
        tags: &[Tag::Stress],
        allowed_vars: VARS_SINGLE,
        build: build_limit,
    },
    FamilySpec {
        id: "stress_trig_area",
        tier: Tier::T8,
        topic: Topic::Stress,
        difficulty_weight: 40,
        expected_methods: &[MethodId::AreaSplitZeros],
        tags: &[Tag::Stress, Tag::Area, Tag::BoundedSpace],
        allowed_vars: VARS_SINGLE,
        build: build_trig_area,
    },
    FamilySpec {
        id: "stress_double_int",
        tier: Tier::T8,
        topic: Topic::Stress,
        difficulty_weight: 50,
        expected_methods: &[MethodId::IntegralDefinite],
        tags: &[Tag::Stress],
        allowed_vars: VARS_NONE,
        build: build_double_int,
    },
    FamilySpec {
        id: "stress_cubic_ineq",
        tier: Tier::T8,
        topic: Topic::Stress,
        difficulty_weight: 60,
        expected_methods: &[MethodId::InequalitySignChart],
        tags: &[Tag::Stress],
        allowed_vars: VARS_SINGLE,
        build: build_cubic_ineq,
    },
    FamilySpec {
        id: "stress_system_3x3",
        tier: Tier::T8,
        topic: Topic::Stress,
        difficulty_weight: 70,
        expected_methods: &[
            MethodId::SystemGaussian,
            MethodId::SystemSubstitution,
            MethodId::SystemElimination,
            MethodId::SystemCramer,
            MethodId::SystemMatrixInverse,
        ],
        tags: &[Tag::Stress],
        allowed_vars: VARS_NONE,
        build: build_system_3x3,
    },
];

fn build_multi_integrand(ctx: &mut GenCtx) -> BuiltCase {
    let scale = ctx.scaled(4, 8);
    let a = ctx.rng.range_i64(2, scale);
    let b = ctx.rng.nonzero_i64(-scale, scale);
    let c = ctx.rng.range_i64(2, 5);
    let k = ctx.rng.range_i64(2, 4);
    let m = ctx.rng.range_i64(2, 5);
    let v = ctx.var;
    let inner = format!(
        "{}+{m}*\\e^({k}*{v})+{c}*cos({{{a}*{v}}})",
        quadratic(a, b, c, v)
    );
    let integrand = Expr::add(vec![
        ast_poly(&[a, b, c], v),
        Expr::mul(vec![Expr::int(m), ast_exp(ast_poly(&[k, 0], v))]),
        Expr::mul(vec![Expr::int(c), ast_cos(ast_poly(&[a, 0], v))]),
    ]);
    BuiltCase {
        protocol: wrap(&format!("integral({{{inner}}},{{{v}}})")),
        opts: Default::default(),
        expected: ExpectedOutcome::Solved(AnswerKind::Antiderivative),
        truth: PlantedTruth::AntiderivFiniteDiff {
            integrand,
            points: FD_POINTS_DEFAULT.to_vec(),
        },
        var: Some(v),
        notes: None,
    }
}

fn build_higher_deriv(ctx: &mut GenCtx) -> BuiltCase {
    let scale = ctx.scaled(4, 6);
    let a = ctx.rng.range_i64(2, scale);
    let b = ctx.rng.nonzero_i64(-scale, scale);
    let m = ctx.rng.range_i64(1, 9);
    let k = ctx.rng.range_i64(1, 9);
    let order = ctx.rng.range_i64(4, 6) as u8;
    let v = ctx.var;
    let (body, truth) = match ctx.rng.range_usize(0, 2) {
        0 => (
            format!(
                "{}+{}",
                mul_coeff(m, &format!("sin({{{}}})", linear(a, 0, v))),
                mul_coeff(k, &format!("\\e^({})", linear(b, 0, v)))
            ),
            expr_probes(HIGHER_PROBES, move |x| {
                m as f64 * deriv_sin_ax(a, order, x) + k as f64 * deriv_exp_ax(b, order, x)
            }),
        ),
        1 => {
            let coeffs = [a, b, m, -k, 3, -1];
            let dcoeffs = poly_deriv_coeffs(&coeffs, order);
            (
                format!(
                    "{}+{}",
                    mul_coeff(m, &format!("cos({{{}}})", linear(a, 0, v))),
                    poly_desc(&coeffs, v)
                ),
                expr_probes(HIGHER_PROBES, move |x| {
                    m as f64 * deriv_cos_ax(a, order, x) + eval_poly(&dcoeffs, x)
                }),
            )
        }
        _ => (
            format!(
                "{}+{}",
                mul_coeff(m, &format!("\\e^({})", linear(a, 0, v))),
                frac(&k.to_string(), v)
            ),
            expr_probes(HIGHER_PROBES, move |x| {
                m as f64 * deriv_exp_ax(a, order, x) + k as f64 * deriv_recip_x(order, x)
            }),
        ),
    };
    BuiltCase {
        protocol: wrap(&body),
        opts: ProblemOpts {
            target_var: Some(v.to_owned()),
            deriv_order: Some(order),
            ..ProblemOpts::default()
        },
        expected: ExpectedOutcome::Solved(AnswerKind::Expr),
        truth,
        var: Some(v),
        notes: None,
    }
}

fn build_limit(ctx: &mut GenCtx) -> BuiltCase {
    let scale = ctx.scaled(8, 14);
    let a = ctx.rng.range_i64(2, scale);
    let b = ctx.rng.nonzero_i64(-scale, scale);
    let c = ctx.rng.range_i64(2, scale);
    let d = ctx.rng.range_i64(1, scale);
    let v = ctx.var;
    let (body, val) = if ctx.rng.chance(50) {
        let f = frac(&poly_desc(&[a, b, -d, c], v), &poly_desc(&[c, -a, d, 1], v));
        (format!("lim({{{v}}},{{inf}},{{{f}}})"), a as f64 / c as f64)
    } else {
        let c_sm = ctx.rng.range_i64(2, 6);
        let ac = a * c_sm;
        let f = frac(
            &format!("{a}*sin({{{c_sm}*{v}}})-{ac}*{v}"),
            &mul_coeff(d, &format!("{v}^3")),
        );
        (
            format!("lim({{{v}}},{{0}},{{{f}}})"),
            -(a * c_sm * c_sm * c_sm) as f64 / (6 * d) as f64,
        )
    };
    BuiltCase {
        protocol: wrap(&body),
        opts: Default::default(),
        expected: ExpectedOutcome::Solved(AnswerKind::Expr),
        truth: PlantedTruth::ExactValue(val),
        var: Some(v),
        notes: None,
    }
}

fn build_trig_area(ctx: &mut GenCtx) -> BuiltCase {
    let amp = ctx.rng.range_i64(2, ctx.scaled(4, 8));
    let freq = ctx.rng.range_i64(1, 2);
    let periods = if freq == 2 {
        1
    } else {
        ctx.rng.range_i64(2, 3)
    };
    let v = ctx.var;
    let hi = if periods == 1 {
        "pi".to_owned()
    } else {
        format!("{periods}*pi")
    };
    // Both int_0^{periods*pi} |amp*sin(freq*x)| dx and |amp*cos(freq*x)| dx equal 2*amp*periods.
    let inner = if ctx.rng.chance(50) {
        format!("{amp}*sin({{{}}})", linear(freq, 0, v))
    } else {
        format!("{amp}*cos({{{}}})", linear(freq, 0, v))
    };
    BuiltCase {
        protocol: wrap(&format!("integral_def({{0}},{{{hi}}},{{{inner}}},{{{v}}})")),
        opts: ProblemOpts {
            area_mode: true,
            ..ProblemOpts::default()
        },
        expected: ExpectedOutcome::Solved(AnswerKind::Expr),
        truth: PlantedTruth::ExactValue((2 * amp * periods) as f64),
        var: Some(v),
        notes: None,
    }
}

fn build_double_int(ctx: &mut GenCtx) -> BuiltCase {
    let scale = ctx.scaled(4, 8);
    let a = ctx.rng.range_i64(-2, 1);
    let b = a + ctx.rng.range_i64(2, 4);
    let c = ctx.rng.range_i64(-1, 1);
    let d = c + ctx.rng.range_i64(2, 4);
    let p = ctx.rng.range_i64(1, scale);
    let q = ctx.rng.range_i64(1, scale);
    let r = ctx.rng.nonzero_i64(-3, 3);
    // Inner integrates y over [c, d]; outer integrates x over [a, b].
    let val = (d - c) as f64 * p as f64 * (b.pow(3) - a.pow(3)) as f64 / 3.0
        + (b - a) as f64 * q as f64 * (d * d - c * c) as f64 * 0.5
        + r as f64 * (b * b - a * a) as f64 * (d * d - c * c) as f64 * 0.25;
    let r_term = if r > 0 {
        format!("+{}", mul_coeff(r, "x*y"))
    } else {
        mul_coeff(r, "x*y")
    };
    let x2_term = mul_coeff(p, "x^2");
    let y_term = mul_coeff(q, "y");
    let body = format!(
        "integral_def({{{a}}},{{{b}}},{{integral_def({{{c}}},{{{d}}},{{{x2_term}+{y_term}{r_term}}},{{y}})}},{{x}})"
    );
    BuiltCase {
        protocol: wrap(&body),
        opts: Default::default(),
        expected: ExpectedOutcome::Solved(AnswerKind::Expr),
        truth: PlantedTruth::ExactValue(val),
        var: None,
        notes: None,
    }
}

fn build_cubic_ineq(ctx: &mut GenCtx) -> BuiltCase {
    let scale = ctx.scaled(7, 11);
    let r1 = -ctx.rng.range_i64(1, scale);
    let r2 = r1 + ctx.rng.range_i64(1, 5);
    let r3 = r2 + ctx.rng.range_i64(2, scale.clamp(3, 8));
    let coeffs = [
        1,
        -(r1 + r2 + r3),
        r1 * r2 + r1 * r3 + r2 * r3,
        -(r1 * r2 * r3),
    ];
    let op = if ctx.rng.chance(50) { ">=" } else { "<" };
    let inc = op_inclusive(op);
    let poly = poly_desc(&coeffs, ctx.var);
    let truth = ineq_truth(
        vec![(r1 as f64, inc), (r2 as f64, inc), (r3 as f64, inc)],
        |x| eval_ineq_op(eval_poly(&coeffs, x), op, 0.0),
    );
    BuiltCase {
        protocol: wrap(&format!("{poly}{op}0")),
        opts: Default::default(),
        expected: ExpectedOutcome::Solved(AnswerKind::IntervalSet),
        truth,
        var: Some(ctx.var),
        notes: None,
    }
}

fn build_system_3x3(ctx: &mut GenCtx) -> BuiltCase {
    let scale = ctx.scaled(4, 8);
    let x0 = ctx.rng.range_i64(-scale, scale);
    let y0 = ctx.rng.range_i64(-scale, scale);
    let z0 = ctx.rng.range_i64(-scale, scale);
    let k1 = ctx.rng.nonzero_i64(-3, 3);
    let k2 = ctx.rng.nonzero_i64(-3, 3);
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
        opts: ProblemOpts {
            system_vars: Some(vec!["x".to_owned(), "y".to_owned(), "z".to_owned()]),
            ..ProblemOpts::default()
        },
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
