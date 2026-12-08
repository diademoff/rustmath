//! M3 `T5` first-order and higher-order derivative families.

use math_core::MethodId;
use math_core::ast::{Expr, FuncKind};

use crate::families::helpers::{
    VARS_SINGLE, ast_cos, ast_div, ast_exp, ast_ln, ast_poly, ast_sin, deriv_cos_ax, deriv_exp_ax,
    deriv_ln_x, deriv_sin_ax, eval_poly, expr_probes, poly_deriv_coeffs,
};
use crate::fmt_expr::{frac, linear, mul_coeff, poly_desc, quadratic, wrap};
use crate::registry::{FamilySpec, GenCtx, Tag};
use crate::truth::{
    AnswerKind, BuiltCase, ExpectedOutcome, FD_POINTS_DEFAULT, FD_POINTS_UNIT, PlantedTruth,
};
use crate::types::{ProblemOpts, Tier, Topic};

const HIGHER_PROBES: &[f64] = &[0.37, 0.83, 1.29, 1.71, 2.13];

/// `T5` M3 differentiation families.
pub const FAMILIES: &[FamilySpec] = &[
    FamilySpec {
        id: "m3_deriv_poly",
        tier: Tier::T5,
        topic: Topic::Derivatives,
        difficulty_weight: 30,
        expected_methods: &[MethodId::DerivStandard],
        tags: &[],
        allowed_vars: VARS_SINGLE,
        build: build_poly,
    },
    FamilySpec {
        id: "m3_deriv_chain",
        tier: Tier::T5,
        topic: Topic::Derivatives,
        difficulty_weight: 40,
        expected_methods: &[MethodId::DerivStandard],
        tags: &[],
        allowed_vars: VARS_SINGLE,
        build: build_chain,
    },
    FamilySpec {
        id: "m3_deriv_prod_quot",
        tier: Tier::T5,
        topic: Topic::Derivatives,
        difficulty_weight: 50,
        expected_methods: &[MethodId::DerivStandard],
        tags: &[],
        allowed_vars: VARS_SINGLE,
        build: build_prod_quot,
    },
    FamilySpec {
        id: "m3_deriv_inv_hyp",
        tier: Tier::T5,
        topic: Topic::Derivatives,
        difficulty_weight: 55,
        expected_methods: &[MethodId::DerivStandard],
        tags: &[],
        allowed_vars: VARS_SINGLE,
        build: build_inv_hyp,
    },
    FamilySpec {
        id: "m3_deriv_higher",
        tier: Tier::T5,
        topic: Topic::Derivatives,
        difficulty_weight: 60,
        expected_methods: &[MethodId::DerivHigherOrder],
        tags: &[Tag::HigherOrder],
        allowed_vars: VARS_SINGLE,
        build: build_higher,
    },
    FamilySpec {
        id: "m3_deriv_implicit",
        tier: Tier::T5,
        topic: Topic::Derivatives,
        difficulty_weight: 65,
        expected_methods: &[MethodId::DerivImplicit],
        tags: &[],
        allowed_vars: &[],
        build: build_implicit,
    },
    FamilySpec {
        id: "m3_deriv_grad",
        tier: Tier::T5,
        topic: Topic::Derivatives,
        difficulty_weight: 70,
        expected_methods: &[MethodId::DerivStandard],
        tags: &[],
        allowed_vars: &[],
        build: build_grad,
    },
    FamilySpec {
        id: "m3_taylor_expand",
        tier: Tier::T5,
        topic: Topic::Derivatives,
        difficulty_weight: 75,
        expected_methods: &[MethodId::TaylorExpand],
        tags: &[],
        allowed_vars: VARS_SINGLE,
        build: build_taylor,
    },
];

fn deriv1_case(expr_str: &str, body: Expr, points: Vec<f64>, var: &'static str) -> BuiltCase {
    let proto = format!("derivation_diff({{{var}}},{{{expr_str}}})");
    BuiltCase {
        protocol: wrap(&proto),
        opts: ProblemOpts::default(),
        expected: ExpectedOutcome::Solved(AnswerKind::Expr),
        truth: PlantedTruth::DerivFiniteDiff1 { body, points },
        var: Some(var),
        notes: None,
    }
}

fn build_poly(ctx: &mut GenCtx) -> BuiltCase {
    let max_c = ctx.scaled(4, 8);
    let a = ctx.rng.range_i64(2, max_c);
    let b = ctx.rng.nonzero_i64(-max_c, max_c);
    let c = ctx.rng.range_i64(1, max_c);
    let d = ctx.rng.range_i64(-5, 5);
    let coeffs = [a, b, -c, d];
    deriv1_case(
        &poly_desc(&coeffs, ctx.var),
        ast_poly(&coeffs, ctx.var),
        FD_POINTS_DEFAULT.to_vec(),
        ctx.var,
    )
}

fn build_chain(ctx: &mut GenCtx) -> BuiltCase {
    let max_c = ctx.scaled(10, 16);
    let a = ctx.rng.range_i64(2, max_c);
    let b = ctx.rng.nonzero_i64(-max_c, max_c);
    let c = ctx.rng.range_i64(1, max_c);
    let k = ctx.rng.range_i64(1, 12);
    let v = ctx.var;
    match ctx.rng.range_usize(0, 2) {
        0 => deriv1_case(
            &format!("sin({{{}}})", linear(a, b, v)),
            ast_sin(ast_poly(&[a, b], v)),
            FD_POINTS_DEFAULT.to_vec(),
            v,
        ),
        1 => {
            let ae = ctx.rng.range_i64(2, 4);
            let be = ctx.rng.nonzero_i64(-3, 3);
            let expr = mul_coeff(k, &format!("\\e^({})", linear(ae, be, v)));
            deriv1_case(
                &expr,
                Expr::mul(vec![Expr::int(k), ast_exp(ast_poly(&[ae, be], v))]),
                FD_POINTS_UNIT.to_vec(),
                v,
            )
        }
        _ => deriv1_case(
            &format!("ln({{{}}})", quadratic(k, 0, c, v)),
            ast_ln(ast_poly(&[k, 0, c], v)),
            FD_POINTS_DEFAULT.to_vec(),
            v,
        ),
    }
}

fn build_prod_quot(ctx: &mut GenCtx) -> BuiltCase {
    let max_c = ctx.scaled(9, 15);
    let a = ctx.rng.range_i64(2, max_c);
    let b = ctx.rng.nonzero_i64(-max_c, max_c);
    let c = ctx.rng.range_i64(1, max_c);
    let v = ctx.var;
    match ctx.rng.range_usize(0, 2) {
        0 => {
            let ce = ctx.rng.range_i64(1, 3);
            let expr = format!("({})*\\e^({})", linear(a, b, v), linear(ce, 0, v));
            let body = Expr::mul(vec![ast_poly(&[a, b], v), ast_exp(ast_poly(&[ce, 0], v))]);
            deriv1_case(&expr, body, FD_POINTS_UNIT.to_vec(), v)
        }
        1 => {
            let p = ctx.rng.range_i64(2, 4);
            let expr = format!(
                "{}*cos({{{}}})",
                mul_coeff(c, &format!("{v}^{p}")),
                linear(a, 0, v)
            );
            let body = Expr::mul(vec![
                Expr::int(c),
                Expr::pow(Expr::sym(v), Expr::int(p)),
                ast_cos(ast_poly(&[a, 0], v)),
            ]);
            deriv1_case(&expr, body, FD_POINTS_DEFAULT.to_vec(), v)
        }
        _ => {
            let expr = frac(&linear(a, b, v), &quadratic(1, 0, c, v));
            let body = ast_div(ast_poly(&[a, b], v), ast_poly(&[1, 0, c], v));
            deriv1_case(&expr, body, FD_POINTS_DEFAULT.to_vec(), v)
        }
    }
}

fn build_inv_hyp(ctx: &mut GenCtx) -> BuiltCase {
    let max_c = ctx.scaled(12, 22);
    let k = ctx.rng.range_i64(1, max_c);
    let a = ctx.rng.range_i64(1, 5);
    let b = ctx.rng.nonzero_i64(-max_c, max_c);
    let ah = ctx.rng.range_i64(1, 2);
    let bh = ctx.rng.range_i64(-3, 3);
    let v = ctx.var;
    match ctx.rng.range_usize(0, 3) {
        0 => {
            let expr = mul_coeff(k, &format!("atan({{{}}})", linear(a, b, v)));
            let body = Expr::mul(vec![
                Expr::int(k),
                Expr::func(FuncKind::Atan, vec![ast_poly(&[a, b], v)]),
            ]);
            deriv1_case(&expr, body, FD_POINTS_DEFAULT.to_vec(), v)
        }
        1 => {
            let expr = mul_coeff(k, &format!("sinh({{{}}})", linear(ah, bh, v)));
            let body = Expr::mul(vec![
                Expr::int(k),
                Expr::func(FuncKind::Sinh, vec![ast_poly(&[ah, bh], v)]),
            ]);
            deriv1_case(&expr, body, FD_POINTS_UNIT.to_vec(), v)
        }
        2 => {
            let expr = mul_coeff(k, &format!("cosh({{{}}})", linear(ah, bh, v)));
            let body = Expr::mul(vec![
                Expr::int(k),
                Expr::func(FuncKind::Cosh, vec![ast_poly(&[ah, bh], v)]),
            ]);
            deriv1_case(&expr, body, FD_POINTS_UNIT.to_vec(), v)
        }
        _ => {
            let base = *ctx.rng.pick(&[2_i64, 3, 5]).unwrap_or(&2);
            let expr = mul_coeff(k, &format!("{base}^({})", linear(ah, bh, v)));
            let body = Expr::mul(vec![
                Expr::int(k),
                Expr::pow(Expr::int(base), ast_poly(&[ah, bh], v)),
            ]);
            deriv1_case(&expr, body, FD_POINTS_UNIT.to_vec(), v)
        }
    }
}

fn build_higher(ctx: &mut GenCtx) -> BuiltCase {
    let max_c = ctx.scaled(5, 8);
    let a = ctx.rng.range_i64(2, max_c);
    let b = ctx.rng.nonzero_i64(-9, 9);
    let m = ctx.rng.range_i64(1, 12);
    let k = ctx.rng.range_i64(1, 10);
    let order = ctx.rng.range_i64(2, 6) as u8;
    let v = ctx.var;
    let (body, truth) = match ctx.rng.range_usize(0, 3) {
        0 => {
            let coeffs = [a, b, m, -k, 3, 1];
            let dcoeffs = poly_deriv_coeffs(&coeffs, order);
            (
                poly_desc(&coeffs, v),
                expr_probes(HIGHER_PROBES, move |x| eval_poly(&dcoeffs, x)),
            )
        }
        1 => (
            format!(
                "{}+{k}",
                mul_coeff(m, &format!("sin({{{}}})", linear(a, 0, v)))
            ),
            expr_probes(HIGHER_PROBES, move |x| m as f64 * deriv_sin_ax(a, order, x)),
        ),
        2 => (
            format!(
                "{}+{k}",
                mul_coeff(m, &format!("\\e^({})", linear(a, 0, v)))
            ),
            expr_probes(HIGHER_PROBES, move |x| m as f64 * deriv_exp_ax(a, order, x)),
        ),
        _ => (
            format!(
                "{}+{}",
                mul_coeff(m, &format!("cos({{{}}})", linear(a, 0, v))),
                mul_coeff(k, &format!("ln({{{v}}})"))
            ),
            expr_probes(HIGHER_PROBES, move |x| {
                m as f64 * deriv_cos_ax(a, order, x) + k as f64 * deriv_ln_x(order, x)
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

const IMPLICIT_PROBES: &[f64] = &[0.31, -0.47, 0.83];
const TAYLOR_PROBES: &[f64] = &[0.23, -0.41, 0.67];

fn build_implicit(ctx: &mut GenCtx) -> BuiltCase {
    let a = ctx.rng.range_i64(2, 12);
    let n = ctx.rng.range_i64(2, 4);
    let b = ctx.rng.range_i64(1, ctx.scaled(20, 60));
    let protocol = format!("{{derivation_diff({{x}},{{y={a}*x^{n}+{b}}})}}");
    let derivative = |x: f64| a as f64 * n as f64 * x.powi((n - 1) as i32);
    BuiltCase {
        protocol,
        opts: ProblemOpts::default(),
        expected: ExpectedOutcome::Solved(AnswerKind::Expr),
        truth: PlantedTruth::ExprEquivProbes(
            IMPLICIT_PROBES
                .iter()
                .map(|&x| (x, derivative(x)))
                .collect(),
        ),
        var: Some("x"),
        notes: None,
    }
}

fn build_grad(ctx: &mut GenCtx) -> BuiltCase {
    let a = ctx.rng.range_i64(2, ctx.scaled(90, 200));
    let b = ctx.rng.range_i64(2, ctx.scaled(90, 200));
    let protocol = format!("{{grad({{{a}*x+{b}*y}},{{x}},{{y}})}}");
    BuiltCase {
        protocol,
        opts: ProblemOpts::default(),
        expected: ExpectedOutcome::Solved(AnswerKind::Expr),
        truth: PlantedTruth::MatrixValues(vec![vec![a as f64], vec![b as f64]]),
        var: Some("x"),
        notes: None,
    }
}

fn build_taylor(ctx: &mut GenCtx) -> BuiltCase {
    let v = ctx.var;
    let order = ctx.rng.range_i64(0, 8);
    let k = ctx.rng.range_i64(1, 6);
    let center = ctx.rng.range_i64(-1, 1);
    let sine = ctx.rng.chance(50);
    let protocol = if sine {
        format!("{{taylor({{sin({{{k}*{v}}})}},{{{v}}},{{{center}}},{{{order}}})}}")
    } else {
        format!("{{taylor({{\\e^({k}*{v})}},{{{v}}},{{{center}}},{{{order}}})}}")
    };
    let expected = TAYLOR_PROBES
        .iter()
        .map(|&x| {
            (
                x,
                if sine {
                    sin_taylor(k, center, order, x)
                } else {
                    exp_taylor(k, center, order, x)
                },
            )
        })
        .collect();
    BuiltCase {
        protocol,
        opts: ProblemOpts::default(),
        expected: ExpectedOutcome::Solved(AnswerKind::Expr),
        truth: PlantedTruth::ExprEquivProbes(expected),
        var: Some(v),
        notes: None,
    }
}

fn sin_taylor(k: i64, center: i64, order: i64, x: f64) -> f64 {
    let c = center as f64;
    (0..=order)
        .map(|j| {
            let coefficient = (k as f64).powi(j as i32)
                * (k as f64 * c + j as f64 * std::f64::consts::FRAC_PI_2).sin()
                / factorial(j);
            coefficient * (x - c).powi(j as i32)
        })
        .sum()
}

fn exp_taylor(k: i64, center: i64, order: i64, x: f64) -> f64 {
    let c = center as f64;
    (0..=order)
        .map(|j| {
            let coefficient = (k as f64).powi(j as i32) * (k as f64 * c).exp() / factorial(j);
            coefficient * (x - c).powi(j as i32)
        })
        .sum()
}

fn factorial(n: i64) -> f64 {
    (1..=n).map(|value| value as f64).product::<f64>()
}
