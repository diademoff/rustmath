//! M3 `T6` indefinite integral families: table, u-sub, by-parts, partial fractions, non-elementary.

use math_core::MethodId;
use math_core::ast::Expr;

use crate::families::helpers::{
    VARS_SINGLE, ast_cos, ast_div, ast_exp, ast_ln, ast_poly, ast_sin, fd_points_above,
};
use crate::fmt_expr::{frac, linear, mul_coeff, quadratic, wrap};
use crate::registry::{FamilySpec, GenCtx, Tag};
use crate::truth::{
    AnswerKind, BuiltCase, ExpectedOutcome, FD_POINTS_DEFAULT, FD_POINTS_UNIT, PlantedTruth,
};
use crate::types::{Tier, Topic};

/// `T6` M3 indefinite integral families.
pub const FAMILIES: &[FamilySpec] = &[
    FamilySpec {
        id: "m3_int_poly",
        tier: Tier::T6,
        topic: Topic::Integrals,
        difficulty_weight: 10,
        expected_methods: &[MethodId::IntegralTable],
        tags: &[],
        allowed_vars: VARS_SINGLE,
        build: build_poly,
    },
    FamilySpec {
        id: "m3_int_usub",
        tier: Tier::T6,
        topic: Topic::Integrals,
        difficulty_weight: 20,
        expected_methods: &[MethodId::IntegralSubstitution, MethodId::IntegralTable],
        tags: &[],
        allowed_vars: VARS_SINGLE,
        build: build_usub,
    },
    FamilySpec {
        id: "m3_int_parts",
        tier: Tier::T6,
        topic: Topic::Integrals,
        difficulty_weight: 30,
        expected_methods: &[MethodId::IntegralByParts],
        tags: &[],
        allowed_vars: VARS_SINGLE,
        build: build_parts,
    },
    FamilySpec {
        id: "m3_int_trig_pow",
        tier: Tier::T6,
        topic: Topic::Integrals,
        difficulty_weight: 35,
        expected_methods: &[
            MethodId::IntegralTable,
            MethodId::IntegralByParts,
            MethodId::IntegralSubstitution,
        ],
        tags: &[],
        allowed_vars: VARS_SINGLE,
        build: build_trig_pow,
    },
    FamilySpec {
        id: "m3_int_partial_frac",
        tier: Tier::T6,
        topic: Topic::Integrals,
        difficulty_weight: 40,
        expected_methods: &[MethodId::IntegralPartialFractions, MethodId::IntegralTable],
        tags: &[],
        allowed_vars: VARS_SINGLE,
        build: build_partial_frac,
    },
    FamilySpec {
        id: "m3_int_non_elementary",
        tier: Tier::T6,
        topic: Topic::Integrals,
        difficulty_weight: 45,
        expected_methods: &[],
        tags: &[Tag::OutOfScope, Tag::BoundedSpace],
        allowed_vars: VARS_SINGLE,
        build: build_non_elementary,
    },
];

fn indef_case(expr: &str, integrand: Expr, points: Vec<f64>, var: &'static str) -> BuiltCase {
    BuiltCase {
        protocol: wrap(&format!("integral({{{expr}}},{{{var}}})")),
        opts: Default::default(),
        expected: ExpectedOutcome::Solved(AnswerKind::Antiderivative),
        truth: PlantedTruth::AntiderivFiniteDiff { integrand, points },
        var: Some(var),
        notes: None,
    }
}

fn build_poly(ctx: &mut GenCtx) -> BuiltCase {
    let max_c = ctx.scaled(9, 15);
    let a = ctx.rng.range_i64(2, max_c);
    let b = ctx.rng.nonzero_i64(-max_c, max_c);
    let c = ctx.rng.range_i64(1, max_c);
    indef_case(
        &quadratic(a, b, c, ctx.var),
        ast_poly(&[a, b, c], ctx.var),
        FD_POINTS_DEFAULT.to_vec(),
        ctx.var,
    )
}

fn build_usub(ctx: &mut GenCtx) -> BuiltCase {
    let max_c = ctx.scaled(10, 16);
    let a = ctx.rng.range_i64(2, max_c);
    let b = ctx.rng.range_i64(1, max_c);
    let k = ctx.rng.range_i64(1, 12);
    let v = ctx.var;
    let pts = FD_POINTS_DEFAULT.to_vec();
    match ctx.rng.range_usize(0, 4) {
        0 => indef_case(
            &mul_coeff(k, &format!("cos({{{}}})", linear(a, b, v))),
            Expr::mul(vec![Expr::int(k), ast_cos(ast_poly(&[a, b], v))]),
            pts,
            v,
        ),
        1 => {
            let ae = ctx.rng.range_i64(2, 4);
            let be = ctx.rng.nonzero_i64(-3, 3);
            indef_case(
                &mul_coeff(k, &format!("\\e^({})", linear(ae, be, v))),
                Expr::mul(vec![Expr::int(k), ast_exp(ast_poly(&[ae, be], v))]),
                FD_POINTS_UNIT.to_vec(),
                v,
            )
        }
        2 => {
            let coef = 2 * a;
            let expr = format!("{coef}*{v}*cos({{{a}*{v}^2+{b}}})");
            let ast = Expr::mul(vec![
                Expr::int(coef),
                Expr::sym(v),
                ast_cos(ast_poly(&[a, 0, b], v)),
            ]);
            indef_case(&expr, ast, pts, v)
        }
        3 => {
            let coef = 2 * k;
            let be = ctx.rng.range_i64(1, 4);
            let expr = format!("{coef}*{v}*\\e^({v}^2+{be})");
            let ast = Expr::mul(vec![
                Expr::int(coef),
                Expr::sym(v),
                ast_exp(ast_poly(&[1, 0, be], v)),
            ]);
            indef_case(&expr, ast, FD_POINTS_UNIT.to_vec(), v)
        }
        _ => {
            let coef = 2 * k;
            let expr = frac(&format!("{coef}*{v}"), &quadratic(1, 0, b, v));
            let ast = ast_div(ast_poly(&[coef, 0], v), ast_poly(&[1, 0, b], v));
            indef_case(&expr, ast, pts, v)
        }
    }
}

fn build_parts(ctx: &mut GenCtx) -> BuiltCase {
    let max_c = ctx.scaled(10, 16);
    let a = ctx.rng.range_i64(2, max_c);
    let ae = ctx.rng.range_i64(2, 4);
    let k = ctx.rng.range_i64(1, 14);
    let v = ctx.var;
    let pts = FD_POINTS_DEFAULT.to_vec();
    match ctx.rng.range_usize(0, 3) {
        0 => {
            let expr = format!("{}*\\e^({ae}*{v})", linear(k, 0, v));
            let ast = Expr::mul(vec![
                Expr::int(k),
                Expr::sym(v),
                ast_exp(ast_poly(&[ae, 0], v)),
            ]);
            indef_case(&expr, ast, FD_POINTS_UNIT.to_vec(), v)
        }
        1 => {
            let expr = format!("{}*sin({{{a}*{v}}})", linear(k, 0, v));
            let ast = Expr::mul(vec![
                Expr::int(k),
                Expr::sym(v),
                ast_sin(ast_poly(&[a, 0], v)),
            ]);
            indef_case(&expr, ast, pts, v)
        }
        2 => {
            let expr = mul_coeff(k, &format!("ln({{{a}*{v}}})"));
            let ast = Expr::mul(vec![Expr::int(k), ast_ln(ast_poly(&[a, 0], v))]);
            indef_case(&expr, ast, fd_points_above(0.0), v)
        }
        _ => {
            let b = ctx.rng.range_i64(1, 5);
            let expr = format!(
                "{}*sin({{{}}})",
                mul_coeff(k, &format!("\\e^({ae}*{v})")),
                linear(b, 0, v)
            );
            let ast = Expr::mul(vec![
                Expr::int(k),
                ast_exp(ast_poly(&[ae, 0], v)),
                ast_sin(ast_poly(&[b, 0], v)),
            ]);
            indef_case(&expr, ast, FD_POINTS_UNIT.to_vec(), v)
        }
    }
}

fn build_trig_pow(ctx: &mut GenCtx) -> BuiltCase {
    let max_c = ctx.scaled(14, 24);
    let a = ctx.rng.range_i64(1, max_c);
    let k = ctx.rng.range_i64(1, max_c);
    let v = ctx.var;
    let ax = linear(a, 0, v);
    let ax_ast = ast_poly(&[a, 0], v);
    let pts = FD_POINTS_DEFAULT.to_vec();
    match ctx.rng.range_usize(0, 2) {
        0 => {
            let expr = mul_coeff(k, &format!("sin({{{ax}}})^2"));
            let ast = Expr::mul(vec![Expr::int(k), Expr::pow(ast_sin(ax_ast), Expr::int(2))]);
            indef_case(&expr, ast, pts, v)
        }
        1 => {
            let expr = mul_coeff(k, &format!("cos({{{ax}}})^2"));
            let ast = Expr::mul(vec![Expr::int(k), Expr::pow(ast_cos(ax_ast), Expr::int(2))]);
            indef_case(&expr, ast, pts, v)
        }
        _ => {
            let expr = format!("{}*cos({{{ax}}})", mul_coeff(k, &format!("sin({{{ax}}})")));
            let ast = Expr::mul(vec![Expr::int(k), ast_sin(ax_ast.clone()), ast_cos(ax_ast)]);
            indef_case(&expr, ast, pts, v)
        }
    }
}

fn build_partial_frac(ctx: &mut GenCtx) -> BuiltCase {
    let max_c = ctx.scaled(10, 15);
    let a = ctx.rng.range_i64(2, max_c);
    let b = ctx.rng.range_i64(1, max_c);
    let v = ctx.var;
    let pts = FD_POINTS_DEFAULT.to_vec();
    match ctx.rng.range_usize(0, 2) {
        0 => {
            let expr = frac(&b.to_string(), &quadratic(1, 0, -(a * a), v));
            let ast = ast_div(Expr::int(b), ast_poly(&[1, 0, -(a * a)], v));
            indef_case(&expr, ast, pts, v)
        }
        1 => {
            let r1 = ctx.rng.range_i64(1, 6);
            let r2 = r1 + ctx.rng.range_i64(1, 5);
            let coeffs = [1, -(r1 + r2), r1 * r2];
            let expr = frac(&linear(1, b, v), &quadratic(1, coeffs[1], coeffs[2], v));
            let ast = ast_div(ast_poly(&[1, b], v), ast_poly(&coeffs, v));
            indef_case(&expr, ast, pts, v)
        }
        _ => {
            let expr = frac(&b.to_string(), &quadratic(1, 0, a * a, v));
            let ast = ast_div(Expr::int(b), ast_poly(&[1, 0, a * a], v));
            indef_case(&expr, ast, pts, v)
        }
    }
}

fn build_non_elementary(ctx: &mut GenCtx) -> BuiltCase {
    let k = ctx.rng.range_i64(1, 5);
    let v = ctx.var;
    let body = if k == 1 {
        format!("integral({{\\e^({v}^2)}},{{{v}}})")
    } else {
        format!("integral({{\\e^({k}*{v}^2)}},{{{v}}})")
    };
    BuiltCase {
        protocol: wrap(&body),
        opts: Default::default(),
        expected: ExpectedOutcome::OutOfScope,
        truth: PlantedTruth::StructuralOnly,
        var: Some(v),
        notes: Some("non-elementary"),
    }
}
