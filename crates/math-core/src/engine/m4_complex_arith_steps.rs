//! Stepwise complex arithmetic rewrites (grouping, FOIL, conjugate division).

#![forbid(unsafe_code)]

use crate::ast::{
    CalcKind, CalcLine, Confidence, Expr, MathConst, Obligation, StepDetail, StepKind,
};

use super::complex;
use super::kernels::KernelStep;
use super::m4_complex_pow_steps::power_steps;
use super::m4_complex_steps::{
    add_expr, complex_step, distinct, imaginary_square, is_zero, neg_expr, product, rect, split,
    zero,
};

fn transform_step(after: Expr, rule: &'static str, detail: Option<StepDetail>) -> KernelStep {
    KernelStep {
        after,
        obligation: Obligation::ComplexIdentity { check_polar: false },
        args: Vec::new(),
        kind: StepKind::Transform,
        rule: Some(rule),
        detail,
        substeps: Vec::new(),
    }
}

/// Emits distinct textbook steps for complex addition, products, quotients, and powers.
pub(crate) fn arith_steps(problem: &Expr, rectangle: &Expr) -> Vec<KernelStep> {
    let mut steps = Vec::new();
    let base_expr = if let Some(extracted) = super::complex_multisurd::rewrite_neg_sqrts(problem) {
        push_if_new(
            &mut steps,
            problem,
            rectangle,
            extracted.clone(),
            "arith_simplify_radicals",
            None,
        );
        extracted
    } else {
        problem.clone()
    };
    let effective = if let Some(simplified) = simplify_power_factors(&base_expr) {
        push_if_new(
            &mut steps,
            &base_expr,
            rectangle,
            simplified.clone(),
            "complex_power_split",
            None,
        );
        simplified
    } else {
        base_expr
    };
    if let Some(chain) = quotient_steps(&effective, rectangle) {
        steps.extend(chain);
    } else if let Some(chain) = power_steps(&effective, rectangle) {
        steps.extend(chain);
    } else if let Some(chain) = foil_steps(&effective, rectangle) {
        steps.extend(chain);
    } else if let Some(grouped) = grouping(&effective) {
        push_if_new(
            &mut steps,
            &effective,
            rectangle,
            grouped,
            "complex_group_parts",
            None,
        );
    }
    let mut last = complex_step(rectangle.clone(), false, "complex_arith_eval");
    last.kind = StepKind::Conclusion;
    if steps.is_empty() {
        last.detail = fallback_detail(problem, rectangle);
    }
    steps.push(last);
    steps
}

fn fallback_detail(problem: &Expr, rectangle: &Expr) -> Option<StepDetail> {
    if has_imaginary_square(problem) {
        return Some(StepDetail::Calculations(vec![imaginary_square()]));
    }
    distinct(problem, rectangle).then(|| {
        StepDetail::Calculations(vec![CalcLine {
            kind: CalcKind::ExprChain,
            lhs: None,
            var: None,
            formula: None,
            chain: vec![problem.clone(), rectangle.clone()],
            confidence: Confidence::Proved,
        }])
    })
}

/// Rewrites positive integer power factors inside a product to rectangular form.
fn simplify_power_factors(problem: &Expr) -> Option<Expr> {
    let Expr::Mul(items) = problem else {
        return None;
    };
    let mut changed = false;
    let mut rewritten = Vec::with_capacity(items.len());
    for item in items {
        if let Expr::Pow(base, exp) = item
            && let Expr::Int(power) = exp.as_ref()
            && power.to_i64() == Some(-1)
            && let Some(inner) = simplify_positive_power(base)
        {
            changed = true;
            rewritten.push(Expr::pow(inner, exp.as_ref().clone()));
            continue;
        }
        if let Some(simplified) = simplify_positive_power(item) {
            changed = true;
            rewritten.push(simplified);
        } else {
            rewritten.push(item.clone());
        }
    }
    changed.then(|| Expr::mul(rewritten))
}

fn simplify_positive_power(expr: &Expr) -> Option<Expr> {
    let Expr::Pow(base, exp) = expr else {
        return None;
    };
    let Expr::Int(power) = exp.as_ref() else {
        return None;
    };
    if power.to_i64()? <= 1 || matches!(base.as_ref(), Expr::Const(MathConst::I)) {
        return None;
    }
    let value = complex::eval(expr, 0).ok()?;
    Some(complex::complex_expr(&value.re, &value.im))
}

fn split_parts(expr: &Expr) -> Option<(Expr, Expr)> {
    split(expr, 0).or_else(|| {
        let value = complex::eval(expr, 0).ok()?;
        Some((value.re.to_expr(), value.im.to_expr()))
    })
}

pub(super) fn push_if_new(
    steps: &mut Vec<KernelStep>,
    problem: &Expr,
    rectangle: &Expr,
    candidate: Expr,
    rule: &'static str,
    detail: Option<StepDetail>,
) {
    let prev = steps.last().map_or(problem, |step| &step.after);
    if distinct(&candidate, prev) && distinct(&candidate, rectangle) {
        steps.push(transform_step(candidate, rule, detail));
    }
}

fn has_imaginary_square(expr: &Expr) -> bool {
    matches!(
        expr,
        Expr::Pow(base, exp)
            if matches!(base.as_ref(), Expr::Const(MathConst::I))
                && matches!(exp.as_ref(), Expr::Int(v) if v.to_i64().is_some_and(|n| n.abs() >= 2))
    ) || expr.any_child(has_imaginary_square)
}

fn grouping(problem: &Expr) -> Option<Expr> {
    let Expr::Add(items) = problem else {
        return None;
    };
    let mut parts = (zero(), zero());
    for item in items {
        let (re, im) = split_parts(item)?;
        parts = (add_expr(parts.0, re), add_expr(parts.1, im));
    }
    Some(rect(parts.0, parts.1))
}

/// Expands `(a + bi)(c + di)` into explicit 4-term FOIL before substituting `i^2 = -1`.
pub(super) fn foil_raw(left: &(Expr, Expr), right: &(Expr, Expr)) -> Expr {
    let i_unit = Expr::constant(MathConst::I);
    let i_sq = Expr::pow(i_unit.clone(), Expr::int(2));
    let ac = eval_small(&product(vec![left.0.clone(), right.0.clone()]));
    let ad = eval_small(&product(vec![left.0.clone(), right.1.clone()]));
    let bc = eval_small(&product(vec![left.1.clone(), right.0.clone()]));
    let bd = eval_small(&product(vec![left.1.clone(), right.1.clone()]));
    let terms = vec![
        ac,
        product(vec![ad, i_unit.clone()]),
        product(vec![bc, i_unit]),
        product(vec![bd, i_sq]),
    ];
    sum_nonzero(terms)
}

/// Substitutes `i^2 = -1` into a complex product and groups real/imaginary parts.
pub(super) fn foil_grouped(left: &(Expr, Expr), right: &(Expr, Expr)) -> Expr {
    let ac = eval_small(&product(vec![left.0.clone(), right.0.clone()]));
    let neg_bd = eval_small(&neg_expr(product(vec![left.1.clone(), right.1.clone()])));
    let ad = eval_small(&product(vec![left.0.clone(), right.1.clone()]));
    let bc = eval_small(&product(vec![left.1.clone(), right.0.clone()]));
    rect(add_expr(ac, neg_bd), add_expr(ad, bc))
}

fn foil_steps(problem: &Expr, rectangle: &Expr) -> Option<Vec<KernelStep>> {
    let Expr::Mul(items) = problem else {
        return None;
    };
    if items.len() != 2 {
        return None;
    }
    let left = split_parts(&items[0])?;
    let right = split_parts(&items[1])?;
    let mut steps = Vec::new();
    let expanded = foil_raw(&left, &right);
    push_if_new(
        &mut steps,
        problem,
        rectangle,
        expanded,
        "complex_foil_expand",
        None,
    );
    let grouped = foil_grouped(&left, &right);
    let detail = Some(StepDetail::Calculations(vec![imaginary_square()]));
    push_if_new(
        &mut steps,
        problem,
        rectangle,
        grouped,
        "complex_substitute_i_sq",
        detail,
    );
    (!steps.is_empty()).then_some(steps)
}

fn quotient_steps(problem: &Expr, rectangle: &Expr) -> Option<Vec<KernelStep>> {
    let (numerator, divisor) = extract_quotient(problem)?;
    let (re, im) = split_parts(&divisor)?;
    if is_zero(&im) {
        return None;
    }
    let conj_parts = (re.clone(), neg_expr(im.clone()));
    let conjugate = rect(conj_parts.0.clone(), conj_parts.1.clone());
    let num_expr = product(numerator);
    let mut steps = Vec::new();
    let after_conj = product(vec![
        product(vec![num_expr.clone(), conjugate.clone()]),
        Expr::pow(product(vec![divisor, conjugate]), Expr::int(-1)),
    ]);
    push_if_new(
        &mut steps,
        problem,
        rectangle,
        after_conj,
        "complex_mul_conjugate",
        None,
    );

    let im_mag = abs_expr(&im);
    let norm_sq = add_expr(
        Expr::pow(abs_expr(&re), Expr::int(2)),
        Expr::pow(im_mag, Expr::int(2)),
    );
    let num_parts = split_parts(&num_expr)?;
    let after_expand = product(vec![
        foil_raw(&num_parts, &conj_parts),
        Expr::pow(norm_sq.clone(), Expr::int(-1)),
    ]);
    let sq_detail = Some(StepDetail::Calculations(vec![imaginary_square()]));
    push_if_new(
        &mut steps,
        problem,
        rectangle,
        after_expand,
        "complex_expand_quotient",
        sq_detail,
    );

    if let (Ok(num_val), Ok(den_val)) = (
        complex::eval(&product(vec![num_expr, rect(re, neg_expr(im))]), 0),
        complex::eval(&norm_sq, 0),
    ) {
        let simp_num = complex::complex_expr(&num_val.re, &num_val.im);
        let simp_den = complex::complex_expr(&den_val.re, &den_val.im);
        let after_simp = product(vec![simp_num, Expr::pow(simp_den, Expr::int(-1))]);
        push_if_new(
            &mut steps,
            problem,
            rectangle,
            after_simp,
            "complex_simplify_quotient",
            None,
        );
    }
    (!steps.is_empty()).then_some(steps)
}

fn extract_quotient(problem: &Expr) -> Option<(Vec<Expr>, Expr)> {
    let Expr::Mul(items) = problem else {
        return None;
    };
    let mut numerator = Vec::new();
    let mut divisor = None;
    for item in items {
        match item {
            Expr::Pow(base, exp) if matches!(exp.as_ref(), Expr::Int(value) if value.to_i64() == Some(-1)) =>
            {
                if divisor.is_some() {
                    return None;
                }
                divisor = Some(base.as_ref().clone());
            }
            _ => numerator.push(item.clone()),
        }
    }
    Some((numerator, divisor?))
}

fn abs_expr(expr: &Expr) -> Expr {
    match expr {
        Expr::Int(v) if v.is_negative() => Expr::Int(v.neg_val()),
        Expr::Rat(v) if v.is_negative() => Expr::Rat(v.neg_val()),
        other => other.clone(),
    }
}

fn eval_small(expr: &Expr) -> Expr {
    complex::eval(expr, 0)
        .ok()
        .map(|val| complex::complex_expr(&val.re, &val.im))
        .unwrap_or_else(|| expr.clone())
}

fn sum_nonzero(terms: Vec<Expr>) -> Expr {
    let kept: Vec<Expr> = terms.into_iter().filter(|t| !is_zero(t)).collect();
    match kept.len() {
        0 => zero(),
        1 => kept.into_iter().next().unwrap_or_else(zero),
        _ => Expr::add(kept),
    }
}
