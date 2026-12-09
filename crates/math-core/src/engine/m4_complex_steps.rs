//! Textbook intermediate steps for complex arithmetic and polynomial roots.
//!
//! Every intermediate keeps the original complex value, so it is certified by
//! `ComplexIdentity` or `EqAddSub`; the terminal step carries the answer.

#![forbid(unsafe_code)]

use crate::ast::{
    Answer, CalcKind, CalcLine, Confidence, Expr, FuncKind, MathConst, Obligation, StepDetail,
    StepKind,
};

use super::eval_chain;
use super::kernels::{KernelOutcome, KernelStep};

/// Builds one complex identity step.
pub(crate) fn complex_step(after: Expr, check_polar: bool, rule: &'static str) -> KernelStep {
    KernelStep {
        after,
        obligation: Obligation::ComplexIdentity { check_polar },
        args: Vec::new(),
        kind: StepKind::Conclusion,
        rule: Some(rule),
        detail: None,
        substeps: Vec::new(),
    }
}

/// Wraps an ordered step list into a kernel outcome, answer on the last step.
pub(crate) fn assemble(steps: Vec<KernelStep>, answer: Option<Answer>) -> Option<KernelOutcome> {
    let mut iter = steps.into_iter();
    let step = iter.next()?;
    Some(KernelOutcome {
        step,
        answer,
        guards: Vec::new(),
        extra_steps: iter.map(|item| (None, item)).collect(),
    })
}

/// True when two expressions differ both structurally and visually.
pub(crate) fn distinct(left: &Expr, right: &Expr) -> bool {
    left != right
        && crate::display_ast::expr_to_display(left) != crate::display_ast::expr_to_display(right)
        && left.to_string() != right.to_string()
}

fn zero() -> Expr {
    Expr::int(0)
}

fn is_zero(expr: &Expr) -> bool {
    matches!(expr, Expr::Int(value) if value.is_zero())
        || matches!(expr, Expr::Rat(value) if value.is_zero())
}

fn add_expr(left: Expr, right: Expr) -> Expr {
    if is_zero(&left) {
        return right;
    }
    if is_zero(&right) {
        return left;
    }
    Expr::add(vec![left, right])
}

fn neg_expr(expr: Expr) -> Expr {
    if is_zero(&expr) {
        expr
    } else {
        Expr::mul(vec![Expr::int(-1), expr])
    }
}

fn sub_expr(left: Expr, right: Expr) -> Expr {
    add_expr(left, neg_expr(right))
}

fn product(factors: Vec<Expr>) -> Expr {
    let mut kept = Vec::new();
    for factor in factors {
        if is_zero(&factor) {
            return zero();
        }
        if !matches!(&factor, Expr::Int(value) if value.is_one()) {
            kept.push(factor);
        }
    }
    match kept.len() {
        0 => Expr::int(1),
        1 => kept.remove(0),
        _ => Expr::mul(kept),
    }
}

fn rect(re: Expr, im: Expr) -> Expr {
    if is_zero(&im) {
        return re;
    }
    let imaginary = product(vec![im, Expr::constant(MathConst::I)]);
    add_expr(re, imaginary)
}

/// Splits a closed real/imaginary expression without evaluating it fully.
fn split(expr: &Expr, depth: usize) -> Option<(Expr, Expr)> {
    if depth > 32 {
        return None;
    }
    let next = depth + 1;
    match expr {
        Expr::Const(MathConst::I) => Some((zero(), Expr::int(1))),
        Expr::Int(_) | Expr::Rat(_) => Some((expr.clone(), zero())),
        Expr::Const(_) => Some((expr.clone(), zero())),
        Expr::Add(items) => {
            let mut parts = (zero(), zero());
            for item in items {
                let (re, im) = split(item, next)?;
                parts = (add_expr(parts.0, re), add_expr(parts.1, im));
            }
            Some(parts)
        }
        Expr::Mul(items) => {
            let mut parts = (Expr::int(1), zero());
            for item in items {
                let other = split(item, next)?;
                parts = multiply(&parts, &other);
            }
            Some(parts)
        }
        Expr::Pow(base, exponent) => {
            let power = match exponent.as_ref() {
                Expr::Int(value) => value.to_i64()?,
                _ => return None,
            };
            if matches!(base.as_ref(), Expr::Const(MathConst::I)) {
                return Some(match power.rem_euclid(4) {
                    0 => (Expr::int(1), zero()),
                    1 => (zero(), Expr::int(1)),
                    2 => (Expr::int(-1), zero()),
                    _ => (zero(), Expr::int(-1)),
                });
            }
            if power.unsigned_abs() > 8 {
                return None;
            }
            let base = split(base, next)?;
            Some(power_parts(&base, power))
        }
        Expr::Func(FuncKind::Conj, args) if args.len() == 1 => {
            let (re, im) = split(&args[0], next)?;
            Some((re, neg_expr(im)))
        }
        _ => None,
    }
}

fn multiply(left: &(Expr, Expr), right: &(Expr, Expr)) -> (Expr, Expr) {
    let ac = product(vec![left.0.clone(), right.0.clone()]);
    let bd = product(vec![left.1.clone(), right.1.clone()]);
    let ad = product(vec![left.0.clone(), right.1.clone()]);
    let bc = product(vec![left.1.clone(), right.0.clone()]);
    (sub_expr(ac, bd), add_expr(ad, bc))
}

fn power_parts(base: &(Expr, Expr), power: i64) -> (Expr, Expr) {
    let magnitude = power.unsigned_abs();
    let mut result = (Expr::int(1), zero());
    for _ in 0..magnitude {
        result = multiply(&result, base);
    }
    if power >= 0 {
        return result;
    }
    let norm = add_expr(
        product(vec![base.0.clone(), base.0.clone()]),
        product(vec![base.1.clone(), base.1.clone()]),
    );
    inversed(&result, &norm)
}

fn inversed(parts: &(Expr, Expr), norm: &Expr) -> (Expr, Expr) {
    let inverse = Expr::pow(norm.clone(), Expr::int(-1));
    (
        product(vec![parts.0.clone(), inverse.clone()]),
        neg_expr(product(vec![parts.1.clone(), inverse])),
    )
}

/// Groups an additive complex expression into `(a + c) + (b + d) i`.
fn grouping(problem: &Expr) -> Option<Expr> {
    let Expr::Add(items) = problem else {
        return None;
    };
    let mut parts = (zero(), zero());
    for item in items {
        let (re, im) = split(item, 0)?;
        parts = (add_expr(parts.0, re), add_expr(parts.1, im));
    }
    Some(rect(parts.0, parts.1))
}

/// Applies FOIL to a product, keeping `i^2 = -1` visible before evaluation.
fn foil(problem: &Expr) -> Option<Expr> {
    let Expr::Mul(items) = problem else {
        return None;
    };
    if items.len() < 2 {
        return None;
    }
    let mut parts = (Expr::int(1), zero());
    for item in items {
        parts = multiply(&parts, &split(item, 0)?);
    }
    Some(rect(parts.0, parts.1))
}

/// Multiplies numerator and denominator by the conjugate of the divisor.
fn conjugate_split(problem: &Expr) -> Option<(Expr, Expr)> {
    let Expr::Mul(items) = problem else {
        return None;
    };
    let mut numerator: Vec<Expr> = Vec::new();
    let mut divisor = None;
    for item in items {
        match item {
            Expr::Pow(base, exponent) if matches!(exponent.as_ref(), Expr::Int(value) if value.to_i64() == Some(-1)) =>
            {
                if divisor.is_some() {
                    return None;
                }
                divisor = Some(base.as_ref().clone());
            }
            _ => numerator.push(item.clone()),
        }
    }
    let divisor = divisor?;
    let conjugate = Expr::func(FuncKind::Conj, vec![divisor.clone()]);
    let mut top = numerator;
    top.push(conjugate.clone());
    let top = product(top);
    let raw_denominator = product(vec![divisor.clone(), conjugate]);
    let after_expand = product(vec![top.clone(), Expr::pow(raw_denominator, Expr::int(-1))]);
    let (re, im) = split(&divisor, 0)?;
    let norm = add_expr(product(vec![re.clone(), re]), product(vec![im.clone(), im]));
    let after_eval = product(vec![top, Expr::pow(norm, Expr::int(-1))]);
    Some((after_expand, after_eval))
}

/// Emits the didactic chain for one complex arithmetic problem plus the answer.
pub(crate) fn arith_steps(problem: &Expr, rectangle: &Expr) -> Vec<KernelStep> {
    let mut steps = Vec::new();
    let push = |candidate: Expr, steps: &mut Vec<KernelStep>| {
        if distinct(&candidate, problem) && distinct(&candidate, rectangle) {
            steps.push(complex_step(candidate, false, "complex_arith_eval"));
        }
    };
    let square_detail = || StepDetail::Calculations(vec![imaginary_square()]);
    if let Some((expanded, evaluated)) = conjugate_split(problem) {
        let start = steps.len();
        push(expanded, &mut steps);
        push(evaluated, &mut steps);
        for step in &mut steps[start..] {
            step.detail = Some(square_detail());
        }
    } else if let Some(candidate) = foil(problem) {
        let start = steps.len();
        push(candidate, &mut steps);
        if steps.len() > start {
            steps[start].detail = Some(square_detail());
        }
    } else if let Some(candidate) = grouping(problem) {
        push(candidate, &mut steps);
    }
    let mut last = complex_step(rectangle.clone(), false, "complex_arith_eval");
    last.obligation = Obligation::ComplexIdentity { check_polar: false };
    last.kind = StepKind::Conclusion;
    steps.push(last);
    steps
}

/// Builds one display-only calculation line around one exact value.
pub(crate) fn calculation(value: Expr) -> StepDetail {
    calculations(vec![value])
}

/// Builds one calculation detail around an explicit verified chain.
pub(crate) fn calculation_chain(chain: Vec<Expr>) -> StepDetail {
    StepDetail::Calculations(vec![CalcLine {
        kind: CalcKind::ExprChain,
        lhs: None,
        var: None,
        formula: None,
        chain,
        confidence: Confidence::Proved,
    }])
}

/// Builds display-only calculation lines around several exact values.
pub(crate) fn calculations(values: Vec<Expr>) -> StepDetail {
    StepDetail::Calculations(
        values
            .into_iter()
            .map(|value| CalcLine {
                kind: CalcKind::ExprChain,
                lhs: None,
                var: None,
                formula: None,
                chain: vec![value],
                confidence: Confidence::Proved,
            })
            .collect(),
    )
}

/// Stepwise `r = sqrt(a^2 + b^2)` modulus and argument detail.
pub(crate) fn polar_detail(re: &Expr, im: &Expr, modulus: &Expr, argument: &Expr) -> StepDetail {
    let formula = Expr::func(
        FuncKind::Sqrt,
        vec![Expr::add(vec![
            Expr::pow(re.clone(), Expr::int(2)),
            Expr::pow(im.clone(), Expr::int(2)),
        ])],
    );
    let chain = eval_chain::arith_eval_chain(&formula, modulus);
    StepDetail::Calculations(vec![
        CalcLine {
            kind: CalcKind::ExprChain,
            lhs: None,
            var: None,
            formula: None,
            chain,
            confidence: Confidence::Proved,
        },
        CalcLine {
            kind: CalcKind::ExprChain,
            lhs: None,
            var: None,
            formula: None,
            chain: vec![argument.clone()],
            confidence: Confidence::Proved,
        },
    ])
}

/// Calculation line showing the `i^2 = -1` step used by complex products.
pub(crate) fn imaginary_square() -> CalcLine {
    CalcLine {
        kind: CalcKind::ExprChain,
        lhs: None,
        var: None,
        formula: None,
        chain: vec![
            Expr::pow(Expr::constant(MathConst::I), Expr::int(2)),
            Expr::int(-1),
        ],
        confidence: Confidence::Proved,
    }
}

/// Builds one ordinary algebraic rewrite step with an attached calculation.
pub(crate) fn algebra_step(after: Expr, detail: StepDetail, rule: &'static str) -> KernelStep {
    KernelStep {
        after,
        obligation: Obligation::EqAddSub,
        args: Vec::new(),
        kind: StepKind::Transform,
        rule: Some(rule),
        detail: Some(detail),
        substeps: Vec::new(),
    }
}

/// Rejects a step that would not move the trace.
pub(crate) fn meaningful(candidate: &Expr, current: &Expr) -> bool {
    distinct(candidate, current) && !crate::verify::is_no_op(candidate, current)
}
