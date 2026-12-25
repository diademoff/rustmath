//! Textbook multi-step differentiation for `DerivStandard` and `DerivHigherOrder`.

use crate::ast::{
    Answer, CalcKind, CalcLine, Confidence, Constraint, Expr, Obligation, Step, StepDetail,
    SymbolId, Unsupported,
};
use crate::canon::canon;

use super::deriv_rules;
use super::kernels::{KernelOutcome, KernelStep};
use super::steps_m3_calc::deriv_rule_shape;

/// Builds the derivative chain for a formal `Deriv { body, var, order }`.
pub(crate) fn build(body: &Expr, var: &SymbolId, order: u8) -> Result<KernelOutcome, Unsupported> {
    if order == 0 {
        return zeroth_order(body);
    }
    if order == 1 {
        let chain = first_order(body, var, true)?;
        return Ok(outcome_from(
            chain.steps,
            Answer::Expr(chain.final_after),
            chain.guards,
        ));
    }
    if order > crate::ast::MAX_DERIV_ORDER {
        return super::deriv_leibniz_order::build(body, var, order);
    }
    higher_order(body, var, order)
}

struct FirstOrder {
    steps: Vec<KernelStep>,
    final_after: Expr,
    guards: Vec<Constraint>,
}
fn zeroth_order(body: &Expr) -> Result<KernelOutcome, Unsupported> {
    let after = canon(body)?;
    let step = kernel_step(
        after.clone(),
        Obligation::DerivativeCheck,
        vec![after.clone()],
        None,
    );
    Ok(outcome_from(vec![step], Answer::Expr(after), Vec::new()))
}

fn first_order(body: &Expr, var: &SymbolId, canonical: bool) -> Result<FirstOrder, Unsupported> {
    let (raw, mut guards) = deriv_rules::differentiate(body, var)?;
    let final_after = if canonical { canon(&raw)? } else { raw };
    super::deriv::structural_guards(&final_after, &mut guards);
    super::m2_domain::collect_pow_guards(body, &mut guards);
    super::m2_domain::collect_pow_guards(&final_after, &mut guards);
    let shape = deriv_rule_shape(body, var).unwrap_or_else(|| final_after.clone());
    let mut final_step = kernel_step(
        final_after.clone(),
        Obligation::DerivativeCheck,
        vec![shape],
        log_differentiation_detail(body, var),
    );
    let expanded = expansion(body, var);
    if let Some((value, _)) = &expanded {
        super::deriv::structural_guards(value, &mut guards);
    }
    let steps = match expanded {
        Some((value, exp_rule)) if !same_visible(&value, &final_after) => {
            let mut first = kernel_step(value.clone(), Obligation::DerivStep, Vec::new(), None);
            first.rule = Some(exp_rule);
            match substituted_terms(&value) {
                Some(substituted)
                    if matches!(
                        exp_rule,
                        "deriv_quotient"
                            | "deriv_product"
                            | "deriv_chain"
                            | "deriv_sum"
                            | "deriv_table"
                    ) && !same_visible(&value, &substituted)
                        && !same_visible(&substituted, &final_after)
                        && !crate::verify::is_no_op(&value, &substituted)
                        && !crate::verify::is_no_op(&substituted, &final_after) =>
                {
                    let mut evaluated =
                        kernel_step(substituted, Obligation::DerivStep, Vec::new(), None);
                    evaluated.rule = Some("deriv_eval_terms");
                    final_step.rule = Some("deriv_simplify");
                    vec![first, evaluated, final_step]
                }
                _ => {
                    final_step.rule = Some(table_rule(exp_rule));
                    vec![first, final_step]
                }
            }
        }
        _ => vec![final_step],
    };
    Ok(FirstOrder {
        steps,
        final_after,
        guards,
    })
}

fn higher_order(body: &Expr, var: &SymbolId, order: u8) -> Result<KernelOutcome, Unsupported> {
    let mut prev_raw = body.clone();
    let mut steps = Vec::new();
    let mut intermediates = Vec::new();
    let mut guards = Vec::new();
    let mut answer = body.clone();
    for level in (1..=order).rev() {
        // Keep raw derivatives between orders to stay within the verifier's term budget.
        let chain = first_order(&prev_raw, var, level == 1)?;
        let raw_next = chain.final_after;
        let detail = (level > 1 || chain.steps.len() > 1).then(|| {
            StepDetail::SubProof(Box::new(super::steps_m3_calc::derivative_subproof(
                &prev_raw,
                var,
                &chain.steps,
                &chain.guards,
                &raw_next,
            )))
        });
        guards.extend(chain.guards);
        if level > 1 {
            intermediates.push(canon(&raw_next)?);
            let after = Expr::deriv(raw_next.clone(), Some(var.clone()), level - 1);
            steps.push(kernel_step(
                after,
                Obligation::DerivStep,
                Vec::new(),
                detail,
            ));
            prev_raw = raw_next;
        } else {
            answer = raw_next;
            steps.push(kernel_step(
                answer.clone(),
                Obligation::DerivativeCheck,
                intermediates.clone(),
                detail,
            ));
        }
    }
    Ok(outcome_from(steps, Answer::Expr(answer), guards))
}

fn outcome_from(
    mut steps: Vec<KernelStep>,
    answer: Answer,
    guards: Vec<Constraint>,
) -> KernelOutcome {
    let step = steps.remove(0);
    KernelOutcome {
        step,
        answer: Some(answer),
        guards,
        extra_steps: steps.into_iter().map(|item| (None, item)).collect(),
    }
}

fn kernel_step(
    after: Expr,
    obligation: Obligation,
    args: Vec<Expr>,
    detail: Option<StepDetail>,
) -> KernelStep {
    KernelStep {
        after,
        kind: Step::default_kind_for(&obligation),
        obligation,
        args,
        rule: None,
        detail,
        substeps: Vec::new(),
    }
}

/// Shows the logarithmic-differentiation route for `f(x)^g(x)`.
fn log_differentiation_detail(body: &Expr, var: &SymbolId) -> Option<StepDetail> {
    let Expr::Pow(base, exponent) = body else {
        return None;
    };
    if !exponent.free_symbols().contains(var) || !base.free_symbols().contains(var) {
        return None;
    }
    let logarithmic = Expr::mul(vec![
        exponent.as_ref().clone(),
        Expr::ln(base.as_ref().clone()),
    ]);
    let (raw, _) = deriv_rules::differentiate(&logarithmic, var).ok()?;
    let expanded = canon(&raw).ok()?;
    Some(StepDetail::Calculations(vec![CalcLine {
        kind: CalcKind::Deriv,
        lhs: None,
        var: Some(var.clone()),
        formula: Some(deriv_of(&logarithmic, var)),
        chain: vec![expanded],
        confidence: Confidence::Proved,
    }]))
}

fn expansion(expr: &Expr, var: &SymbolId) -> Option<(Expr, &'static str)> {
    match expr {
        Expr::Add(items) if items.len() >= 2 => Some((
            Expr::add(items.iter().map(|item| deriv_of(item, var)).collect()),
            "deriv_sum",
        )),
        Expr::Mul(items) => mul_expansion(items, var),
        Expr::Pow(base, exponent) => pow_expansion(base, exponent, var).map(|e| (e, "deriv_chain")),
        Expr::Func(kind, args) => func_expansion(*kind, args, var).map(|e| (e, "deriv_chain")),
        _ => None,
    }
}

fn mul_expansion(items: &[Expr], var: &SymbolId) -> Option<(Expr, &'static str)> {
    let mut reciprocal = None;
    let mut dependent = 0;
    for (index, item) in items.iter().enumerate() {
        if !item.free_symbols().contains(var) {
            continue;
        }
        dependent += 1;
        if let Expr::Pow(base, exponent) = item
            && is_minus_one(exponent)
            && base.free_symbols().contains(var)
        {
            if reciprocal.is_some() {
                return None;
            }
            reciprocal = Some(index);
        }
    }
    match reciprocal {
        Some(index) => quotient_expansion(items, var, index).map(|e| (e, "deriv_quotient")),
        None => {
            let rule = if dependent <= 1 {
                "deriv_table"
            } else {
                "deriv_product"
            };
            product_expansion(items, var, dependent).map(|e| (e, rule))
        }
    }
}

fn quotient_expansion(items: &[Expr], var: &SymbolId, index: usize) -> Option<Expr> {
    let Expr::Pow(base, _) = &items[index] else {
        return None;
    };
    let u = product_without(items, index);
    let numerator = deriv_rules::sub(
        Expr::mul(vec![deriv_of(&u, var), base.as_ref().clone()]),
        Expr::mul(vec![u, deriv_of(base, var)]),
    );
    let denominator = Expr::pow(base.as_ref().clone(), Expr::int(2));
    Some(Expr::mul(vec![
        numerator,
        Expr::pow(denominator, Expr::int(-1)),
    ]))
}

fn product_expansion(items: &[Expr], var: &SymbolId, dependent: usize) -> Option<Expr> {
    match dependent {
        0 => None,
        1 => Some(Expr::mul(
            items
                .iter()
                .map(|item| {
                    if item.free_symbols().contains(var) {
                        deriv_of(item, var)
                    } else {
                        item.clone()
                    }
                })
                .collect(),
        )),
        _ => {
            let mut terms = Vec::new();
            for (index, item) in items.iter().enumerate() {
                if !item.free_symbols().contains(var) {
                    continue;
                }
                let mut factors = vec![deriv_of(item, var)];
                factors.extend(
                    items
                        .iter()
                        .enumerate()
                        .filter(|(other, _)| *other != index)
                        .map(|(_, factor)| factor.clone()),
                );
                terms.push(Expr::mul(factors));
            }
            Some(Expr::add(terms))
        }
    }
}

fn pow_expansion(base: &Expr, exponent: &Expr, var: &SymbolId) -> Option<Expr> {
    if exponent.free_symbols().contains(var)
        && !matches!(exponent, Expr::Symbol(name) if name == var)
        && crate::canon::eval::as_rat(base).is_some_and(|b| b.is_positive() && !b.is_one())
    {
        return Some(Expr::mul(vec![
            Expr::pow(base.clone(), exponent.clone()),
            Expr::ln(base.clone()),
            deriv_of(exponent, var),
        ]));
    }
    if exponent.free_symbols().contains(var)
        || !base.free_symbols().contains(var)
        || matches!(base, Expr::Symbol(name) if name == var)
    {
        return None;
    }
    let lowered = deriv_rules::sub(exponent.clone(), Expr::int(1));
    Some(Expr::mul(vec![
        exponent.clone(),
        Expr::pow(base.clone(), lowered),
        deriv_of(base, var),
    ]))
}

fn func_expansion(kind: crate::ast::FuncKind, args: &[Expr], var: &SymbolId) -> Option<Expr> {
    let argument = if kind == crate::ast::FuncKind::Root {
        args.get(1)?
    } else {
        args.first()?
    };
    if !argument.free_symbols().contains(var)
        || matches!(argument, Expr::Symbol(name) if name == var)
    {
        return None;
    }
    if kind == crate::ast::FuncKind::Ln
        && let Expr::Func(crate::ast::FuncKind::Abs, inner) = argument
        && let [u] = inner.as_slice()
    {
        return Some(Expr::mul(vec![
            deriv_of(u, var),
            Expr::pow(u.clone(), Expr::int(-1)),
        ]));
    }
    let outer = deriv_rules::outer_rule(kind, args).ok()?;
    Some(Expr::mul(vec![outer, deriv_of(argument, var)]))
}

fn product_without(items: &[Expr], skip: usize) -> Expr {
    let mut rest: Vec<Expr> = items
        .iter()
        .enumerate()
        .filter(|(index, _)| *index != skip)
        .map(|(_, item)| item.clone())
        .collect();
    match rest.len() {
        0 => Expr::int(1),
        1 => rest.remove(0),
        _ => Expr::mul(rest),
    }
}

fn deriv_of(expr: &Expr, var: &SymbolId) -> Expr {
    Expr::deriv(expr.clone(), Some(var.clone()), 1)
}

fn is_minus_one(expr: &Expr) -> bool {
    matches!(expr, Expr::Int(value) if value.to_i64() == Some(-1))
        || matches!(expr, Expr::Rat(value) if value == &crate::num::Rat::from_int(crate::num::Int::from_i64(-1)))
}

/// Rewrites each first-order `d/dx(body)` node into its raw derivative so the
/// evaluated terms are visible before simplification.
fn substituted_terms(expr: &Expr) -> Option<Expr> {
    let replaced = replace_derivs(expr)?;
    if matches!(&replaced, Expr::Add(items) if items.iter().all(|v| *v == Expr::int(0))) {
        return None;
    }
    (replaced.node_count() <= crate::ast::MAX_EXPR_NODES).then_some(replaced)
}

fn replace_derivs(expr: &Expr) -> Option<Expr> {
    if let Expr::Deriv {
        body,
        var: Some(var),
        order: 1,
    } = expr
    {
        return deriv_rules::differentiate(body, var)
            .ok()
            .map(|(raw, _)| raw);
    }
    match expr {
        Expr::Add(items) => Some(Expr::add(replace_all(items)?)),
        Expr::Mul(items) => Some(Expr::mul(replace_all(items)?)),
        Expr::Pow(base, exponent) => {
            Some(Expr::pow(replace_derivs(base)?, replace_derivs(exponent)?))
        }
        Expr::Func(kind, args) => Some(Expr::Func(*kind, replace_all(args)?)),
        Expr::Rel(op, left, right) => Some(Expr::rel(
            *op,
            replace_derivs(left)?,
            replace_derivs(right)?,
        )),
        _ => Some(expr.clone()),
    }
}

fn replace_all(items: &[Expr]) -> Option<Vec<Expr>> {
    items.iter().map(replace_derivs).collect()
}

/// Keeps `deriv_table` for single table entries; multi-term expansions get the
/// broader evaluation wording.
fn table_rule(exp_rule: &'static str) -> &'static str {
    match exp_rule {
        "deriv_sum" | "deriv_product" | "deriv_quotient" => "deriv_simplify",
        _ => "deriv_table",
    }
}

fn same_visible(left: &Expr, right: &Expr) -> bool {
    left == right
        || crate::display_ast::expr_to_display(left) == crate::display_ast::expr_to_display(right)
}

#[cfg(test)]
#[allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]
mod tests {
    use super::*;
    use crate::{parse_protocol, to_expr};

    fn expr(input: &str) -> Expr {
        to_expr(&parse_protocol(input).unwrap()).unwrap()
    }

    #[test]
    fn polynomial_expands_then_concludes() {
        let body = expr("{6*x^3-9*x+4}");
        let outcome = build(&body, &SymbolId::new("x"), 1).unwrap();
        assert_eq!(outcome.step.obligation, Obligation::DerivStep);
        assert_eq!(outcome.extra_steps.len(), 2);
    }

    #[test]
    fn second_order_reduction_has_subproof() {
        let body = expr("{x^4-3*x^2+5*x}");
        let outcome = build(&body, &SymbolId::new("x"), 2).unwrap();
        assert!(matches!(outcome.step.detail, Some(StepDetail::SubProof(_))));
        assert_eq!(outcome.extra_steps.len(), 1);
    }
}
