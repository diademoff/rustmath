//! Textbook multi-step differentiation for `DerivStandard` and `DerivHigherOrder`.

use crate::ast::{
    Answer, Confidence, Constraint, Domain, Expr, MethodId, Obligation, RuleId, Step, StepDetail,
    SubProof, SubProofRole, SymbolId, Unsupported,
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
    let shape = deriv_rule_shape(body, var).unwrap_or_else(|| final_after.clone());
    let final_step = kernel_step(
        final_after.clone(),
        Obligation::DerivativeCheck,
        vec![shape],
        log_differentiation_detail(body, var),
    );
    let expanded = expansion(body, var);
    if let Some(value) = &expanded {
        super::deriv::structural_guards(value, &mut guards);
    }
    let steps = match expanded {
        Some(value) if !same_visible(&value, &final_after) => {
            vec![
                kernel_step(value, Obligation::DerivStep, Vec::new(), None),
                final_step,
            ]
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
        if level > 1 {
            // Keep raw derivative AST between orders so repeated verifier checks stay within term/node budgets.
            let chain = first_order(&prev_raw, var, false)?;
            guards.extend(chain.guards.iter().cloned());
            let raw_next = chain.final_after;
            intermediates.push(canon(&raw_next)?);
            let detail = StepDetail::SubProof(Box::new(super::steps_m3_calc::derivative_subproof(
                &prev_raw,
                var,
                &chain.steps,
                &chain.guards,
                &raw_next,
            )));
            let after = Expr::deriv(raw_next.clone(), Some(var.clone()), level - 1);
            steps.push(kernel_step(
                after,
                Obligation::DerivStep,
                Vec::new(),
                Some(detail),
            ));
            prev_raw = raw_next;
        } else {
            let chain = first_order(&prev_raw, var, true)?;
            guards.extend(chain.guards);
            answer = chain.final_after;
            steps.push(kernel_step(
                answer.clone(),
                Obligation::DerivativeCheck,
                intermediates.clone(),
                None,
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
    let problem = deriv_of(&logarithmic, var);
    let (raw, _) = deriv_rules::differentiate(&logarithmic, var).ok()?;
    let expanded = canon(&raw).ok()?;
    let step = Step {
        rule: RuleId::new("deriv_product_quotient_chain"),
        before: problem.clone(),
        after: expanded.clone(),
        obligation: Obligation::DerivativeCheck,
        confidence: Confidence::Proved,
        args: Vec::new(),
        kind: Step::default_kind_for(&Obligation::DerivativeCheck),
        detail: None,
        substeps: Vec::new(),
    };
    Some(StepDetail::SubProof(Box::new(SubProof {
        role: SubProofRole::HigherOrderDeriv,
        problem,
        method: MethodId::DerivStandard,
        target_vars: vec![var.clone()],
        domain: Domain::real(),
        steps: vec![step],
        answer: Answer::Expr(expanded),
        confidence: Confidence::Proved,
    })))
}

fn expansion(expr: &Expr, var: &SymbolId) -> Option<Expr> {
    match expr {
        Expr::Add(items) if items.len() >= 2 => Some(Expr::add(
            items.iter().map(|item| deriv_of(item, var)).collect(),
        )),
        Expr::Mul(items) => mul_expansion(items, var),
        Expr::Pow(base, exponent) => pow_expansion(base, exponent, var),
        Expr::Func(kind, args) => func_expansion(*kind, args, var),
        _ => None,
    }
}

fn mul_expansion(items: &[Expr], var: &SymbolId) -> Option<Expr> {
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
        Some(index) => quotient_expansion(items, var, index),
        None => product_expansion(items, var, dependent),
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
        assert_eq!(outcome.extra_steps.len(), 1);
    }

    #[test]
    fn second_order_reduction_has_subproof() {
        let body = expr("{x^4-3*x^2+5*x}");
        let outcome = build(&body, &SymbolId::new("x"), 2).unwrap();
        assert!(matches!(outcome.step.detail, Some(StepDetail::SubProof(_))));
        assert_eq!(outcome.extra_steps.len(), 1);
    }
}
