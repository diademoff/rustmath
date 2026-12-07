//! Trigonometric evaluation and symbolic differentiation kernels.

use std::collections::BTreeSet;

use crate::ast::{
    Answer, Constraint, Expr, FuncKind, MAX_EXPR_NODES, Obligation, Step, SymbolId, Unsupported,
};
use crate::canon::canon;

use super::classifier_m3::contains_transcendental;
use super::deriv_rules;
use super::kernels::{KernelOutcome, KernelStep};

/// Evaluates an exact closed trigonometric expression through `canon`.
///
/// Rejects singular poles (`trig_singular_point`) and unreduced symbolic or
/// off-grid expressions (`trig_not_exact`) so no-op steps are never emitted.
pub(crate) fn trig_evaluate(
    current: &Expr,
    _problem: &Expr,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let after = canon(current)?;
    if contains_singular(&after)? {
        return Err(Unsupported::OutOfScope("trig_singular_point"));
    }
    if !after.free_symbols().is_empty() || (after == *current && contains_transcendental(&after)) {
        return Err(Unsupported::OutOfScope("trig_not_exact"));
    }
    let answer = Answer::Expr(after.clone());
    Ok(Some(super::kernels::outcome(
        after,
        Obligation::ExprIdentity,
        Some(answer),
        vec![current.clone()],
    )))
}

fn contains_singular(expr: &Expr) -> Result<bool, Unsupported> {
    match expr {
        Expr::Func(kind, args) if args.len() == 1 => {
            Ok(is_pole(*kind, &args[0])? || contains_singular(&args[0])?)
        }
        Expr::Func(_, args) => any_singular(args),
        Expr::Pow(base, exponent) => Ok(contains_singular(base)? || contains_singular(exponent)?),
        Expr::Mul(items) | Expr::Add(items) | Expr::System(items) => any_singular(items),
        Expr::Rel(_, left, right) => Ok(contains_singular(left)? || contains_singular(right)?),
        _ => Ok(false),
    }
}

fn any_singular(items: &[Expr]) -> Result<bool, Unsupported> {
    for item in items {
        if contains_singular(item)? {
            return Ok(true);
        }
    }
    Ok(false)
}

fn is_pole(kind: FuncKind, argument: &Expr) -> Result<bool, Unsupported> {
    let probe = match kind {
        FuncKind::Tan | FuncKind::Sec => Expr::func(FuncKind::Cos, vec![argument.clone()]),
        FuncKind::Cot | FuncKind::Csc => Expr::func(FuncKind::Sin, vec![argument.clone()]),
        FuncKind::Coth | FuncKind::Csch => Expr::func(FuncKind::Sinh, vec![argument.clone()]),
        _ => return Ok(false),
    };
    let value = canon(&probe)?;
    Ok(matches!(value, Expr::Int(ref n) if n.is_zero())
        || matches!(value, Expr::Rat(ref n) if n.is_zero()))
}

/// Computes the canonical exact derivative recorded in `current = Deriv { body, var, order }`.
pub(crate) fn differentiate(
    rule_id: &str,
    current: &Expr,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Expr::Deriv { body, var, order } = current else {
        return Ok(None);
    };
    let Some(var) = var else {
        return Ok(None);
    };
    if rule_id == "deriv_higher_order" && *order <= 1 {
        return Ok(None);
    }
    if rule_id == "deriv_basic" && needs_composite_rule(body, var) {
        return Ok(None);
    }
    let mut value = body.as_ref().clone();
    let mut guards = BTreeSet::new();
    let mut intermediates = Vec::new();
    for _ in 0..*order {
        let (next, step_guards) = deriv_rules::differentiate(&value, var)?;
        if next.node_count() > MAX_EXPR_NODES {
            return Err(Unsupported::OutOfScope("expr_node_budget_exceeded"));
        }
        guards.extend(step_guards);
        value = next;
        if *order > 1 {
            intermediates.push(canon(&value)?);
        }
    }
    let after = canon(&value)?;
    if *order > 1 {
        intermediates.pop();
    }
    if *order <= 1
        && let Some(shape) = super::steps_m3_calc::deriv_rule_shape(body, var)
    {
        super::steps_m3::push_unique(&mut intermediates, shape, &after);
    }
    let answer = Answer::Expr(after.clone());
    Ok(Some(KernelOutcome {
        step: KernelStep {
            after,
            obligation: Obligation::DerivativeCheck,
            args: intermediates,
            kind: Step::default_kind_for(&Obligation::DerivativeCheck),
            rule: None,
            detail: None,
            substeps: Vec::new(),
        },
        answer: Some(answer),
        guards: guards.into_iter().map(Constraint::non_zero).collect(),
        extra_steps: Vec::new(),
    }))
}

/// True when `body` requires product, quotient, or chain rule rather than basic rules.
fn needs_composite_rule(expr: &Expr, var: &SymbolId) -> bool {
    match expr {
        Expr::Add(items) => items.iter().any(|item| needs_composite_rule(item, var)),
        Expr::Mul(items) => {
            let var_factors = items
                .iter()
                .filter(|item| item.free_symbols().contains(var))
                .count();
            var_factors >= 2 || items.iter().any(|item| needs_composite_rule(item, var))
        }
        Expr::Pow(base, exponent) => {
            exponent.free_symbols().contains(var)
                || (base.free_symbols().contains(var)
                    && !matches!(base.as_ref(), Expr::Symbol(s) if s == var))
        }
        Expr::Func(_, args) => args.iter().any(|arg| {
            arg.free_symbols().contains(var) && !matches!(arg, Expr::Symbol(s) if s == var)
        }),
        _ => false,
    }
}
