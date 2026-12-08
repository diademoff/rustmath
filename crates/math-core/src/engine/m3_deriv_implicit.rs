//! Implicit differentiation of one relation `F(x, y) = G(x, y)`.

use crate::ast::{
    Answer, CalcKind, CalcLine, Confidence, Constraint, Expr, Obligation, RelOp, Step, StepDetail,
    SymbolId, Unsupported,
};
use crate::canon::canon;

use super::deriv_rules;
use super::kernels::{KernelOutcome, KernelStep};

/// Builds the implicit derivative `dy/dx = -H_x / H_y` for `H = lhs - rhs`.
pub(crate) fn build(current: &Expr) -> Result<KernelOutcome, Unsupported> {
    let Expr::Deriv { body, var, order } = current else {
        return Err(Unsupported::OutOfScope("implicit_requires_derivative"));
    };
    if *order != 1 {
        return Err(Unsupported::OutOfScope("implicit_first_order_only"));
    }
    let var = var
        .clone()
        .ok_or(Unsupported::OutOfScope("implicit_requires_variable"))?;
    let Expr::Rel(RelOp::Eq, lhs, rhs) = body.as_ref() else {
        return Err(Unsupported::OutOfScope("implicit_requires_equation"));
    };
    let residual = canon(&Expr::add(vec![
        lhs.as_ref().clone(),
        Expr::mul(vec![Expr::int(-1), rhs.as_ref().clone()]),
    ]))?;
    let dependent = dependent_variable(&residual, &var)?;
    let partial_x = canon(&deriv_rules::differentiate(&residual, &var)?.0)?;
    let partial_y = canon(&deriv_rules::differentiate(&residual, &dependent)?.0)?;
    if is_zero(&partial_y) {
        return Err(Unsupported::OutOfScope("implicit_derivative_singular"));
    }
    let answer = canon(&Expr::mul(vec![
        Expr::int(-1),
        partial_x.clone(),
        Expr::pow(partial_y.clone(), Expr::int(-1)),
    ]))?;
    let detail = StepDetail::Calculations(vec![
        partial_line(&residual, &var, &partial_x),
        partial_line(&residual, &dependent, &partial_y),
    ]);
    let step = KernelStep {
        after: answer.clone(),
        obligation: Obligation::ImplicitDerivCheck,
        args: Vec::new(),
        kind: Step::default_kind_for(&Obligation::ImplicitDerivCheck),
        rule: None,
        detail: Some(detail),
        substeps: Vec::new(),
    };
    let guards = if partial_y.free_symbols().is_empty() {
        Vec::new()
    } else {
        vec![Constraint::non_zero(partial_y)]
    };
    Ok(KernelOutcome {
        step,
        answer: Some(Answer::Expr(answer)),
        guards,
        extra_steps: Vec::new(),
    })
}

fn dependent_variable(residual: &Expr, var: &SymbolId) -> Result<SymbolId, Unsupported> {
    let mut others: Vec<SymbolId> = residual
        .free_symbols()
        .into_iter()
        .filter(|symbol| symbol != var)
        .collect();
    if others.len() != 1 {
        return Err(Unsupported::OutOfScope(
            "implicit_single_dependent_variable",
        ));
    }
    Ok(others.remove(0))
}

fn partial_line(residual: &Expr, var: &SymbolId, partial: &Expr) -> CalcLine {
    CalcLine {
        kind: CalcKind::Deriv,
        lhs: None,
        var: Some(var.clone()),
        formula: Some(Expr::deriv(residual.clone(), Some(var.clone()), 1)),
        chain: vec![partial.clone()],
        confidence: Confidence::Proved,
    }
}

fn is_zero(expr: &Expr) -> bool {
    matches!(expr, Expr::Int(value) if value.is_zero())
        || matches!(expr, Expr::Rat(value) if value.is_zero())
}
