//! Gradient vector of a multivariable expression.

use crate::ast::{
    Answer, CalcKind, CalcLine, Confidence, Expr, FuncKind, Obligation, Step, StepDetail, SymbolId,
    Unsupported,
};
use crate::canon::canon;

use super::deriv_rules;
use super::kernels::{KernelOutcome, KernelStep};

/// Builds the column gradient `[df/dx, df/dy, ...]` of `grad(f, x, y, ...)`.
pub(crate) fn build(current: &Expr) -> Result<Option<KernelOutcome>, Unsupported> {
    let Expr::Func(FuncKind::Grad, args) = current else {
        return Ok(None);
    };
    let Some(function) = args.first() else {
        return Err(Unsupported::OutOfScope("gradient_arity"));
    };
    let mut vars = Vec::new();
    for arg in &args[1..] {
        let Expr::Symbol(name) = arg else {
            return Err(Unsupported::OutOfScope("gradient_requires_variables"));
        };
        vars.push(name.clone());
    }
    if vars.is_empty() {
        return Err(Unsupported::OutOfScope("gradient_arity"));
    }
    let mut rows = Vec::with_capacity(vars.len());
    let mut lines = Vec::with_capacity(vars.len());
    for var in &vars {
        let partial = canon(&deriv_rules::differentiate(function, var)?.0)?;
        lines.push(partial_line(function, var, &partial));
        rows.push(vec![partial]);
    }
    let matrix = Expr::matrix(rows);
    let step = KernelStep {
        after: matrix.clone(),
        obligation: Obligation::GradientCheck,
        args: Vec::new(),
        kind: Step::default_kind_for(&Obligation::GradientCheck),
        rule: None,
        detail: Some(StepDetail::Calculations(lines)),
        substeps: Vec::new(),
    };
    Ok(Some(KernelOutcome {
        step,
        answer: Some(Answer::Expr(matrix)),
        guards: Vec::new(),
        extra_steps: Vec::new(),
    }))
}

fn partial_line(function: &Expr, var: &SymbolId, partial: &Expr) -> CalcLine {
    CalcLine {
        kind: CalcKind::Deriv,
        lhs: None,
        var: Some(var.clone()),
        formula: Some(Expr::deriv(function.clone(), Some(var.clone()), 1)),
        chain: vec![partial.clone()],
        confidence: Confidence::Proved,
    }
}
