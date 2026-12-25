//! Implicit differentiation of one relation `F(x, y) = G(x, y)` (order 1 or 2).

use crate::ast::{
    Answer, CalcKind, CalcLine, Confidence, Constraint, Expr, Obligation, RelOp, Step, StepDetail,
    SymbolId, Unsupported,
};
use crate::canon::canon;

use super::deriv_rules;
use super::kernels::{KernelOutcome, KernelStep};

const IMPLICIT_PARAM_NAMES: &[&str] = &["a", "b", "c", "k", "m", "n", "p", "q", "r"];

/// Resolves the dependent variable for implicit differentiation wrt `var`.
/// Allows symbolic constant parameters (`a`, `b`, `c`, `k`, `m`, `n`, `p`, `q`, `r`)
/// when `"y"` is the unique non-parameter other symbol.
pub(crate) fn dependent_variable(expr: &Expr, var: &SymbolId) -> Result<SymbolId, Unsupported> {
    let mut others: Vec<SymbolId> = expr
        .free_symbols()
        .into_iter()
        .filter(|symbol| symbol != var)
        .collect();
    if others.len() == 1 {
        return Ok(others.remove(0));
    }
    let y_sym = SymbolId::new("y");
    if var != &y_sym
        && others.contains(&y_sym)
        && others
            .iter()
            .all(|s| s == &y_sym || IMPLICIT_PARAM_NAMES.contains(&s.as_str()))
    {
        return Ok(y_sym);
    }
    Err(Unsupported::OutOfScope(
        "implicit_single_dependent_variable",
    ))
}

/// Builds the implicit derivative `dy/dx` (order 1) or `d^2y/dx^2` (order 2) for `H = lhs - rhs`.
pub(crate) fn build(current: &Expr) -> Result<KernelOutcome, Unsupported> {
    let Expr::Deriv { body, var, order } = current else {
        return Err(Unsupported::OutOfScope("implicit_requires_derivative"));
    };
    if *order != 1 && *order != 2 {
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
    let (answer, detail) = if *order == 1 {
        let ans = canon(&Expr::mul(vec![
            Expr::int(-1),
            partial_x.clone(),
            Expr::pow(partial_y.clone(), Expr::int(-1)),
        ]))?;
        let det = StepDetail::Calculations(vec![
            partial_line(&residual, &var, &partial_x),
            partial_line(&residual, &dependent, &partial_y),
        ]);
        (ans, det)
    } else {
        build_second_order(&residual, &var, &dependent, &partial_x, &partial_y)?
    };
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

fn build_second_order(
    residual: &Expr,
    var: &SymbolId,
    dependent: &SymbolId,
    hx: &Expr,
    hy: &Expr,
) -> Result<(Expr, StepDetail), Unsupported> {
    let hxx = canon(&deriv_rules::differentiate(hx, var)?.0)?;
    let hxy = canon(&deriv_rules::differentiate(hx, dependent)?.0)?;
    let hyy = canon(&deriv_rules::differentiate(hy, dependent)?.0)?;
    let numer = canon(&Expr::add(vec![
        Expr::mul(vec![hxx.clone(), Expr::pow(hy.clone(), Expr::int(2))]),
        Expr::mul(vec![Expr::int(-2), hxy.clone(), hx.clone(), hy.clone()]),
        Expr::mul(vec![hyy.clone(), Expr::pow(hx.clone(), Expr::int(2))]),
    ]))?;
    let raw_ans = canon(&Expr::mul(vec![
        Expr::int(-1),
        numer,
        Expr::pow(hy.clone(), Expr::int(-3)),
    ]))?;
    let ans = super::multivar_rat::simplify(&raw_ans)
        .ok()
        .flatten()
        .map(|(e, _)| e)
        .unwrap_or(raw_ans);
    let det = StepDetail::Calculations(vec![
        partial_line(residual, var, hx),
        partial_line(residual, dependent, hy),
        partial_line(hx, var, &hxx),
        partial_line(hx, dependent, &hxy),
        partial_line(hy, dependent, &hyy),
    ]);
    Ok((ans, det))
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
