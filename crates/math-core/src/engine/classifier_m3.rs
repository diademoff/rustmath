//! M3 classification precedence: limits, derivatives, and exact trigonometric evaluation.

use crate::ast::{Expr, FuncKind, MAX_DERIV_ORDER, Opts, SymbolId, Unsupported};

use super::classifier::{Classification, ProblemKind};

/// Returns the M3 classification, or `None` when the input is not M3.
///
/// # Errors
///
/// Returns [`Unsupported`] for out-of-scope M3 forms, an over-budget derivative
/// order, or an ambiguous differentiation variable.
pub(super) fn classify(input: &Expr, opts: &Opts) -> Result<Option<Classification>, Unsupported> {
    if opts.area_mode() {
        return Err(Unsupported::OutOfScope("calculus_pending_m3"));
    }
    if matches!(input, Expr::Limit { .. }) {
        return limit(input, opts);
    }
    if let Expr::Deriv { body, var, order } = input {
        if opts.deriv_order().is_some() {
            return Err(Unsupported::OutOfScope("conflicting_deriv_order"));
        }
        if opts.deriv_order().is_some() {
            return Err(Unsupported::OutOfScope("conflicting_deriv_order"));
        }
        if contains_calculus(body) {
            return Err(Unsupported::OutOfScope("calculus_pending_m3"));
        }
        let var = resolve_var(body, var.as_ref(), opts)?;
        check_order(*order)?;
        let problem = Expr::deriv(body.as_ref().clone(), Some(var.clone()), *order);
        return Ok(Some(derivative(problem, var, *order)));
    }
    if matches!(input, Expr::Integral { bounds: None, .. }) {
        return indefinite(input, opts);
    }
    if let Some(order) = opts.deriv_order() {
        if contains_calculus(input) {
            return Err(Unsupported::OutOfScope("conflicting_deriv_order"));
        }
        if matches!(input, Expr::Rel(_, _, _) | Expr::System(_)) {
            return Err(Unsupported::OutOfScope("calculus_pending_m3"));
        }
        check_order(order)?;
        let var = resolve_var(input, None, opts)?;
        let problem = Expr::deriv(input.clone(), Some(var.clone()), order);
        return Ok(Some(derivative(problem, var, order)));
    }
    if contains_calculus(input) {
        return Err(Unsupported::OutOfScope("calculus_pending_m3"));
    }
    if contains_transcendental(input) {
        return match input {
            Expr::Rel(_, _, _) => Err(Unsupported::OutOfScope("mixed_transcendental_equation")),
            Expr::System(_) => Err(Unsupported::OutOfScope("calculus_pending_m3")),
            _ => Ok(Some(Classification {
                problem: input.clone(),
                kind: ProblemKind::TrigExpr,
                target: None,
                target_vars: Vec::new(),
            })),
        };
    }
    Ok(None)
}

fn limit(input: &Expr, opts: &Opts) -> Result<Option<Classification>, Unsupported> {
    let Expr::Limit {
        body,
        var,
        point,
        dir,
    } = input
    else {
        return Ok(None);
    };
    if opts.deriv_order().is_some() {
        return Err(Unsupported::OutOfScope("conflicting_deriv_order"));
    }
    if contains_calculus(body) || contains_calculus(point) {
        return Err(Unsupported::OutOfScope("calculus_pending_m3"));
    }
    let var = resolve_var(body, var.as_ref(), opts)?;
    let flat = super::limits_helpers::flatten_powers(body);
    let problem = Expr::limit(
        crate::canon::canon(&flat)?,
        Some(var.clone()),
        crate::canon::canon(point)?,
        *dir,
    );
    Ok(Some(Classification {
        problem,
        kind: ProblemKind::Limit { var: var.clone() },
        target: Some(var),
        target_vars: Vec::new(),
    }))
}

fn derivative(problem: Expr, var: SymbolId, order: u8) -> Classification {
    Classification {
        problem,
        kind: ProblemKind::Derivative {
            var: var.clone(),
            order,
        },
        target: Some(var.clone()),
        target_vars: vec![var],
    }
}

fn indefinite(input: &Expr, opts: &Opts) -> Result<Option<Classification>, Unsupported> {
    let Expr::Integral {
        body,
        var,
        bounds: None,
    } = input
    else {
        return Ok(None);
    };
    if opts.deriv_order().is_some() {
        return Err(Unsupported::OutOfScope("conflicting_deriv_order"));
    }
    if contains_calculus(body) {
        return Err(Unsupported::OutOfScope("calculus_pending_m3"));
    }
    let var = resolve_var(body, var.as_ref(), opts)?;
    let problem = Expr::integral(body.as_ref().clone(), Some(var.clone()), None);
    Ok(Some(Classification {
        problem,
        kind: ProblemKind::IndefiniteIntegral { var: var.clone() },
        target: Some(var.clone()),
        target_vars: vec![var],
    }))
}

fn check_order(order: u8) -> Result<(), Unsupported> {
    if order > MAX_DERIV_ORDER {
        Err(Unsupported::OutOfScope("deriv_order_budget"))
    } else {
        Ok(())
    }
}

/// Resolves the differentiation variable per the M3 truth table.
fn resolve_var(
    body: &Expr,
    explicit: Option<&SymbolId>,
    opts: &Opts,
) -> Result<SymbolId, Unsupported> {
    if let Some(var) = explicit {
        return Ok(var.clone());
    }
    if let Some(var) = opts.target_var() {
        return Ok(var.clone());
    }
    let mut symbols = body.free_symbols();
    if symbols.len() == 1
        && let Some(var) = symbols.pop_first()
    {
        return Ok(var);
    }
    if symbols.is_empty() {
        return Ok(SymbolId::new("x"));
    }
    Err(Unsupported::NeedsAssumption {
        reason: "multiple_variables_specify_target",
        symbols: symbols.into_iter().collect(),
    })
}

fn contains_calculus(expr: &Expr) -> bool {
    match expr {
        Expr::Deriv { .. } | Expr::Limit { .. } | Expr::Integral { .. } | Expr::EvalBar { .. } => {
            true
        }
        Expr::Pow(base, exponent) => contains_calculus(base) || contains_calculus(exponent),
        Expr::Mul(items) | Expr::Add(items) | Expr::System(items) => {
            items.iter().any(contains_calculus)
        }
        Expr::Func(_, args) => args.iter().any(contains_calculus),
        Expr::Rel(_, left, right) => contains_calculus(left) || contains_calculus(right),
        _ => false,
    }
}

pub(super) fn contains_transcendental(expr: &Expr) -> bool {
    match expr {
        Expr::Func(kind, _) if is_transcendental(*kind) => true,
        Expr::Pow(base, exponent) => {
            contains_transcendental(base) || contains_transcendental(exponent)
        }
        Expr::Mul(items) | Expr::Add(items) | Expr::System(items) => {
            items.iter().any(contains_transcendental)
        }
        Expr::Func(_, args) => args.iter().any(contains_transcendental),
        Expr::Rel(_, left, right) => {
            contains_transcendental(left) || contains_transcendental(right)
        }
        _ => false,
    }
}

fn is_transcendental(kind: FuncKind) -> bool {
    matches!(
        kind,
        FuncKind::Sin
            | FuncKind::Cos
            | FuncKind::Tan
            | FuncKind::Cot
            | FuncKind::Sec
            | FuncKind::Csc
            | FuncKind::Asin
            | FuncKind::Acos
            | FuncKind::Atan
            | FuncKind::Acot
            | FuncKind::Asec
            | FuncKind::Acsc
            | FuncKind::Sinh
            | FuncKind::Cosh
            | FuncKind::Tanh
            | FuncKind::Coth
            | FuncKind::Sech
            | FuncKind::Csch
            | FuncKind::Asinh
            | FuncKind::Acosh
            | FuncKind::Atanh
            | FuncKind::Acoth
            | FuncKind::Asech
            | FuncKind::Acsch
            | FuncKind::Sign
    )
}
