//! Standalone Taylor and Maclaurin polynomial expansion.

use crate::ast::{
    Answer, CalcKind, CalcLine, Confidence, Expr, FuncKind, Obligation, Step, StepDetail, SymbolId,
    Unsupported,
};
use crate::canon::canon;
use crate::canon::eval::as_rat;
use crate::num::Rat;

use super::kernels::{KernelOutcome, KernelStep};
use super::taylor::{MAX_TAYLOR_ORDER, series_at};

/// Expands `taylor(f, x, x0, n)` into its exact Taylor polynomial.
pub(crate) fn build(current: &Expr) -> Result<KernelOutcome, Unsupported> {
    let Expr::Func(FuncKind::Taylor, args) = current else {
        return Err(Unsupported::OutOfScope("taylor_requires_function"));
    };
    let [function, Expr::Symbol(var), point, Expr::Int(order)] = args.as_slice() else {
        return Err(Unsupported::OutOfScope(
            "taylor_requires_function_variable_order",
        ));
    };
    let order = usize::try_from(
        order
            .to_i64()
            .filter(|value| *value >= 0)
            .ok_or(Unsupported::OutOfScope("taylor_order_budget"))?,
    )
    .map_err(|_| Unsupported::OutOfScope("taylor_order_budget"))?;
    if order > MAX_TAYLOR_ORDER {
        return Err(Unsupported::OutOfScope("taylor_order_budget"));
    }
    let center_expr = canon(point)?;
    let center =
        as_rat(&center_expr).ok_or(Unsupported::OutOfScope("taylor_center_not_constant"))?;
    let coefficients = series_at(function, var, &center, order)
        .ok_or(Unsupported::OutOfScope("taylor_expansion_not_supported"))?;
    let polynomial = polynomial(var, &center, &coefficients)?;
    let step = KernelStep {
        after: polynomial.clone(),
        obligation: Obligation::TaylorCheck,
        args: Vec::new(),
        kind: Step::default_kind_for(&Obligation::TaylorCheck),
        rule: None,
        detail: Some(StepDetail::Calculations(coefficient_table(
            function,
            var,
            &coefficients,
        ))),
        substeps: Vec::new(),
    };
    Ok(KernelOutcome {
        step,
        answer: Some(Answer::Expr(polynomial)),
        guards: Vec::new(),
        extra_steps: Vec::new(),
    })
}

fn polynomial(var: &SymbolId, center: &Rat, coefficients: &[Expr]) -> Result<Expr, Unsupported> {
    let shift = Expr::add(vec![
        Expr::sym(var.as_str()),
        Expr::mul(vec![Expr::int(-1), rat_expr(center)]),
    ]);
    let mut terms = Vec::with_capacity(coefficients.len());
    for (index, coefficient) in coefficients.iter().enumerate() {
        let term = if index == 0 {
            coefficient.clone()
        } else {
            Expr::mul(vec![
                coefficient.clone(),
                Expr::pow(
                    shift.clone(),
                    Expr::int(
                        i64::try_from(index)
                            .map_err(|_| Unsupported::OutOfScope("taylor_order_budget"))?,
                    ),
                ),
            ])
        };
        terms.push(term);
    }
    canon(&Expr::add(terms))
}

fn coefficient_table(function: &Expr, var: &SymbolId, coefficients: &[Expr]) -> Vec<CalcLine> {
    coefficients
        .iter()
        .enumerate()
        .map(|(index, coefficient)| {
            let formula = if index == 0 {
                function.clone()
            } else {
                Expr::deriv(
                    function.clone(),
                    Some(var.clone()),
                    u8::try_from(index).unwrap_or(u8::MAX),
                )
            };
            CalcLine {
                kind: CalcKind::ExprChain,
                lhs: None,
                var: Some(var.clone()),
                formula: Some(formula),
                chain: vec![coefficient.clone()],
                confidence: Confidence::Proved,
            }
        })
        .collect()
}

fn rat_expr(value: &Rat) -> Expr {
    if value.is_integer() {
        Expr::Int(value.numer())
    } else {
        Expr::Rat(value.clone())
    }
}
