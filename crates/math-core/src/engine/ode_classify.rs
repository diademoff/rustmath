//! ODE problem classification and exact linear-form helpers.

use std::collections::BTreeMap;

use crate::ast::{Expr, MAX_ODE_ORDER, MethodId, RelOp, SymbolId, Unsupported};
use crate::canon::canon;
use crate::canon::eval::{as_rat, rat_to_expr};
use crate::num::Rat;

use super::{ode_cauchy_euler, ode_higher, ode_integral, ode_order_reduce, ode_second};

/// A parsed ODE problem with its initial conditions.
#[derive(Clone, Debug)]
pub(super) struct OdeProblem {
    pub(super) equation: Expr,
    pub(super) conditions: Vec<Expr>,
    pub(super) dependent: SymbolId,
    pub(super) independent: SymbolId,
    pub(super) order: u8,
    pub(super) method: MethodId,
    pub(super) separated_integrals: Option<ode_integral::SeparatedIntegrals>,
}

/// Parses an ODE problem, rejecting out-of-scope orders and forms.
pub(super) fn analyze(problem: &Expr) -> Result<Option<OdeProblem>, Unsupported> {
    if !matches!(problem, Expr::Rel(RelOp::Eq, _, _) | Expr::System(_)) {
        return Ok(None);
    }
    let (equation, conditions) = problem_parts(problem)?;
    if has_nested_deriv(&equation) {
        return Err(Unsupported::OutOfScope("nested_derivative_notation"));
    }
    let (dependent, independent, order, separated_integrals) = match derivative_summary(&equation)?
    {
        Some((dep, indep, order)) => (dep, indep, order, None),
        None => match ode_integral::detect(&equation) {
            Some((dep, indep, sep)) => (dep, indep, 1, Some(sep)),
            None => return Ok(None),
        },
    };
    if order > MAX_ODE_ORDER {
        return Err(Unsupported::OutOfScope("ode_order_budget"));
    }
    for condition in &conditions {
        if !is_initial_condition(condition, &dependent) {
            return Err(Unsupported::OutOfScope("ode_systems_laplace_series: M5"));
        }
    }
    let method = match order {
        1 => MethodId::OdeFirstOrder,
        2..=4 => {
            let probe = OdeProblem {
                equation: equation.clone(),
                conditions: conditions.clone(),
                dependent: dependent.clone(),
                independent: independent.clone(),
                order,
                method: MethodId::OdeSecondOrder,
                separated_integrals: None,
            };
            let constant = ode_second::coefficients(&equation, &dependent, &independent).is_some()
                || ode_higher::constant_coefficients_with_forcing(&probe).is_some();
            let cauchy = order == 2 && ode_cauchy_euler::is_cauchy_euler(&probe);
            let reducible = ode_order_reduce::is_reducible(&probe);
            if !constant && !cauchy && !reducible {
                return Err(Unsupported::OutOfScope("ode_variable_coefficients: M5"));
            }
            MethodId::OdeSecondOrder
        }
        _ => return Ok(None),
    };
    Ok(Some(OdeProblem {
        equation,
        conditions,
        dependent,
        independent,
        order,
        method,
        separated_integrals,
    }))
}

fn problem_parts(problem: &Expr) -> Result<(Expr, Vec<Expr>), Unsupported> {
    match problem {
        Expr::Rel(RelOp::Eq, _, _) => Ok((problem.clone(), Vec::new())),
        Expr::System(items) => {
            let mut iter = items.iter();
            let Some(equation) = iter.next() else {
                return Ok((problem.clone(), Vec::new()));
            };
            let conditions = iter.cloned().collect::<Vec<_>>();
            Ok((equation.clone(), conditions))
        }
        other => Ok((other.clone(), Vec::new())),
    }
}

fn is_initial_condition(condition: &Expr, dependent: &SymbolId) -> bool {
    let Expr::Rel(RelOp::Eq, left, right) = condition else {
        return false;
    };
    let call = |side: &Expr| matches!(side, Expr::FuncCall { name, .. } if name == dependent);
    call(left) != call(right)
        && [left.as_ref(), right.as_ref()]
            .iter()
            .any(|side| matches!(side, Expr::FuncCall { name, order, args } if name == dependent && *order <= MAX_ODE_ORDER && args.len() == 1))
}

fn derivative_summary(equation: &Expr) -> Result<Option<(SymbolId, SymbolId, u8)>, Unsupported> {
    let mut found: BTreeMap<SymbolId, (Option<SymbolId>, u8)> = BTreeMap::new();
    collect_derivatives(equation, &mut found);
    let mut iter = found.into_iter();
    let Some((dependent, (var, order))) = iter.next() else {
        return Ok(None);
    };
    if iter.next().is_some() {
        return Err(Unsupported::OutOfScope("ode_systems_laplace_series: M5"));
    }
    let independent = var
        .or_else(|| {
            let mut symbols = equation.free_symbols();
            symbols.remove(&dependent);
            (symbols.len() == 1).then(|| symbols.pop_first()).flatten()
        })
        .unwrap_or_else(|| {
            if dependent.as_str() == "x" {
                SymbolId::new("t")
            } else {
                SymbolId::new("x")
            }
        });
    Ok(Some((dependent, independent, order)))
}

fn has_nested_deriv(expr: &Expr) -> bool {
    match expr {
        Expr::Deriv { body, .. } => contains_deriv(body),
        other => other.any_child(has_nested_deriv),
    }
}

fn contains_deriv(expr: &Expr) -> bool {
    matches!(expr, Expr::Deriv { .. }) || expr.any_child(contains_deriv)
}

fn collect_derivatives(expr: &Expr, found: &mut BTreeMap<SymbolId, (Option<SymbolId>, u8)>) {
    match expr {
        Expr::Deriv { body, var, order } => {
            if let Expr::Symbol(name) = body.as_ref() {
                let entry = found.entry(name.clone()).or_insert((var.clone(), *order));
                entry.1 = entry.1.max(*order);
                if entry.0.is_none() {
                    entry.0 = var.clone();
                }
            }
            collect_derivatives(body, found);
        }
        Expr::Pow(base, exponent) => {
            collect_derivatives(base, found);
            collect_derivatives(exponent, found);
        }
        Expr::Mul(items) | Expr::Add(items) | Expr::System(items) => {
            for item in items {
                collect_derivatives(item, found);
            }
        }
        Expr::Func(_, args) | Expr::FuncCall { args, .. } => {
            for arg in args {
                collect_derivatives(arg, found);
            }
        }
        Expr::Rel(_, left, right) => {
            collect_derivatives(left, found);
            collect_derivatives(right, found);
        }
        _ => {}
    }
}

/// Returns `a * y^(order) + b = 0` coefficients after moving all terms left.
pub(super) fn derivative_form(
    equation: &Expr,
    dependent: &SymbolId,
    independent: &SymbolId,
    order: u8,
) -> Option<(Expr, Expr)> {
    let (a, b) = linear_form(equation, dependent, independent, order)?;
    (!is_zero(&a)).then_some((a, b))
}

/// Returns `a * y^(order) + b = 0` even when `a` is zero.
pub(super) fn linear_form(
    equation: &Expr,
    dependent: &SymbolId,
    independent: &SymbolId,
    order: u8,
) -> Option<(Expr, Expr)> {
    let marker = Expr::Symbol(SymbolId::new("#ode_marker"));
    let replaced = replace_derivative(equation, dependent, independent, order, &marker);
    let residual = residual(&replaced);
    split_linear(&residual, &marker)
}

fn replace_derivative(
    expr: &Expr,
    dependent: &SymbolId,
    independent: &SymbolId,
    order: u8,
    marker: &Expr,
) -> Expr {
    match expr {
        Expr::Deriv {
            body,
            var,
            order: current,
        } if *current == order
            && matches!(body.as_ref(), Expr::Symbol(name) if name == dependent)
            && var.as_ref().is_none_or(|name| name == independent) =>
        {
            marker.clone()
        }
        Expr::Pow(base, exponent) => Expr::pow(
            replace_derivative(base, dependent, independent, order, marker),
            replace_derivative(exponent, dependent, independent, order, marker),
        ),
        Expr::Mul(items) => Expr::mul(
            items
                .iter()
                .map(|item| replace_derivative(item, dependent, independent, order, marker))
                .collect(),
        ),
        Expr::Add(items) => Expr::add(
            items
                .iter()
                .map(|item| replace_derivative(item, dependent, independent, order, marker))
                .collect(),
        ),
        Expr::Func(kind, args) => Expr::func(
            *kind,
            args.iter()
                .map(|arg| replace_derivative(arg, dependent, independent, order, marker))
                .collect(),
        ),
        Expr::Rel(op, left, right) => Expr::rel(
            *op,
            replace_derivative(left, dependent, independent, order, marker),
            replace_derivative(right, dependent, independent, order, marker),
        ),
        other => other.clone(),
    }
}

/// Flattens an equation into `lhs - rhs`.
pub(super) fn residual(expr: &Expr) -> Expr {
    match expr {
        Expr::Rel(RelOp::Eq, left, right) if is_zero(right) && has_ln_mul(left) => {
            left.as_ref().clone()
        }
        Expr::Rel(RelOp::Eq, left, right) => Expr::add(vec![
            left.as_ref().clone(),
            Expr::mul(vec![Expr::int(-1), right.as_ref().clone()]),
        ]),
        other => other.clone(),
    }
}

fn has_ln_mul(expr: &Expr) -> bool {
    matches!(expr, Expr::Func(crate::ast::FuncKind::Ln, args) if matches!(args.first(), Some(Expr::Mul(_))))
        || expr.any_child(has_ln_mul)
}

/// Splits `expr = a * marker + b` with `a` and `b` marker-free.
pub(super) fn split_linear(expr: &Expr, marker: &Expr) -> Option<(Expr, Expr)> {
    if expr == marker {
        return Some((Expr::int(1), Expr::int(0)));
    }
    match expr {
        Expr::Add(items) => {
            let mut a = Expr::int(0);
            let mut b = Expr::int(0);
            for item in items {
                let (left, right) = split_linear(item, marker)?;
                a = if is_zero(&a) && has_ln_mul(&left) {
                    left
                } else if is_zero(&left) && has_ln_mul(&a) {
                    a
                } else {
                    canon_or(Expr::add(vec![a, left]))
                };
                b = if is_zero(&b) && has_ln_mul(&right) {
                    right
                } else if is_zero(&right) && has_ln_mul(&b) {
                    b
                } else {
                    canon_or(Expr::add(vec![b, right]))
                };
            }
            Some((a, b))
        }
        Expr::Mul(items) => {
            let mut found = None;
            let mut constant = Vec::new();
            for item in items {
                if contains_expr(item, marker) {
                    if found.is_some() {
                        return None;
                    }
                    found = Some(item);
                } else {
                    constant.push(item.clone());
                }
            }
            let Some(factor) = found else {
                return Some((Expr::int(0), expr.clone()));
            };
            let (a, b) = split_linear(factor, marker)?;
            let constant = canon_or(Expr::mul(constant));
            Some((
                canon_or(Expr::mul(vec![a, constant.clone()])),
                canon_or(Expr::mul(vec![b, constant])),
            ))
        }
        Expr::Pow(base, exponent) if exponent.as_ref() == &Expr::int(1) => {
            split_linear(base, marker)
        }
        other if contains_expr(other, marker) => None,
        other => Some((Expr::int(0), other.clone())),
    }
}

pub(super) fn is_zero(expr: &Expr) -> bool {
    matches!(expr, Expr::Int(value) if value.is_zero())
        || matches!(expr, Expr::Rat(value) if value.is_zero())
}

fn canon_or(expr: Expr) -> Expr {
    canon(&expr).unwrap_or(expr)
}

fn contains_expr(expr: &Expr, target: &Expr) -> bool {
    expr == target || expr.any_child(|child| contains_expr(child, target))
}

/// Replaces every exact occurrence of `target` with `replacement`.
pub(super) fn replace(expr: &Expr, target: &Expr, replacement: &Expr) -> Expr {
    if expr == target {
        return replacement.clone();
    }
    match expr {
        Expr::Pow(base, exponent) => Expr::pow(
            replace(base, target, replacement),
            replace(exponent, target, replacement),
        ),
        Expr::Mul(items) => Expr::mul(
            items
                .iter()
                .map(|item| replace(item, target, replacement))
                .collect(),
        ),
        Expr::Add(items) => Expr::add(
            items
                .iter()
                .map(|item| replace(item, target, replacement))
                .collect(),
        ),
        Expr::Func(kind, args) => Expr::func(
            *kind,
            args.iter()
                .map(|arg| replace(arg, target, replacement))
                .collect(),
        ),
        Expr::Rel(op, left, right) => Expr::rel(
            *op,
            replace(left, target, replacement),
            replace(right, target, replacement),
        ),
        Expr::System(items) => Expr::system(
            items
                .iter()
                .map(|item| replace(item, target, replacement))
                .collect(),
        ),
        other => other.clone(),
    }
}

/// Replaces one symbol with an expression.
pub(super) fn substitute(expr: &Expr, symbol: &SymbolId, value: &Expr) -> Expr {
    replace(expr, &Expr::Symbol(symbol.clone()), value)
}

pub(super) fn contains_symbol(expr: &Expr, symbol: &SymbolId) -> bool {
    expr.free_symbols().contains(symbol)
}

pub(super) fn rat(expr: &Expr) -> Option<Rat> {
    as_rat(expr).or_else(|| crate::canon::canon(expr).ok().and_then(|c| as_rat(&c)))
}

pub(super) fn number(value: &Rat) -> Expr {
    rat_to_expr(value)
}
