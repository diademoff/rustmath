//! ODE classification, dispatch, and shared exact-expression helpers.

use std::collections::BTreeMap;

use crate::ast::{
    Answer, Expr, MAX_ODE_ORDER, MethodId, Obligation, Opts, PhaseId, RelOp, SymbolId, Unsupported,
};
use crate::canon::canon;
use crate::canon::eval::{as_rat, rat_to_expr};
use crate::num::Rat;

use super::classifier::{Classification, ProblemKind};
use super::kernels::{KernelOutcome, outcome};
use super::{ode_first, ode_ivp, ode_second};

/// A parsed ODE problem with its initial conditions.
#[derive(Clone, Debug)]
pub(super) struct OdeProblem {
    pub(super) equation: Expr,
    pub(super) conditions: Vec<Expr>,
    pub(super) dependent: SymbolId,
    pub(super) independent: SymbolId,
    pub(super) order: u8,
    pub(super) method: MethodId,
}

fn is_ode_method(method: MethodId) -> bool {
    matches!(method, MethodId::OdeFirstOrder | MethodId::OdeSecondOrder)
}

/// Returns the ordered phases for the ODE methods.
pub(super) fn phases(method: MethodId) -> Option<&'static [PhaseId]> {
    is_ode_method(method).then_some(&[
        PhaseId::OdeSolveGeneral,
        PhaseId::OdeApplyIvp,
        PhaseId::VerifyAnswer,
    ])
}

/// Routes a detected ODE relation or system to its method.
pub(super) fn classify(input: &Expr, opts: &Opts) -> Option<Result<Classification, Unsupported>> {
    let problem = match analyze(input) {
        Ok(Some(problem)) => problem,
        Ok(None) => return None,
        Err(error) => return Some(Err(error)),
    };
    if opts.deriv_order().is_some() {
        return Some(Err(Unsupported::OutOfScope("ode_deriv_order_conflict")));
    }
    if opts.area_mode() {
        return Some(Err(Unsupported::OutOfScope("area_m4_conflict")));
    }
    if let Some(method) = opts.method()
        && method != problem.method
    {
        return Some(Err(Unsupported::OutOfScope("method_problem_mismatch")));
    }
    Some(Ok(Classification {
        problem: input.clone(),
        kind: ProblemKind::ComplexComb(problem.method),
        target_vars: Vec::new(),
        target: None,
    }))
}

/// Dispatches the ODE plan phases.
pub(super) fn phase(
    phase: PhaseId,
    method: MethodId,
    problem: &Expr,
) -> Result<Option<KernelOutcome>, Unsupported> {
    match phase {
        PhaseId::OdeSolveGeneral | PhaseId::OdeApplyIvp if is_ode_method(method) => {
            solve_kernel(problem)
        }
        _ => Ok(None),
    }
}

/// Dispatches the ODE YAML kernels by name.
pub(super) fn named_kernel(
    name: &str,
    problem: &Expr,
) -> Result<Option<KernelOutcome>, Unsupported> {
    if name.starts_with("ode_") {
        solve_kernel(problem)
    } else {
        Ok(None)
    }
}

fn solve_kernel(problem: &Expr) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some(parsed) = analyze(problem)? else {
        return Ok(None);
    };
    let general = match parsed.order {
        1 => ode_first::solve(&parsed)?,
        2 => ode_second::solve(&parsed)?,
        _ => None,
    };
    let Some(mut solution) = general else {
        return Ok(None);
    };
    if !parsed.conditions.is_empty() {
        let Some(particular) = ode_ivp::apply(&solution, &parsed) else {
            return Ok(None);
        };
        solution = particular;
    }
    let relation = solution.relation.clone();
    let obligation = Obligation::OdeCheck {
        form: solution.form,
    };
    Ok(Some(outcome(
        relation,
        obligation,
        Some(Answer::Ode(solution)),
        Vec::new(),
    )))
}

/// Parses an ODE problem, rejecting out-of-scope orders and forms.
pub(super) fn analyze(problem: &Expr) -> Result<Option<OdeProblem>, Unsupported> {
    if !matches!(problem, Expr::Rel(RelOp::Eq, _, _) | Expr::System(_)) {
        return Ok(None);
    }
    let (equation, conditions) = problem_parts(problem)?;
    let Some((dependent, independent, order)) = derivative_summary(&equation)? else {
        return Ok(None);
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
        2 => {
            if ode_second::coefficients(&equation, &dependent, &independent).is_none() {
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
        .unwrap_or_else(|| SymbolId::new("x"));
    Ok(Some((dependent, independent, order)))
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
        Expr::Rel(RelOp::Eq, left, right) => Expr::add(vec![
            left.as_ref().clone(),
            Expr::mul(vec![Expr::int(-1), right.as_ref().clone()]),
        ]),
        other => other.clone(),
    }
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
                a = canon_or(Expr::add(vec![a, left]));
                b = canon_or(Expr::add(vec![b, right]));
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

/// Splits `expr = k * symbol^n + rest` for a rational `n`.
/// Solves `expr = 0` for `symbol` when it is linear or a single power.
pub(super) fn solve_for_symbol(expr: &Expr, symbol: &SymbolId) -> Option<Expr> {
    let marker = Expr::Symbol(symbol.clone());
    if let Some((a, b)) = split_linear(expr, &marker)
        && !is_zero(&a)
        && !contains_symbol(&a, symbol)
        && let Some(value) = as_rat(&a)
    {
        if is_zero(&b) {
            return Some(Expr::int(0));
        }
        let numerator = Expr::mul(vec![Expr::int(-1), b]);
        let inverse = value.checked_recip().ok()?;
        return Some(Expr::mul(vec![rat_to_expr(&inverse), numerator]));
    }
    let items = match expr {
        Expr::Add(items) => items.as_slice(),
        other => std::slice::from_ref(other),
    };
    for (index, item) in items.iter().enumerate() {
        let Some((coefficient, power)) = ode_ivp::split_power(item, symbol) else {
            continue;
        };
        if power.is_zero() || is_zero(&coefficient) {
            continue;
        }
        let rest = Expr::add(
            items
                .iter()
                .enumerate()
                .filter(|(other, _)| *other != index)
                .map(|(_, value)| value.clone())
                .collect(),
        );
        let rhs = Expr::mul(vec![
            Expr::int(-1),
            Expr::pow(coefficient, Expr::int(-1)),
            rest,
        ]);
        return Some(Expr::pow(rhs, number(&power.checked_recip().ok()?)));
    }
    None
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

fn contains_expr(expr: &Expr, target: &Expr) -> bool {
    expr == target || expr.any_child(|child| contains_expr(child, target))
}

fn canon_or(expr: Expr) -> Expr {
    canon(&expr).unwrap_or(expr)
}

pub(super) fn is_zero(expr: &Expr) -> bool {
    matches!(expr, Expr::Int(value) if value.is_zero())
        || matches!(expr, Expr::Rat(value) if value.is_zero())
}

pub(super) fn rat(expr: &Expr) -> Option<Rat> {
    as_rat(expr)
}

pub(super) fn number(value: &Rat) -> Expr {
    rat_to_expr(value)
}
