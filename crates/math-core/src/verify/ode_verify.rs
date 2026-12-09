//! Independent M4 ODE certificates: explicit, implicit, and particular forms
//! plus singular solutions and completeness licensing.

use crate::ast::{
    Answer, Confidence, Expr, OdeForm, OdeSolution, RelOp, Step, SymbolId, VerifyFailure,
};

use super::domain_check::substitute_expr;
use super::m4_support::{gate, is_zero, same};
use super::obligations::VerificationContext;
use super::ode_completeness::{check_completeness, refers_to};
use super::{diff, eval, trig_equiv};

type Check = Result<Confidence, VerifyFailure>;

/// Entry point for the `OdeCheck { form }` obligation.
pub(super) fn check_ode(ctx: &VerificationContext<'_>, step: &Step, form: OdeForm) -> Check {
    gate(ode(ctx, step, form), step)
}

fn ode(ctx: &VerificationContext<'_>, step: &Step, form: OdeForm) -> Check {
    let solution = match ctx.answer {
        Some(Answer::Ode(value)) => value,
        _ => return Err(VerifyFailure::OdeMismatch),
    };
    if solution.form != form {
        return Err(VerifyFailure::OdeMismatch);
    }
    let (raw_equation, conditions) = problem_parts(ctx.original_problem)?;
    let dependent = solution.dependent_var.clone();
    let independent = solution.independent_var.clone();
    let equation = effective_ode_equation(&raw_equation, &dependent, &independent)?;
    let mut confidence = Confidence::Proved;
    match form {
        OdeForm::Explicit => {
            confidence = check_explicit(&equation, None, solution, &dependent, &independent)?;
        }
        OdeForm::Particular => {
            confidence = check_explicit(
                &equation,
                Some(&conditions),
                solution,
                &dependent,
                &independent,
            )?;
        }
        OdeForm::Implicit => check_implicit(&equation, solution, &dependent, &independent)?,
    }
    check_singular(&equation, solution, &dependent, &independent)?;
    check_completeness(&equation, solution, &dependent, &independent)?;
    if !super::chain_equiv::chain_equiv(&step.after, &solution.relation) {
        return Err(VerifyFailure::OdeMismatch);
    }
    Ok(confidence)
}

fn problem_parts(problem: &Expr) -> Result<(Expr, Vec<Expr>), VerifyFailure> {
    match problem {
        Expr::Rel(RelOp::Eq, _, _) => Ok((problem.clone(), Vec::new())),
        Expr::System(items) => {
            let mut iter = items.iter();
            let equation = iter.next().ok_or(VerifyFailure::OdeMismatch)?;
            if !matches!(equation, Expr::Rel(RelOp::Eq, _, _)) {
                return Err(VerifyFailure::OdeMismatch);
            }
            Ok((equation.clone(), iter.cloned().collect()))
        }
        _ => Err(VerifyFailure::OdeMismatch),
    }
}

/// Differentiates an integral-form ODE `∫ h(y) dy = ∫ f(x) dx` once via FTC.
fn effective_ode_equation(
    equation: &Expr,
    dependent: &SymbolId,
    independent: &SymbolId,
) -> Result<Expr, VerifyFailure> {
    if !contains_integral(equation) {
        return Ok(equation.clone());
    }
    let diffed =
        super::ode_step_support::total_diff(&relation_residual(equation), dependent, independent)
            .ok_or(VerifyFailure::OdeMismatch)?;
    if is_zero(&diffed) {
        return Err(VerifyFailure::OdeMismatch);
    }
    Ok(Expr::rel(RelOp::Eq, diffed, Expr::int(0)))
}

fn contains_integral(expr: &Expr) -> bool {
    matches!(expr, Expr::Integral { .. }) || expr.any_child(contains_integral)
}

fn relation_value(relation: &Expr, dependent: &SymbolId) -> Result<Expr, VerifyFailure> {
    match relation {
        Expr::Rel(RelOp::Eq, left, right) => {
            if relation_side(left, dependent) {
                Ok(right.as_ref().clone())
            } else if relation_side(right, dependent) {
                Ok(left.as_ref().clone())
            } else {
                Err(VerifyFailure::OdeMismatch)
            }
        }
        other => Ok(other.clone()),
    }
}

fn relation_side(side: &Expr, dependent: &SymbolId) -> bool {
    match side {
        Expr::Symbol(name) => name == dependent,
        Expr::FuncCall { name, .. } => name == dependent,
        _ => false,
    }
}

fn check_explicit(
    equation: &Expr,
    conditions: Option<&[Expr]>,
    solution: &OdeSolution,
    dependent: &SymbolId,
    independent: &SymbolId,
) -> Result<Confidence, VerifyFailure> {
    let value = relation_value(&solution.relation, dependent)?;
    let order = equation_order(equation, dependent);
    let mut values = vec![value.clone()];
    for _ in 0..order {
        let next = diff::differentiate(
            values.last().ok_or(VerifyFailure::OdeMismatch)?,
            independent,
        )
        .map_err(|_| VerifyFailure::OdeMismatch)?;
        values.push(next);
    }
    let residual = substitute_ode(&relation_residual(equation), dependent, &values)
        .ok_or(VerifyFailure::OdeMismatch)?;
    let residual = super::ode_step_support::merge_fractional_powers(&residual);
    let witness = Expr::add(vec![equation.clone(), solution.relation.clone()]);
    if !trig_equiv::equivalent_with_roots(&residual, &Expr::int(0), &witness) {
        if !numeric_zero(&residual, independent) {
            return Err(VerifyFailure::OdeMismatch);
        }
        if let Some(conditions) = conditions {
            for condition in conditions {
                check_condition(condition, &values, dependent, independent)?;
            }
        }
        return Ok(Confidence::Numeric);
    }
    if let Some(conditions) = conditions {
        for condition in conditions {
            check_condition(condition, &values, dependent, independent)?;
        }
    }
    Ok(Confidence::Proved)
}

/// Deterministic fallback for radical characteristic coefficients.
fn numeric_zero(expr: &Expr, var: &SymbolId) -> bool {
    let symbols = expr
        .free_symbols()
        .into_iter()
        .filter(|symbol| symbol != var)
        .collect::<Vec<_>>();
    if symbols.is_empty() {
        return samples_zero(expr, var);
    }
    symbols.into_iter().all(|chosen| {
        let mut candidate = expr.clone();
        for symbol in expr.free_symbols() {
            if symbol == *var {
                continue;
            }
            let value = if symbol == chosen {
                Expr::int(1)
            } else {
                Expr::int(0)
            };
            candidate = substitute_expr(&candidate, &symbol, &value);
        }
        samples_zero(&candidate, var)
    })
}

fn samples_zero(expr: &Expr, var: &SymbolId) -> bool {
    [0.25_f64, 0.5, 0.75, 1.25, 1.5].iter().all(|point| {
        super::numeric_eval::eval_at(expr, var, *point).is_some_and(|value| value.abs() <= 1e-7)
    })
}

/// Highest derivative order of `dependent` appearing in `equation`.
fn equation_order(equation: &Expr, dependent: &SymbolId) -> usize {
    fn walk(expr: &Expr, dependent: &SymbolId, order: &mut u8) {
        match expr {
            Expr::Deriv {
                body,
                order: current,
                ..
            } => {
                if matches!(body.as_ref(), Expr::Symbol(name) if name == dependent) {
                    *order = (*order).max(*current);
                }
                walk(body, dependent, order);
            }
            Expr::FuncCall {
                name,
                order: current,
                args,
            } => {
                if name == dependent {
                    *order = (*order).max(*current);
                }
                for arg in args {
                    walk(arg, dependent, order);
                }
            }
            Expr::Pow(base, exponent) => {
                walk(base, dependent, order);
                walk(exponent, dependent, order);
            }
            Expr::Mul(items) | Expr::Add(items) | Expr::System(items) => {
                for item in items {
                    walk(item, dependent, order);
                }
            }
            Expr::Func(_, args) => {
                for arg in args {
                    walk(arg, dependent, order);
                }
            }
            Expr::Rel(_, left, right) => {
                walk(left, dependent, order);
                walk(right, dependent, order);
            }
            _ => {}
        }
    }
    let mut order = 1;
    walk(equation, dependent, &mut order);
    usize::from(order)
}

fn check_condition(
    condition: &Expr,
    values: &[Expr],
    dependent: &SymbolId,
    independent: &SymbolId,
) -> Result<(), VerifyFailure> {
    let Expr::Rel(RelOp::Eq, left, right) = condition else {
        return Err(VerifyFailure::OdeIvpMismatch);
    };
    let (call, claimed) = match (left.as_ref(), right.as_ref()) {
        (call @ Expr::FuncCall { name, .. }, claimed)
            if name == dependent && !matches!(claimed, Expr::FuncCall { .. }) =>
        {
            (call, claimed)
        }
        (claimed, call @ Expr::FuncCall { name, .. }) if name == dependent => (call, claimed),
        _ => return Err(VerifyFailure::OdeIvpMismatch),
    };
    let Expr::FuncCall {
        order,
        args,
        name: _,
    } = call
    else {
        return Err(VerifyFailure::OdeIvpMismatch);
    };
    let point = args.first().ok_or(VerifyFailure::OdeIvpMismatch)?;
    let source = values
        .get(usize::from(*order))
        .ok_or(VerifyFailure::OdeIvpMismatch)?;
    let evaluated = substitute_expr(source, independent, point);
    if same(&evaluated, claimed) || eval::equivalent(&evaluated, claimed) {
        Ok(())
    } else {
        Err(VerifyFailure::OdeIvpMismatch)
    }
}

fn check_implicit(
    equation: &Expr,
    solution: &OdeSolution,
    dependent: &SymbolId,
    independent: &SymbolId,
) -> Result<(), VerifyFailure> {
    let relation = relation_residual(&solution.relation);
    let df_dx =
        diff::differentiate(&relation, independent).map_err(|_| VerifyFailure::OdeMismatch)?;
    let df_dy =
        diff::differentiate(&relation, dependent).map_err(|_| VerifyFailure::OdeMismatch)?;
    if is_zero(&df_dy) {
        return Err(VerifyFailure::OdeMismatch);
    }
    let derivative = Expr::mul(vec![Expr::int(-1), df_dx, Expr::pow(df_dy, Expr::int(-1))]);
    let values = [Expr::Symbol(dependent.clone()), derivative, Expr::int(0)];
    let residual = substitute_ode(&relation_residual(equation), dependent, &values)
        .ok_or(VerifyFailure::OdeMismatch)?;
    if trig_equiv::equivalent_with_roots(&residual, &Expr::int(0), equation) {
        Ok(())
    } else {
        Err(VerifyFailure::OdeMismatch)
    }
}

fn check_singular(
    equation: &Expr,
    solution: &OdeSolution,
    dependent: &SymbolId,
    independent: &SymbolId,
) -> Result<(), VerifyFailure> {
    for singular in &solution.singular_solutions {
        let first =
            diff::differentiate(singular, independent).map_err(|_| VerifyFailure::OdeMismatch)?;
        let second =
            diff::differentiate(&first, independent).map_err(|_| VerifyFailure::OdeMismatch)?;
        let values = [singular.clone(), first, second];
        let residual = substitute_ode(&relation_residual(equation), dependent, &values[..])
            .ok_or(VerifyFailure::OdeMismatch)?;
        if !trig_equiv::equivalent(&residual, &Expr::int(0)) {
            return Err(VerifyFailure::OdeMismatch);
        }
    }
    Ok(())
}

pub(super) fn relation_residual(expr: &Expr) -> Expr {
    match expr {
        Expr::Rel(RelOp::Eq, left, right) => Expr::add(vec![
            left.as_ref().clone(),
            Expr::mul(vec![Expr::int(-1), right.as_ref().clone()]),
        ]),
        other => other.clone(),
    }
}

pub(super) fn substitute_ode(expr: &Expr, dependent: &SymbolId, values: &[Expr]) -> Option<Expr> {
    match expr {
        Expr::Symbol(name) if name == dependent => values[0].clone().into(),
        Expr::Deriv { body, order, .. } if refers_to(body, dependent) => {
            values.get(usize::from(*order))?.clone().into()
        }
        Expr::FuncCall { name, order, args } if name == dependent && args.is_empty() => {
            values.get(usize::from(*order))?.clone().into()
        }
        Expr::Pow(base, exponent) => Some(Expr::pow(
            substitute_ode(base, dependent, values)?,
            substitute_ode(exponent, dependent, values)?,
        )),
        Expr::Mul(items) => Some(Expr::mul(
            items
                .iter()
                .map(|item| substitute_ode(item, dependent, values))
                .collect::<Option<Vec<_>>>()?,
        )),
        Expr::Add(items) => Some(Expr::add(
            items
                .iter()
                .map(|item| substitute_ode(item, dependent, values))
                .collect::<Option<Vec<_>>>()?,
        )),
        Expr::Func(kind, args) => Some(Expr::func(
            *kind,
            args.iter()
                .map(|arg| substitute_ode(arg, dependent, values))
                .collect::<Option<Vec<_>>>()?,
        )),
        Expr::Rel(op, left, right) => Some(Expr::rel(
            *op,
            substitute_ode(left, dependent, values)?,
            substitute_ode(right, dependent, values)?,
        )),
        Expr::System(items) => Some(Expr::system(
            items
                .iter()
                .map(|item| substitute_ode(item, dependent, values))
                .collect::<Option<Vec<_>>>()?,
        )),
        Expr::Int(_) | Expr::Rat(_) | Expr::Const(_) | Expr::Symbol(_) => Some(expr.clone()),
        Expr::FuncCall { .. } | Expr::Deriv { .. } => Some(expr.clone()),
        Expr::Opaque(_)
        | Expr::Limit { .. }
        | Expr::Integral { .. }
        | Expr::EvalBar { .. }
        | Expr::Sum { .. }
        | Expr::Matrix(_)
        | Expr::Det(_) => None,
    }
}
