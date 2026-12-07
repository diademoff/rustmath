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
    let (equation, conditions) = problem_parts(ctx.original_problem)?;
    let dependent = solution.dependent_var.clone();
    let independent = solution.independent_var.clone();
    match form {
        OdeForm::Explicit => check_explicit(&equation, None, solution, &dependent, &independent)?,
        OdeForm::Particular => {
            check_explicit(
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
    Ok(Confidence::Proved)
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
) -> Result<(), VerifyFailure> {
    let value = relation_value(&solution.relation, dependent)?;
    let first = diff::differentiate(&value, independent).map_err(|_| VerifyFailure::OdeMismatch)?;
    let second =
        diff::differentiate(&first, independent).map_err(|_| VerifyFailure::OdeMismatch)?;
    let values = [value.clone(), first.clone(), second.clone()];
    let residual = substitute_ode(&relation_residual(equation), dependent, &values)
        .ok_or(VerifyFailure::OdeMismatch)?;
    if !trig_equiv::equivalent(&residual, &Expr::int(0)) {
        return Err(VerifyFailure::OdeMismatch);
    }
    if let Some(conditions) = conditions {
        for condition in conditions {
            check_condition(condition, &value, &first, &second, dependent, independent)?;
        }
    }
    Ok(())
}

fn check_condition(
    condition: &Expr,
    value: &Expr,
    first: &Expr,
    second: &Expr,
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
    let source = match order {
        0 => value,
        1 => first,
        2 => second,
        _ => return Err(VerifyFailure::OdeIvpMismatch),
    };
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
    if trig_equiv::equivalent(&residual, &Expr::int(0)) {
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
        let residual = substitute_ode(&relation_residual(equation), dependent, &values)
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

pub(super) fn substitute_ode(
    expr: &Expr,
    dependent: &SymbolId,
    values: &[Expr; 3],
) -> Option<Expr> {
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
