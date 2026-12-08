//! Independent 2x2 linear ODE system certificate.

use std::collections::BTreeMap;

use crate::ast::{Answer, Confidence, Expr, RelOp, Step, SymbolId, VerifyFailure};

use super::domain_check::substitute_expr;
use super::obligations::VerificationContext;
use super::{diff, eval, trig_equiv};

type Check = Result<Confidence, VerifyFailure>;

struct SystemShape {
    matrix: [(Expr, Expr); 2],
    dependent: [SymbolId; 2],
    independent: SymbolId,
    conditions: Vec<(usize, Expr)>,
}

/// Entry point for `Obligation::OdeSystemCheck`.
pub(super) fn check(ctx: &VerificationContext<'_>, step: &Step) -> Check {
    let Some(Answer::SystemSolution {
        assignments,
        free_vars,
        ..
    }) = ctx.answer
    else {
        return Err(VerifyFailure::OdeMismatch);
    };
    let shape = shape(ctx.original_problem)?;
    let values = [
        assignments
            .get(&shape.dependent[0])
            .ok_or(VerifyFailure::OdeMismatch)?,
        assignments
            .get(&shape.dependent[1])
            .ok_or(VerifyFailure::OdeMismatch)?,
    ];
    if shape.conditions.is_empty() {
        let used = values[0]
            .free_symbols()
            .into_iter()
            .chain(values[1].free_symbols())
            .collect::<std::collections::BTreeSet<_>>();
        if free_vars.len() < 2 || !free_vars.iter().all(|var| used.contains(var)) {
            return Err(VerifyFailure::OdeMismatch);
        }
    }
    for (row, (a, b)) in shape.matrix.iter().enumerate() {
        let derivative = diff::differentiate(values[row], &shape.independent)
            .map_err(|_| VerifyFailure::OdeMismatch)?;
        let rhs = Expr::add(vec![
            Expr::mul(vec![a.clone(), values[0].clone()]),
            Expr::mul(vec![b.clone(), values[1].clone()]),
        ]);
        let residual = Expr::add(vec![derivative, Expr::mul(vec![Expr::int(-1), rhs])]);
        if !trig_equiv::equivalent(&residual, &Expr::int(0)) {
            return Err(VerifyFailure::OdeMismatch);
        }
    }
    for (index, claimed) in &shape.conditions {
        let value = substitute_expr(values[*index], &shape.independent, &Expr::int(0));
        if !trig_equiv::equivalent(&value, claimed) {
            return Err(VerifyFailure::OdeIvpMismatch);
        }
    }
    if !super::chain_equiv::chain_equiv(
        &step.after,
        &Expr::system(solution_items(&shape, assignments)),
    ) {
        return Err(VerifyFailure::OdeMismatch);
    }
    Ok(Confidence::Proved)
}

fn solution_items(shape: &SystemShape, assignments: &BTreeMap<SymbolId, Expr>) -> Vec<Expr> {
    shape
        .dependent
        .iter()
        .filter_map(|name| {
            assignments
                .get(name)
                .map(|value| Expr::rel(RelOp::Eq, Expr::Symbol(name.clone()), value.clone()))
        })
        .collect()
}

fn shape(problem: &Expr) -> Result<SystemShape, VerifyFailure> {
    let Expr::System(items) = problem else {
        return Err(VerifyFailure::OdeMismatch);
    };
    let mut rows = Vec::new();
    let mut conditions = Vec::new();
    let mut independent = None;
    for item in items {
        let Expr::Rel(RelOp::Eq, left, right) = item else {
            return Err(VerifyFailure::OdeMismatch);
        };
        if let Expr::Deriv { body, var, order } = left.as_ref()
            && *order == 1
            && let Expr::Symbol(dependent) = body.as_ref()
        {
            let var = var.clone().unwrap_or_else(|| SymbolId::new("t"));
            if independent.as_ref().is_some_and(|current| current != &var) {
                return Err(VerifyFailure::OdeMismatch);
            }
            independent = Some(var);
            rows.push((dependent.clone(), right.as_ref().clone()));
            continue;
        }
        if let Expr::FuncCall { name, order, args } = left.as_ref()
            && *order == 0
            && args.len() == 1
            && eval::equivalent(&args[0], &Expr::int(0))
        {
            conditions.push((name.clone(), right.as_ref().clone()));
            continue;
        }
        return Err(VerifyFailure::OdeMismatch);
    }
    if rows.len() != 2 {
        return Err(VerifyFailure::OdeMismatch);
    }
    let independent = independent.ok_or(VerifyFailure::OdeMismatch)?;
    let mut dependent = [rows[0].0.clone(), rows[1].0.clone()];
    let mut rhs = [rows[0].1.clone(), rows[1].1.clone()];
    if dependent[1] < dependent[0] {
        dependent.swap(0, 1);
        rhs.swap(0, 1);
    }
    let matrix = coefficients(&rhs, &dependent)?;
    let conditions = conditions
        .into_iter()
        .map(|(name, value)| {
            dependent
                .iter()
                .position(|item| *item == name)
                .map(|index| (index, value))
                .ok_or(VerifyFailure::OdeIvpMismatch)
        })
        .collect::<Result<Vec<_>, _>>()?;
    Ok(SystemShape {
        matrix,
        dependent,
        independent,
        conditions,
    })
}

fn coefficients(
    rhs: &[Expr; 2],
    dependent: &[SymbolId; 2],
) -> Result<[(Expr, Expr); 2], VerifyFailure> {
    let mut result = Vec::new();
    for expr in rhs {
        let (first, rest) = split(expr, &dependent[0])?;
        let (second, rest) = split(&rest, &dependent[1])?;
        if !eval::equivalent(&rest, &Expr::int(0)) {
            return Err(VerifyFailure::OdeMismatch);
        }
        result.push((first, second));
    }
    let [first, second] = result.as_slice() else {
        return Err(VerifyFailure::OdeMismatch);
    };
    Ok([first.clone(), second.clone()])
}

/// Splits `k*symbol + rest` with `k` free of `symbol`.
fn split(expr: &Expr, symbol: &SymbolId) -> Result<(Expr, Expr), VerifyFailure> {
    let target = Expr::Symbol(symbol.clone());
    let items = match expr {
        Expr::Add(items) => items.as_slice(),
        other => std::slice::from_ref(other),
    };
    let mut coefficient = Vec::new();
    let mut rest = Vec::new();
    for item in items {
        if contains(item, &target) {
            let factor = match item {
                Expr::Mul(factors) => factors,
                other => std::slice::from_ref(other),
            };
            let mut other = Vec::new();
            let mut found = false;
            for factor in factor {
                if contains(factor, &target) {
                    if found || factor != &target {
                        return Err(VerifyFailure::OdeMismatch);
                    }
                    found = true;
                } else {
                    other.push(factor.clone());
                }
            }
            coefficient.push(Expr::mul(other));
        } else {
            rest.push(item.clone());
        }
    }
    Ok((Expr::add(coefficient), Expr::add(rest)))
}

fn contains(expr: &Expr, target: &Expr) -> bool {
    expr == target || expr.any_child(|child| contains(child, target))
}
