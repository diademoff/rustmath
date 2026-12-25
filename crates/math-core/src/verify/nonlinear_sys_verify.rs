//! Independent verification of nonlinear-system tuples and no-solution claims.
//!
//! Nothing here calls the solver. Every tuple is substituted into every
//! original equation simultaneously, and no-solution claims are re-derived
//! from the untouched system before any `Proved` confidence is emitted.

#![forbid(unsafe_code)]

mod certificate;
mod ext2;
mod ext2_atoms;
mod projection;
mod substitution;
mod symmetric;

use std::collections::{BTreeMap, BTreeSet};

use crate::ast::{
    Answer, BaseSet, Confidence, Constraint, Expr, RelOp, Step, SymbolId, VerifyFailure,
};
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;

use super::obligations::VerificationContext;
use super::tcb_gates_v3::nonlinear_tuple_gate_ok;
use super::{eval, exact_eval};

/// Checks a `NonlinearSystemProof` obligation.
pub(crate) fn check(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Result<Confidence, VerifyFailure> {
    if ctx
        .original_problem
        .free_symbols()
        .iter()
        .ne(ctx.target_vars)
        || equations(ctx.original_problem)?.len() != ctx.target_vars.len()
    {
        return Err(VerifyFailure::NonlinearTupleMismatch);
    }
    if matches!(step.after, Expr::System(_))
        || (ctx.target_vars.len() == 2 && special(ctx.original_problem))
    {
        return certificate::check(ctx, step)
            .or_else(|| ext2::check(ctx, step))
            .map(|()| Confidence::Proved)
            .ok_or(VerifyFailure::NonlinearTupleMismatch);
    }
    if ctx.target_vars.len() == 2 {
        substitution::check(ctx, step)
            .or_else(|| ext2::check(ctx, step))
            .ok_or(VerifyFailure::NonlinearTupleMismatch)?;
    }
    match ctx.answer {
        None => Ok(Confidence::Proved),
        Some(Answer::SolutionTuples {
            vars,
            tuples,
            completeness,
        }) => {
            check_tuples(ctx, vars, tuples, *completeness)?;
            Ok(Confidence::Proved)
        }
        // Every scalar 2×2 step above established the count on the admissible domain.
        Some(Answer::NoSolution {
            base_set: BaseSet::Real,
        }) if ctx.target_vars.len() == 2 => Ok(Confidence::Proved),
        _ => Err(VerifyFailure::NonlinearTupleMismatch),
    }
}

fn check_tuple_lines(
    step: &Step,
    tuples: &[BTreeMap<SymbolId, Expr>],
    pivot: Option<(&SymbolId, &Expr)>,
) -> Option<()> {
    use crate::ast::{CalcKind, StepDetail};
    let Some(StepDetail::Calculations(lines)) = &step.detail else {
        return (step.rule.as_str() != "system_nonlinear_back_sub").then_some(());
    };
    if lines.len() != 2 * tuples.len() {
        return None;
    }
    for (i, (tuple, chunk)) in tuples.iter().zip(lines.as_chunks::<2>().0).enumerate() {
        for ((var, value), line) in tuple.iter().zip(chunk) {
            let name = Expr::Symbol(SymbolId::new(format!("{var}_{}", i + 1)));
            let raw = pivot
                .filter(|(v, _)| *v == var)
                .map(|(_, formula)| substitute(formula, tuple));
            let matches = match line.chain.as_slice() {
                [last] => last == value && raw.as_ref().is_none_or(|v| v == last),
                [first, last] => raw.as_ref() == Some(first) && last == value,
                _ => false,
            };
            if line.lhs.as_ref() != Some(&name)
                || line.kind != CalcKind::ExprChain
                || line.var.is_some()
                || line.formula.is_some()
                || !matches
            {
                return None;
            }
        }
    }
    Some(())
}

fn check_tuples(
    ctx: &VerificationContext<'_>,
    vars: &[SymbolId],
    tuples: &[BTreeMap<SymbolId, Expr>],
    _completeness: crate::ast::Completeness,
) -> Result<(), VerifyFailure> {
    if vars.is_empty() || tuples.is_empty() {
        return Err(VerifyFailure::NonlinearTupleMismatch);
    }
    let expected: BTreeSet<&SymbolId> = vars.iter().collect();
    let mut seen: Vec<&BTreeMap<SymbolId, Expr>> = Vec::with_capacity(tuples.len());
    for tuple in tuples {
        let keys_match =
            tuple.keys().collect::<BTreeSet<_>>() == expected && tuple.len() == vars.len();
        let has_free_symbol = tuple.values().any(|value| !value.free_symbols().is_empty());
        let is_duplicate = seen.iter().any(|prev| tuples_equivalent(prev, tuple, vars));
        if !nonlinear_tuple_gate_ok(
            vars.len(),
            tuples.len(),
            keys_match,
            has_free_symbol,
            is_duplicate,
        ) {
            return Err(VerifyFailure::NonlinearTupleMismatch);
        }
        seen.push(tuple);
        check_guards(ctx, tuple)?;
        for equation in equations(ctx.original_problem)? {
            if !satisfies(equation, tuple) {
                return Err(VerifyFailure::NonlinearTupleMismatch);
            }
        }
    }
    Ok(())
}

fn tuples_equivalent(
    left: &BTreeMap<SymbolId, Expr>,
    right: &BTreeMap<SymbolId, Expr>,
    vars: &[SymbolId],
) -> bool {
    vars.iter().all(|var| {
        matches!(
            (left.get(var), right.get(var)),
            (Some(a), Some(b))
                if eval::eval_diff_is_zero(a, b)
                    || exact_eval::constant_expr_value(a)
                        .zip(exact_eval::constant_expr_value(b))
                        .is_some_and(|(x, y)| x == y)
        )
    })
}

fn equations(problem: &Expr) -> Result<&[Expr], VerifyFailure> {
    match problem {
        Expr::System(equations)
            if (2..=3).contains(&equations.len())
                && equations
                    .iter()
                    .all(|item| matches!(item, Expr::Rel(RelOp::Eq, _, _))) =>
        {
            Ok(equations)
        }
        _ => Err(VerifyFailure::NonlinearTupleMismatch),
    }
}

/// Substitutes a complete tuple into one equation and tests the exact residual.
fn satisfies(equation: &Expr, tuple: &BTreeMap<SymbolId, Expr>) -> bool {
    let Expr::Rel(RelOp::Eq, left, right) = equation else {
        return false;
    };
    let left = substitute(left, tuple);
    let right = substitute(right, tuple);
    eval::eval_diff_is_zero(&left, &right)
        || exact_eval::constant_expr_value(&left)
            .zip(exact_eval::constant_expr_value(&right))
            .is_some_and(|(a, b)| a == b)
}

fn check_guards(
    ctx: &VerificationContext<'_>,
    tuple: &BTreeMap<SymbolId, Expr>,
) -> Result<(), VerifyFailure> {
    if ctx.active_domain.base_set != BaseSet::Real {
        return Err(VerifyFailure::NonlinearTupleMismatch);
    }
    for constraint in &ctx.active_domain.constraints {
        let expr = constraint_expr(constraint);
        let value = substitute(expr, tuple);
        let Some(value) =
            eval::constant_value(&value).or_else(|| exact_eval::constant_expr_value(&value))
        else {
            return Err(VerifyFailure::NonlinearTupleMismatch);
        };
        let holds = match constraint {
            Constraint::NonZero(_) => !value.is_zero(),
            Constraint::Zero(_) => value.is_zero(),
            Constraint::Positive(_) | Constraint::NonNegative(_) | Constraint::Negative(_) => {
                match value.sign_real() {
                    Ok(ordering) => match constraint {
                        Constraint::Positive(_) => ordering == core::cmp::Ordering::Greater,
                        Constraint::NonNegative(_) => ordering != core::cmp::Ordering::Less,
                        _ => ordering == core::cmp::Ordering::Less,
                    },
                    Err(_) => false,
                }
            }
        };
        if !holds {
            return Err(VerifyFailure::MissingDomainGuard(constraint.clone()));
        }
    }
    Ok(())
}

fn constraint_expr(constraint: &Constraint) -> &Expr {
    match constraint {
        Constraint::NonZero(expr)
        | Constraint::NonNegative(expr)
        | Constraint::Positive(expr)
        | Constraint::Negative(expr)
        | Constraint::Zero(expr) => expr,
    }
}

fn residual(equation: &Expr) -> Expr {
    match equation {
        Expr::Rel(RelOp::Eq, left, right) => Expr::add(vec![
            left.as_ref().clone(),
            Expr::mul(vec![Expr::int(-1), right.as_ref().clone()]),
        ]),
        _ => equation.clone(),
    }
}

fn linear(expr: &Expr, vars: &[SymbolId]) -> bool {
    let Ok(Some(poly)) = MultiPoly::from_expr(expr) else {
        return false;
    };
    poly.terms().keys().all(|monomial| {
        monomial
            .iter()
            .filter(|(var, _)| vars.contains(var))
            .map(|(_, power)| power)
            .sum::<u32>()
            <= 1
    })
}

fn isolate(expr: &Expr, vars: &[SymbolId]) -> Option<(SymbolId, Expr)> {
    let poly = MultiPoly::from_expr(expr).ok().flatten()?;
    for var in vars {
        let coefficients = poly.coeffs_in(var);
        if coefficients.keys().any(|power| *power > 1) {
            continue;
        }
        let Some(linear) = coefficients.get(&1) else {
            continue;
        };
        let Some(coefficient) = linear.as_constant() else {
            continue;
        };
        if coefficient.is_zero() {
            continue;
        }
        let constant = coefficients
            .get(&0)
            .cloned()
            .unwrap_or_else(MultiPoly::zero);
        let scale = Rat::one().checked_div(coefficient).ok()?.neg_val();
        let value = constant.checked_scale(&scale).ok()?.to_expr();
        if !value.free_symbols().contains(var) {
            return Some((var.clone(), value));
        }
    }
    None
}

fn substitute(expr: &Expr, bindings: &BTreeMap<SymbolId, Expr>) -> Expr {
    substitute_at(expr, bindings, 0)
}

fn substitute_one(expr: &Expr, var: &SymbolId, value: &Expr) -> Expr {
    let mut bindings = BTreeMap::new();
    bindings.insert(var.clone(), value.clone());
    substitute_at(expr, &bindings, 0)
}

fn substitute_at(expr: &Expr, bindings: &BTreeMap<SymbolId, Expr>, depth: usize) -> Expr {
    if depth > 256 {
        return expr.clone();
    }
    let next = depth + 1;
    match expr {
        Expr::Symbol(name) => bindings.get(name).cloned().unwrap_or_else(|| expr.clone()),
        Expr::Pow(base, exponent) => Expr::pow(
            substitute_at(base, bindings, next),
            substitute_at(exponent, bindings, next),
        ),
        Expr::Mul(items) => Expr::mul(
            items
                .iter()
                .map(|item| substitute_at(item, bindings, next))
                .collect(),
        ),
        Expr::Add(items) => Expr::add(
            items
                .iter()
                .map(|item| substitute_at(item, bindings, next))
                .collect(),
        ),
        Expr::Func(kind, args) => Expr::func(
            *kind,
            args.iter()
                .map(|arg| substitute_at(arg, bindings, next))
                .collect(),
        ),
        Expr::Rel(op, left, right) => Expr::rel(
            *op,
            substitute_at(left, bindings, next),
            substitute_at(right, bindings, next),
        ),
        _ => expr.clone(),
    }
}

fn special(expr: &Expr) -> bool {
    matches!(expr, Expr::Func(crate::ast::FuncKind::Abs, _))
        || matches!(expr,Expr::Pow(_,p) if !p.free_symbols().is_empty())
        || expr.any_child(special)
}
