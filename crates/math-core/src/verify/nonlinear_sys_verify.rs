//! Independent verification of nonlinear-system tuples and no-solution claims.
//!
//! Nothing here calls the solver. Every tuple is substituted into every
//! original equation simultaneously, and no-solution claims are re-derived
//! from the untouched system before any `Proved` confidence is emitted.

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};

use crate::ast::{
    Answer, BaseSet, Confidence, Constraint, Expr, RelOp, Step, SymbolId, VerifyFailure,
};
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;

use super::eval;
use super::obligations::VerificationContext;
use super::tcb_gates_v3::nonlinear_tuple_gate_ok;

/// Checks a `NonlinearSystemProof` obligation.
pub(crate) fn check(
    ctx: &VerificationContext<'_>,
    _step: &Step,
) -> Result<Confidence, VerifyFailure> {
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
        Some(Answer::NoSolution { base_set }) => check_no_solution(ctx, *base_set),
        _ => Err(VerifyFailure::NonlinearTupleMismatch),
    }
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
            (Some(a), Some(b)) if eval::eval_diff_is_zero(a, b)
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
        let Some(value) = eval::constant_value(&value) else {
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

/// Proves a nonlinear no-solution claim independently; never rubber-stamps unproved claims.
fn check_no_solution(
    ctx: &VerificationContext<'_>,
    base_set: BaseSet,
) -> Result<Confidence, VerifyFailure> {
    if base_set != BaseSet::Real || ctx.active_domain.base_set != BaseSet::Real {
        return Err(VerifyFailure::NoSolutionUnproved);
    }
    let equations =
        equations(ctx.original_problem).map_err(|_| VerifyFailure::NoSolutionUnproved)?;
    if equations.len() != 2 {
        return Err(VerifyFailure::NoSolutionUnproved);
    }
    let vars = ctx
        .target_vars
        .get(..2)
        .ok_or(VerifyFailure::NoSolutionUnproved)?;
    let first = residual(&equations[0]);
    let second = residual(&equations[1]);
    let difference = Expr::add(vec![
        first.clone(),
        Expr::mul(vec![Expr::int(-1), second.clone()]),
    ]);
    let sum = Expr::add(vec![first.clone(), second.clone()]);
    if univariate_empty(&difference, vars) || univariate_empty(&sum, vars) {
        return Ok(Confidence::Proved);
    }
    let choice = if linear(&difference, vars) {
        Some((difference, first))
    } else if linear(&first, vars) {
        Some((first.clone(), second))
    } else if linear(&second, vars) {
        Some((second.clone(), first))
    } else {
        None
    };
    let (linear_equation, target) = choice.ok_or(VerifyFailure::NoSolutionUnproved)?;
    let (pivot, value) =
        isolate(&linear_equation, vars).ok_or(VerifyFailure::NoSolutionUnproved)?;
    let var = vars
        .iter()
        .find(|candidate| **candidate != pivot)
        .ok_or(VerifyFailure::NoSolutionUnproved)?;
    let reduced = substitute_one(&target, &pivot, &value);
    let poly = UniPoly::from_expr(&reduced, var)
        .ok()
        .flatten()
        .ok_or(VerifyFailure::NoSolutionUnproved)?;
    if poly.is_zero() {
        return Err(VerifyFailure::NoSolutionUnproved);
    }
    match no_real_roots(&poly) {
        Some(true) => Ok(Confidence::Proved),
        Some(false) | None => Err(VerifyFailure::NoSolutionUnproved),
    }
}

/// Independent exact no-real-root certificate for the reduced polynomial.
fn univariate_empty(expr: &Expr, vars: &[SymbolId]) -> bool {
    let Ok(Some(simplified)) = MultiPoly::from_expr(expr) else {
        return false;
    };
    let reduced = simplified.to_expr();
    vars.iter().any(|var| {
        UniPoly::from_expr(&reduced, var)
            .ok()
            .flatten()
            .is_some_and(|poly| !poly.is_zero() && no_real_roots(&poly) == Some(true))
    })
}

fn no_real_roots(poly: &UniPoly) -> Option<bool> {
    match poly.degree() {
        None | Some(0) => Some(true),
        Some(1) => Some(false),
        Some(2) => {
            let a = poly.coeff(2);
            let b = poly.coeff(1);
            let c = poly.coeff(0);
            let discriminant = b
                .checked_mul(&b)
                .ok()?
                .checked_sub(
                    &a.checked_mul(&c)
                        .ok()?
                        .checked_mul(&Rat::from_i64(4))
                        .ok()?,
                )
                .ok()?;
            Some(discriminant.is_negative())
        }
        Some(_) => crate::verify::fixtures::sturm_real_root_count(poly)
            .ok()
            .map(|count| count == 0),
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
        let value = Expr::mul(vec![Expr::Rat(scale), constant.to_expr()]);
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
