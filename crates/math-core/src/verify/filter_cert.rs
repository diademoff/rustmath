//! Certificate helpers shared by the domain filter and implication checks.

use core::cmp::Ordering;

use crate::ast::{Completeness, Constraint, Expr, RelOp, Root, Step, SymbolId, VerifyFailure};
use crate::canon::surd::QuadSurd;
use crate::poly::unipoly::UniPoly;

use super::domain_filter::rel_parts;
use super::obligations::VerificationContext;
use super::solution::difference_expr;
use super::{domain_check, eval, exact_eval, rational_eval, sturm};

/// Returns true when `expr` is provably non-negative in the active domain.
pub(crate) fn provably_non_negative(ctx: &VerificationContext<'_>, expr: &Expr) -> bool {
    if let Some(value) = exact_eval::constant_expr_value(expr) {
        return value
            .sign_real()
            .ok()
            .is_some_and(|sign| sign != Ordering::Less);
    }
    ctx.active_domain.constraints.iter().any(|constraint| {
        matches!(
            constraint,
            Constraint::NonNegative(inner) | Constraint::Positive(inner)
                if eval::equivalent(inner, expr)
        )
    })
}

/// Returns true when an absolute-value case split clears the residual.
pub(crate) fn abs_reduction(left: &Expr, right: &Expr, target: &Expr) -> bool {
    let Expr::Func(crate::ast::FuncKind::Abs, args) = left else {
        return false;
    };
    let Some(inner) = args.first() else {
        return false;
    };
    let other = match right {
        Expr::Func(crate::ast::FuncKind::Abs, args) => args.first().unwrap_or(inner),
        _ => right,
    };
    let difference = Expr::add(vec![
        inner.clone(),
        Expr::mul(vec![Expr::int(-1), other.clone()]),
    ]);
    let sum = Expr::add(vec![inner.clone(), other.clone()]);
    let expected = difference_expr(&Expr::mul(vec![difference, sum]), &Expr::int(0));
    matches_expected(target, &expected)
}

pub(crate) fn matches_expected(target: &Expr, expected: &Expr) -> bool {
    eval::eval_diff_is_zero(target, expected)
}

/// Rejects a `Complete` root set whose candidates miss roots of the residual.
pub(crate) fn completeness_failure(
    ctx: &VerificationContext<'_>,
    step: &Step,
    var: &SymbolId,
    roots: &[Root],
    discarded: &[Expr],
    completeness: Completeness,
) -> Option<VerifyFailure> {
    if completeness != Completeness::Complete {
        return None;
    }
    let numer = completeness_numerator(ctx, step, var)?;
    let Ok(count) = sturm::real_root_count(&numer) else {
        return Some(VerifyFailure::VietaMismatch);
    };
    let matched = distinct_root_count(
        ctx,
        var,
        &numer,
        roots.iter().map(|root| &root.expr).chain(discarded.iter()),
    );
    (matched < count).then_some(VerifyFailure::VietaMismatch)
}

fn completeness_numerator(
    ctx: &VerificationContext<'_>,
    step: &Step,
    var: &SymbolId,
) -> Option<UniPoly> {
    for problem in [ctx.original_problem, &step.before] {
        if let Some((RelOp::Eq, left, right)) = rel_parts(problem)
            && let Some((numer, _)) = rational_eval::univariate_fraction(left, right, var)
        {
            return Some(numer);
        }
    }
    None
}

fn distinct_root_count<'a>(
    ctx: &VerificationContext<'_>,
    var: &SymbolId,
    numer: &UniPoly,
    candidates: impl Iterator<Item = &'a Expr>,
) -> usize {
    let mut numeric: Vec<QuadSurd> = Vec::new();
    let mut symbolic: Vec<&Expr> = Vec::new();
    for candidate in candidates {
        if let Some(value) = exact_eval::constant_expr_value(candidate) {
            if numer.eval_surd(&value).is_ok_and(|value| value.is_zero())
                && !numeric.contains(&value)
            {
                numeric.push(value);
            }
        } else if domain_check::substituted_residual_is_zero(ctx.original_problem, var, candidate)
            && !symbolic
                .iter()
                .any(|existing| eval::equivalent(existing, candidate))
        {
            symbolic.push(candidate);
        }
    }
    numeric.len() + symbolic.len()
}
