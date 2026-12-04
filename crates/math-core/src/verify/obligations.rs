//! The seven M1 obligation decision procedures.

use std::collections::BTreeMap;

use crate::ast::{
    Answer, Constraint, Domain, Expr, Obligation, RelOp, Root, Step, StepReport, SymbolId,
    VerifyFailure,
};
use crate::canon::surd::QuadSurd;

use super::diagnostics::dump_failure;
use super::domain_check;
use super::eval;
use super::rational_eval::univariate;
use super::solution::{
    check_identity, check_no_solution, coefficient, difference_expr, vieta_totals,
};
use super::{domain_filter, ineq_verify};

/// Everything an independent decision procedure may rely on.
#[derive(Debug)]
pub struct VerificationContext<'a> {
    /// The original problem equation.
    pub original_problem: &'a Expr,
    /// Explicit target variable, when the caller knows it.
    pub target_var: Option<&'a SymbolId>,
    /// Full ordered unknown list (M2 systems and parametric problems).
    pub target_vars: &'a [SymbolId],
    /// Domain accumulated by the solver.
    pub active_domain: &'a Domain,
    /// Final answer, when one is available.
    pub answer: Option<&'a Answer>,
}

/// Verifies one step without calling `rules` or `engine`.
#[must_use]
pub fn verify_step(ctx: &VerificationContext<'_>, step: &Step, step_index: usize) -> StepReport {
    match check_step(ctx, step) {
        None => StepReport::new(step_index, step.rule.clone(), Some(step.confidence)),
        Some(failure) => {
            dump_failure(ctx.original_problem, &step.rule, &step.before, &failure);
            StepReport {
                step_index,
                rule: step.rule.clone(),
                confidence: None,
                failure: Some(failure),
            }
        }
    }
}

#[rustfmt::skip]
fn self_guarding(obligation: &Obligation) -> bool {
    matches!(obligation, Obligation::ImplicationStep | Obligation::ApplyInjective { .. } | Obligation::DomainFilter { .. } | Obligation::IntervalSignProof | Obligation::NoSolutionProof)
}

fn check_step(ctx: &VerificationContext<'_>, step: &Step) -> Option<VerifyFailure> {
    if step.before.contains_opaque() || step.after.contains_opaque() {
        return Some(VerifyFailure::OpaqueNotVerifiable);
    }
    if !self_guarding(&step.obligation)
        && let Err(failure) =
            domain_check::check_domain(ctx.active_domain, &step.before, &step.after)
    {
        return Some(failure);
    }
    match &step.obligation {
        Obligation::ExprIdentity => check_expr_identity(step),
        Obligation::EqAddSub => check_eq_add_sub(step),
        Obligation::EqScale { factor } => check_eq_scale(ctx, step, factor),
        Obligation::Substitution => check_substitution(ctx, step),
        Obligation::RootIsolation { degree } => check_root_isolation(ctx, *degree),
        Obligation::NoSolutionProof => check_no_solution(ctx),
        Obligation::IdentityProof => check_identity(ctx),
        Obligation::InequalityPreserved { scale, flipped } => {
            ineq_verify::check_inequality_preserved(ctx, step, scale.as_ref(), *flipped)
        }
        Obligation::ImplicationStep => domain_filter::check_implication_step(ctx, step),
        Obligation::ApplyInjective { kind } => {
            domain_filter::check_apply_injective(ctx, step, *kind)
        }
        Obligation::DomainFilter { discarded } => {
            domain_filter::check_domain_filter(ctx, step, discarded)
        }
        Obligation::IntervalSignProof => ineq_verify::check_interval_sign_proof(ctx, step),
        Obligation::ParametricCaseSplit
        | Obligation::SystemEquivStep
        | Obligation::SystemSubstitution => {
            Some(VerifyFailure::BudgetExceeded("m2_verify_pending"))
        }
    }
}

fn check_expr_identity(step: &Step) -> Option<VerifyFailure> {
    let relational =
        matches!(step.before, Expr::Rel(_, _, _)) || matches!(step.after, Expr::Rel(_, _, _));
    if relational || !eval::eval_diff_is_zero(&step.before, &step.after) {
        Some(VerifyFailure::NonZeroResidual)
    } else {
        None
    }
}

fn check_eq_add_sub(step: &Step) -> Option<VerifyFailure> {
    match (&step.before, &step.after) {
        (Expr::Rel(RelOp::Eq, l1, r1), Expr::Rel(RelOp::Eq, l2, r2)) => {
            let left = difference_expr(l1, r1);
            let right = difference_expr(l2, r2);
            if eval::eval_diff_is_zero(&left, &right) {
                None
            } else {
                Some(VerifyFailure::NonZeroResidual)
            }
        }
        _ => Some(VerifyFailure::NonZeroResidual),
    }
}

fn check_eq_scale(
    ctx: &VerificationContext<'_>,
    step: &Step,
    factor: &Expr,
) -> Option<VerifyFailure> {
    if !factor_is_nonzero(ctx, factor) {
        return Some(VerifyFailure::FactorNotProvablyNonZero(factor.clone()));
    }
    match (&step.before, &step.after) {
        (Expr::Rel(RelOp::Eq, l1, r1), Expr::Rel(RelOp::Eq, l2, r2)) => {
            let left = difference_expr(l1, r1);
            let right = difference_expr(l2, r2);
            let scaled_right = Expr::mul(vec![factor.clone(), right.clone()]);
            let scaled_left = Expr::mul(vec![factor.clone(), left.clone()]);
            if eval::eval_diff_is_zero(&left, &scaled_right)
                || eval::eval_diff_is_zero(&scaled_left, &right)
            {
                None
            } else {
                Some(VerifyFailure::NonZeroResidual)
            }
        }
        _ => Some(VerifyFailure::NonZeroResidual),
    }
}

fn factor_is_nonzero(ctx: &VerificationContext<'_>, factor: &Expr) -> bool {
    if let Some(value) = eval::constant_value(factor) {
        return !value.is_zero();
    }
    for constraint in &ctx.active_domain.constraints {
        match constraint {
            Constraint::NonZero(expr) | Constraint::Positive(expr) | Constraint::Negative(expr)
                if eval::equivalent(expr, factor) =>
            {
                return true;
            }
            _ => {}
        }
    }
    false
}

fn check_substitution(ctx: &VerificationContext<'_>, step: &Step) -> Option<VerifyFailure> {
    let Some(var) = target_symbol(ctx, ctx.original_problem) else {
        return Some(VerifyFailure::InvalidRoot(step.after.clone()));
    };
    let roots = roots_for(ctx, step, &var);
    if roots.is_empty() {
        return Some(VerifyFailure::InvalidRoot(step.after.clone()));
    }
    check_roots(ctx, &var, &roots)
}

fn check_roots(
    ctx: &VerificationContext<'_>,
    var: &SymbolId,
    roots: &[Root],
) -> Option<VerifyFailure> {
    for root in roots {
        let Some(value) = eval::residual_at(ctx.original_problem, var, &root.expr) else {
            return Some(VerifyFailure::InvalidRoot(root.expr.clone()));
        };
        if !value.is_zero() {
            return Some(VerifyFailure::InvalidRoot(root.expr.clone()));
        }
        let Some(root_val) = eval::constant_value(&root.expr) else {
            return Some(VerifyFailure::InvalidRoot(root.expr.clone()));
        };
        if let Some(constraint) = violated_constraint(ctx.active_domain, var, &root_val) {
            return Some(VerifyFailure::MissingDomainGuard(constraint));
        }
    }
    None
}
fn violated_constraint(domain: &Domain, var: &SymbolId, value: &QuadSurd) -> Option<Constraint> {
    for constraint in &domain.constraints {
        let (expr, kind) = match constraint {
            Constraint::NonZero(expr) => (expr, 0u8),
            Constraint::NonNegative(expr) => (expr, 1u8),
            Constraint::Positive(expr) => (expr, 2u8),
            Constraint::Negative(expr) => (expr, 3u8),
            Constraint::Zero(expr) => (expr, 4u8),
        };
        let sign = eval::eval_expr_at(expr, var, value).and_then(|v| domain_check::surd_sign(&v));
        let satisfied = match kind {
            0 => sign.is_some_and(|s| s != core::cmp::Ordering::Equal),
            1 => sign.is_some_and(|s| s != core::cmp::Ordering::Less),
            2 => sign == Some(core::cmp::Ordering::Greater),
            3 => sign == Some(core::cmp::Ordering::Less),
            _ => sign == Some(core::cmp::Ordering::Equal),
        };
        if !satisfied {
            return Some(constraint.clone());
        }
    }
    None
}

fn check_root_isolation(ctx: &VerificationContext<'_>, degree: u8) -> Option<VerifyFailure> {
    let Some(var) = target_symbol(ctx, ctx.original_problem) else {
        return Some(VerifyFailure::VietaMismatch);
    };
    let Some(roots) = answer_roots(ctx) else {
        return Some(VerifyFailure::VietaMismatch);
    };
    if let Some(failure) = check_roots(ctx, &var, roots) {
        return Some(failure);
    }
    let coefficients = eval::equation_residual(ctx.original_problem)
        .ok()
        .flatten()
        .and_then(|poly| univariate(&poly, &var));
    let Some(coefficients) = coefficients else {
        return Some(VerifyFailure::VietaMismatch);
    };
    match degree {
        1 => check_linear_vieta(&coefficients, roots),
        2 => check_quadratic_vieta(&coefficients, roots),
        _ => Some(VerifyFailure::VietaMismatch),
    }
}

fn check_linear_vieta(
    coefficients: &BTreeMap<u32, QuadSurd>,
    roots: &[Root],
) -> Option<VerifyFailure> {
    if coefficients.keys().any(|degree| *degree > 1) {
        return Some(VerifyFailure::VietaMismatch);
    }
    let a = coefficient(coefficients, 1);
    if a.is_zero() || roots.len() != 1 || roots[0].multiplicity != 1 {
        return Some(VerifyFailure::VietaMismatch);
    }
    let expected = match eval::zero_surd()
        .checked_sub(&coefficient(coefficients, 0))
        .and_then(|value| value.checked_div(&a))
    {
        Ok(value) => value,
        Err(_) => return Some(VerifyFailure::VietaMismatch),
    };
    match eval::constant_value(&roots[0].expr) {
        Some(value) if value == expected => None,
        _ => Some(VerifyFailure::VietaMismatch),
    }
}

fn check_quadratic_vieta(
    coefficients: &BTreeMap<u32, QuadSurd>,
    roots: &[Root],
) -> Option<VerifyFailure> {
    if coefficients.keys().any(|degree| *degree > 2) {
        return Some(VerifyFailure::VietaMismatch);
    }
    let a = coefficient(coefficients, 2);
    if a.is_zero() {
        return Some(VerifyFailure::VietaMismatch);
    }
    let b = coefficient(coefficients, 1);
    let c = coefficient(coefficients, 0);
    if roots
        .iter()
        .map(|root| u32::from(root.multiplicity))
        .sum::<u32>()
        != 2
    {
        return Some(VerifyFailure::VietaMismatch);
    }
    let expected_sum = match eval::zero_surd()
        .checked_sub(&b)
        .and_then(|value| value.checked_div(&a))
    {
        Ok(value) => value,
        Err(_) => return Some(VerifyFailure::VietaMismatch),
    };
    let expected_product = match c.checked_div(&a) {
        Ok(value) => value,
        Err(_) => return Some(VerifyFailure::VietaMismatch),
    };
    let Some((sum, product)) = vieta_totals(roots) else {
        return Some(VerifyFailure::VietaMismatch);
    };
    if sum == expected_sum && product == expected_product {
        None
    } else {
        Some(VerifyFailure::VietaMismatch)
    }
}

pub(crate) fn target_symbol(ctx: &VerificationContext<'_>, expr: &Expr) -> Option<SymbolId> {
    ctx.target_var.cloned().or_else(|| {
        let symbols = expr.free_symbols();
        if symbols.len() == 1 {
            symbols.into_iter().next()
        } else {
            None
        }
    })
}

#[rustfmt::skip]
fn roots_for(ctx: &VerificationContext<'_>, step: &Step, var: &SymbolId) -> Vec<Root> {
    match ctx.answer {
        Some(Answer::RootSet { roots, .. }) => roots.clone(),
        Some(Answer::Expr(expr)) => vec![Root {
            expr: expr.clone(),
            multiplicity: 1,
        }],
        Some(Answer::NoSolution { .. } | Answer::Identity(_) | Answer::IntervalSet { .. }
            | Answer::SystemSolution { .. } | Answer::Conditional { .. }) => Vec::new(),
        None => super::solution::root_from_after(step, var),
    }
}

fn answer_roots<'a>(ctx: &'a VerificationContext<'_>) -> Option<&'a [Root]> {
    match ctx.answer? {
        Answer::RootSet { roots, .. } => Some(roots),
        _ => None,
    }
}
