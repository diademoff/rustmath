//! Independent compositional M4 ODE step verifier.
//!
//! Every accepted step is re-derived from `before` with exact algebra and
//! strict total differentiation; unsupported shapes fail closed.

use crate::ast::{
    Confidence, Constraint, Expr, OdeStepKind, RelOp, Step, StepDetail, SymbolId, VerifyFailure,
};

use super::chain_equiv::chain_equiv;
use super::m4_support::{gate, is_zero, rat_value};
use super::obligations::VerificationContext;
use super::ode_step_exp::check_exp_lift;
use super::ode_step_linear::{apply_linear, basis_pair, linear_ode, ode_rhs};
use super::ode_step_support::{
    add, equivalent, expand_formal_derivs, mul, neg, residual, split_equations, total_diff,
};
use super::{domain_check, trig_equiv};

type Check = Result<Confidence, VerifyFailure>;

/// Entry point for `OdeStep { .. }`.
pub(super) fn check_ode_step(
    ctx: &VerificationContext<'_>,
    step: &Step,
    dependent: &SymbolId,
    independent: &SymbolId,
    kind: &OdeStepKind,
) -> Check {
    gate(ode_step(ctx, step, dependent, independent, kind), step)
}

fn ode_step(
    ctx: &VerificationContext<'_>,
    step: &Step,
    dependent: &SymbolId,
    independent: &SymbolId,
    kind: &OdeStepKind,
) -> Check {
    let (before, after) = equations(step).ok_or(VerifyFailure::OdeMismatch)?;
    let before_residual = residual(&before).ok_or(VerifyFailure::OdeMismatch)?;
    let after_residual = residual(&after).ok_or(VerifyFailure::OdeMismatch)?;
    let result = match kind {
        OdeStepKind::Algebraic { scale } => {
            algebraic(scale.as_ref(), &before_residual, &after_residual, dependent)
        }
        OdeStepKind::IntegratingFactor { mu } => integrating_factor(
            mu,
            &after,
            &before_residual,
            &after_residual,
            dependent,
            independent,
        ),
        OdeStepKind::Separate { divisor } => separate(
            ctx,
            step,
            divisor,
            &before_residual,
            &after_residual,
            dependent,
            independent,
        ),
        OdeStepKind::IntegrateBothSides => {
            integrate_both_sides(&before_residual, &after_residual, dependent, independent)
        }
        OdeStepKind::ExpLift => {
            check_exp_lift(&before_residual, &after_residual, dependent, independent)
        }
        OdeStepKind::CharPolyHomogeneous { y_h } => {
            char_poly(&before, &after, y_h, dependent, independent)
        }
        OdeStepKind::Superposition { y_h, y_p } => {
            superposition(&before, &after, y_h, y_p, dependent, independent)
        }
    };
    result.map(|()| Confidence::Proved)
}

/// Unwraps IVP systems and requires trailing initial conditions to be preserved.
fn equations(step: &Step) -> Option<(Expr, Expr)> {
    let (before, before_conditions) = split_equations(&step.before)?;
    let (after, after_conditions) = split_equations(&step.after)?;
    if before_conditions.len() != after_conditions.len() {
        return None;
    }
    if !before_conditions
        .iter()
        .zip(&after_conditions)
        .all(|(left, right)| chain_equiv(left, right))
    {
        return None;
    }
    Some((before, after))
}

fn equation_sides(expr: &Expr) -> Option<(&Expr, &Expr)> {
    match expr {
        Expr::Rel(RelOp::Eq, left, right) => Some((left, right)),
        _ => None,
    }
}

fn algebraic(
    scale: Option<&Expr>,
    before: &Expr,
    after: &Expr,
    dependent: &SymbolId,
) -> Result<(), VerifyFailure> {
    match scale {
        None if equivalent(before, after, dependent) => Ok(()),
        None => Err(VerifyFailure::OdeMismatch),
        Some(factor)
            if !is_zero(factor)
                && (equivalent(after, &mul(vec![factor.clone(), before.clone()]), dependent)
                    || equivalent(
                        before,
                        &mul(vec![factor.clone(), after.clone()]),
                        dependent,
                    )) =>
        {
            Ok(())
        }
        Some(_) => Err(VerifyFailure::OdeMismatch),
    }
}

fn integrating_factor(
    mu: &Expr,
    after_eq: &Expr,
    before: &Expr,
    after: &Expr,
    dependent: &SymbolId,
    independent: &SymbolId,
) -> Result<(), VerifyFailure> {
    if is_zero(mu) {
        return Err(VerifyFailure::OdeMismatch);
    }
    let scaled_before = mul(vec![mu.clone(), before.clone()]);
    if equivalent(after, &scaled_before, dependent) {
        return Ok(());
    }
    let (left, right) = equation_sides(after_eq).ok_or(VerifyFailure::OdeMismatch)?;
    let Expr::Deriv {
        body,
        var,
        order: 1,
    } = left
    else {
        return Err(VerifyFailure::OdeMismatch);
    };
    if var.as_ref().is_some_and(|v| v != independent) {
        return Err(VerifyFailure::OdeMismatch);
    }
    let derivative = total_diff(body, dependent, independent).ok_or(VerifyFailure::OdeMismatch)?;
    let difference = add(vec![derivative, neg(right.clone())]);
    if equivalent(&difference, &scaled_before, dependent) {
        Ok(())
    } else {
        Err(VerifyFailure::OdeMismatch)
    }
}

fn separate(
    ctx: &VerificationContext<'_>,
    step: &Step,
    divisor: &Expr,
    before: &Expr,
    after: &Expr,
    dependent: &SymbolId,
    independent: &SymbolId,
) -> Result<(), VerifyFailure> {
    if is_zero(divisor) || !nonzero_guard(ctx, step, divisor) {
        return Err(VerifyFailure::OdeMismatch);
    }
    if equivalent(
        &mul(vec![divisor.clone(), after.clone()]),
        before,
        dependent,
    ) {
        return Ok(());
    }
    if contains_integral(after)
        && let Some(differentiated) = total_diff(after, dependent, independent)
        && equivalent(
            &mul(vec![divisor.clone(), differentiated]),
            before,
            dependent,
        )
    {
        return Ok(());
    }
    Err(VerifyFailure::OdeMismatch)
}

fn nonzero_guard(ctx: &VerificationContext<'_>, step: &Step, divisor: &Expr) -> bool {
    if rat_value(divisor).is_some_and(|value| !value.is_zero()) {
        return true;
    }
    let needed = Constraint::NonZero(divisor.clone());
    if domain_check::covers(ctx.active_domain, &needed) {
        return true;
    }
    if let Some(StepDetail::DomainGuards(items)) = &step.detail
        && items.iter().any(|item| match &item.constraint {
            Constraint::NonZero(v) | Constraint::Positive(v) | Constraint::Negative(v) => {
                trig_equiv::equivalent(v, divisor)
            }
            _ => false,
        })
    {
        return true;
    }
    ctx.active_domain
        .constraints
        .iter()
        .any(|constraint| match constraint {
            Constraint::NonZero(value)
            | Constraint::Positive(value)
            | Constraint::Negative(value) => trig_equiv::equivalent(value, divisor),
            _ => false,
        })
}

fn integrate_both_sides(
    before: &Expr,
    after: &Expr,
    dependent: &SymbolId,
    independent: &SymbolId,
) -> Result<(), VerifyFailure> {
    let differentiated =
        total_diff(after, dependent, independent).ok_or(VerifyFailure::OdeMismatch)?;
    let expanded =
        expand_formal_derivs(before, dependent, independent).ok_or(VerifyFailure::OdeMismatch)?;
    if equivalent(&differentiated, &expanded, dependent) {
        return Ok(());
    }
    if contains_integral(&expanded)
        && let Some(before_differentiated) = total_diff(&expanded, dependent, independent)
        && !is_zero(&before_differentiated)
        && (equivalent(&differentiated, &before_differentiated, dependent)
            || equivalent(&differentiated, &neg(before_differentiated), dependent))
    {
        return Ok(());
    }
    Err(VerifyFailure::OdeMismatch)
}

fn char_poly(
    before: &Expr,
    after: &Expr,
    y_h: &Expr,
    dependent: &SymbolId,
    independent: &SymbolId,
) -> Result<(), VerifyFailure> {
    let ode = linear_ode(before, dependent, independent).ok_or(VerifyFailure::OdeMismatch)?;
    if !is_zero(ode_rhs(&ode)) {
        return Err(VerifyFailure::OdeMismatch);
    }
    let applied =
        apply_linear(&ode, y_h, dependent, independent).ok_or(VerifyFailure::OdeMismatch)?;
    if !is_zero(&applied) {
        return Err(VerifyFailure::OdeMismatch);
    }
    basis_pair(y_h, dependent, independent).ok_or(VerifyFailure::OdeMismatch)?;
    relation_matches(after, y_h, dependent)
}

fn superposition(
    before: &Expr,
    after: &Expr,
    y_h: &Expr,
    y_p: &Expr,
    dependent: &SymbolId,
    independent: &SymbolId,
) -> Result<(), VerifyFailure> {
    if y_p.free_symbols().contains(dependent) {
        return Err(VerifyFailure::OdeMismatch);
    }
    let ode = linear_ode(before, dependent, independent).ok_or(VerifyFailure::OdeMismatch)?;
    let homogeneous =
        apply_linear(&ode, y_h, dependent, independent).ok_or(VerifyFailure::OdeMismatch)?;
    if !is_zero(&homogeneous) {
        return Err(VerifyFailure::OdeMismatch);
    }
    basis_pair(y_h, dependent, independent).ok_or(VerifyFailure::OdeMismatch)?;
    let particular =
        apply_linear(&ode, y_p, dependent, independent).ok_or(VerifyFailure::OdeMismatch)?;
    if !equivalent(&particular, ode_rhs(&ode), dependent) {
        return Err(VerifyFailure::OdeMismatch);
    }
    relation_matches(after, &add(vec![y_h.clone(), y_p.clone()]), dependent)
}

fn relation_matches(after: &Expr, value: &Expr, dependent: &SymbolId) -> Result<(), VerifyFailure> {
    let relation = Expr::rel(RelOp::Eq, Expr::Symbol(dependent.clone()), value.clone());
    if chain_equiv(after, &relation) {
        Ok(())
    } else {
        Err(VerifyFailure::OdeMismatch)
    }
}

fn contains_integral(expr: &Expr) -> bool {
    matches!(expr, Expr::Integral { .. }) || expr.any_child(contains_integral)
}
