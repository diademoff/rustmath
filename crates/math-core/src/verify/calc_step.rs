//! Compositional M3 step verifiers.
//!
//! Each checker proves one transformation without calling the engine: `DerivStep`
//! lowers formal derivatives, `IntegralStep` differentiates both sides (or
//! unfolds a substitution), `FtcEvalBar` matches an evaluation bar, and
//! `LimitStep` proves an algebraic, L'Hôpital, substitution or `exp/log` rewrite.

use std::collections::BTreeSet;

use crate::ast::{Confidence, Expr, IntegralSubst, LimitStepKind, Step, SymbolId, VerifyFailure};

use super::calc_step_limit::{
    limit_algebraic, limit_exp_log, limit_lhopital, limit_subst, point_equiv,
};
use super::calc_step_support::{
    check_equiv, collect_deriv_guards, collect_outside_integrals, differentiate_integrals,
    evaluate_bar, has_indefinite_integral, integral_var, lower_derivatives, normalize_ln_abs,
    original_integrand, substitute,
};
use super::calc_support::{Ctx, resolve_var};
use super::domain_check;
use super::domain_check_imply::{covers_set, reject_unsatisfiable_const};
use super::{diff, numeric_interval as numeric, trig_equiv};

type StepResult = Result<Confidence, VerifyFailure>;

/// Verifies one symbolic differentiation step.
pub(crate) fn check_deriv_step(ctx: &Ctx<'_>, step: &Step) -> StepResult {
    let base_set = ctx.active_domain.base_set;
    reject_unsatisfiable_const(&step.before, base_set)?;
    let before = lower_derivatives(&step.before, ctx)?;
    let after = lower_derivatives(&step.after, ctx)?;
    let mut required = BTreeSet::new();
    collect_deriv_guards(&step.before, &mut required);
    domain_check::collect_required(&before, base_set, &mut required);
    domain_check::collect_required(&after, base_set, &mut required);
    covers_set(ctx.active_domain, &required)?;
    if check_equiv(ctx, &before, &after) {
        Ok(Confidence::Proved)
    } else {
        Err(VerifyFailure::DerivativeMismatch)
    }
}

/// Verifies one symbolic integration step.
pub(crate) fn check_integral_step(
    ctx: &Ctx<'_>,
    step: &Step,
    subst: Option<&IntegralSubst>,
) -> StepResult {
    reject_unsatisfiable_const(&step.before, ctx.active_domain.base_set)?;
    match subst {
        None => check_integral_derivative(ctx, step),
        Some(IntegralSubst::Forward { var, expr }) => check_forward_subst(ctx, step, var, expr),
        Some(IntegralSubst::Backward { var, expr }) => check_backward_subst(ctx, step, var, expr),
    }
}

/// Verifies the terminal back-substitution step `F(u) -> F(g(x))`.
pub(crate) fn check_antiderivative_back_subst(
    ctx: &Ctx<'_>,
    step: &Step,
    var: &SymbolId,
    expr: &Expr,
) -> StepResult {
    let base_set = ctx.active_domain.base_set;
    reject_unsatisfiable_const(&step.before, base_set)?;
    let substituted = normalize_ln_abs(ctx, &substitute(&step.before, var, expr, 0));
    let normalized_after = normalize_ln_abs(ctx, &step.after);
    if !check_equiv(ctx, &substituted, &normalized_after) {
        return Err(VerifyFailure::AntiderivativeMismatch);
    }
    let (integrand, x_var) =
        original_integrand(ctx).ok_or(VerifyFailure::AntiderivativeMismatch)?;
    let derivative = diff::differentiate(&step.after, &x_var)
        .map_err(|_| VerifyFailure::AntiderivativeMismatch)?;
    if !trig_equiv::equivalent(&derivative, &integrand) {
        return Err(VerifyFailure::AntiderivativeMismatch);
    }
    let mut required = BTreeSet::new();
    domain_check::collect_required(&step.after, base_set, &mut required);
    covers_set(ctx.active_domain, &required)?;
    Ok(Confidence::Proved)
}

/// Verifies the FTC evaluation-bar transition.
pub(crate) fn check_ftc_eval_bar(ctx: &Ctx<'_>, step: &Step) -> StepResult {
    reject_unsatisfiable_const(&step.before, ctx.active_domain.base_set)?;
    match (&step.before, &step.after) {
        (Expr::Integral { .. }, Expr::EvalBar { .. }) => ftc_integral_to_bar(ctx, step),
        (Expr::EvalBar { .. }, after) => ftc_bar_to_value(ctx, &step.before, after),
        _ => Err(VerifyFailure::DefiniteIntegralMismatch),
    }
}

fn ftc_integral_to_bar(ctx: &Ctx<'_>, step: &Step) -> StepResult {
    let Expr::Integral {
        body,
        var,
        bounds: Some((lower, upper)),
    } = &step.before
    else {
        return Err(VerifyFailure::DefiniteIntegralMismatch);
    };
    let Expr::EvalBar {
        body: primitive,
        var: bar_var,
        lower: bar_lower,
        upper: bar_upper,
    } = &step.after
    else {
        return Err(VerifyFailure::DefiniteIntegralMismatch);
    };
    if !point_equiv(lower, bar_lower) || !point_equiv(upper, bar_upper) {
        return Err(VerifyFailure::DefiniteIntegralMismatch);
    }
    let x_var =
        resolve_var(var.as_ref(), body, ctx).ok_or(VerifyFailure::DefiniteIntegralMismatch)?;
    let resolved_bar = resolve_var(bar_var.as_ref(), primitive, ctx)
        .ok_or(VerifyFailure::DefiniteIntegralMismatch)?;
    if resolved_bar != x_var {
        return Err(VerifyFailure::DefiniteIntegralMismatch);
    }
    if is_finite(lower)
        && is_finite(upper)
        && (numeric::has_interior_discontinuity_for(body, &x_var, lower, upper)
            || numeric::has_interior_discontinuity_for(primitive, &x_var, lower, upper))
    {
        return Err(VerifyFailure::DefiniteIntegralDiscontinuity);
    }
    let derivative = diff::differentiate(primitive, &x_var)
        .map_err(|_| VerifyFailure::DefiniteIntegralMismatch)?;
    if trig_equiv::equivalent(&derivative, body) {
        Ok(Confidence::Proved)
    } else {
        Err(VerifyFailure::DefiniteIntegralMismatch)
    }
}

fn ftc_bar_to_value(ctx: &Ctx<'_>, before: &Expr, after: &Expr) -> StepResult {
    let Expr::EvalBar {
        body,
        var,
        lower,
        upper,
    } = before
    else {
        return Err(VerifyFailure::DefiniteIntegralMismatch);
    };
    if !is_finite(lower) || !is_finite(upper) {
        return Err(VerifyFailure::DefiniteIntegralMismatch);
    }
    let base_set = ctx.active_domain.base_set;
    let x_var =
        resolve_var(var.as_ref(), body, ctx).ok_or(VerifyFailure::DefiniteIntegralMismatch)?;
    let evaluated = evaluate_bar(body, &x_var, lower, upper);
    reject_unsatisfiable_const(&evaluated, base_set)?;
    let mut required = BTreeSet::new();
    domain_check::collect_required(&evaluated, base_set, &mut required);
    domain_check::collect_required(after, base_set, &mut required);
    covers_set(ctx.active_domain, &required)?;
    if check_equiv(ctx, &evaluated, after) {
        Ok(Confidence::Proved)
    } else {
        Err(VerifyFailure::DefiniteIntegralMismatch)
    }
}

/// Verifies one symbolic limit transformation.
pub(crate) fn check_limit_step(ctx: &Ctx<'_>, step: &Step, kind: &LimitStepKind) -> StepResult {
    reject_unsatisfiable_const(&step.before, ctx.active_domain.base_set)?;
    match kind {
        LimitStepKind::Algebraic => limit_algebraic(ctx, step),
        LimitStepKind::LHopital => limit_lhopital(ctx, step),
        LimitStepKind::Subst { var, expr } => limit_subst(ctx, step, var, expr),
        LimitStepKind::ExpLogLift => limit_exp_log(ctx, step),
    }
}

fn check_integral_derivative(ctx: &Ctx<'_>, step: &Step) -> StepResult {
    let var = integral_var(&step.before, ctx)
        .or_else(|| integral_var(&step.after, ctx))
        .or_else(|| ctx.target_var.cloned())
        .ok_or(VerifyFailure::AntiderivativeMismatch)?;
    let d_before = differentiate_integrals(&step.before, &var, ctx)?;
    let d_after = differentiate_integrals(&step.after, &var, ctx)?;
    if check_equiv(ctx, &d_before, &d_after) {
        Ok(Confidence::Proved)
    } else {
        Err(VerifyFailure::AntiderivativeMismatch)
    }
}

fn check_forward_subst(ctx: &Ctx<'_>, step: &Step, u: &SymbolId, g: &Expr) -> StepResult {
    if g.free_symbols().contains(u) {
        return Err(VerifyFailure::AntiderivativeMismatch);
    }
    let x_var = integral_var(&step.before, ctx).ok_or(VerifyFailure::AntiderivativeMismatch)?;
    if integral_var(&step.after, ctx).as_ref() != Some(u) {
        return Err(VerifyFailure::AntiderivativeMismatch);
    }
    if x_var != *u && contains_free_in_integral(&step.after, u, &x_var, ctx) {
        return Err(VerifyFailure::AntiderivativeMismatch);
    }
    let mut outside = BTreeSet::new();
    collect_outside_integrals(&step.after, &mut outside);
    if outside.contains(u) {
        return Err(VerifyFailure::AntiderivativeMismatch);
    }
    let jacobian =
        diff::differentiate(g, &x_var).map_err(|_| VerifyFailure::AntiderivativeMismatch)?;
    let unfolded = unfold_substitution(&step.after, u, &x_var, g, &jacobian, ctx)?;
    compare_unfolded(ctx, &step.before, &unfolded, &x_var)
}

fn check_backward_subst(ctx: &Ctx<'_>, step: &Step, u: &SymbolId, g: &Expr) -> StepResult {
    if g.free_symbols().contains(u) {
        return Err(VerifyFailure::AntiderivativeMismatch);
    }
    if !has_indefinite_integral(&step.before) {
        let substituted = substitute(&step.before, u, g, 0);
        let mut required = BTreeSet::new();
        domain_check::collect_required(&substituted, ctx.active_domain.base_set, &mut required);
        domain_check::collect_required(&step.after, ctx.active_domain.base_set, &mut required);
        covers_set(ctx.active_domain, &required)?;
        return if check_equiv(ctx, &substituted, &step.after) {
            Ok(Confidence::Proved)
        } else {
            Err(VerifyFailure::AntiderivativeMismatch)
        };
    }
    let x_var = integral_var(&step.after, ctx)
        .or_else(|| ctx.target_var.cloned())
        .ok_or(VerifyFailure::AntiderivativeMismatch)?;
    let mut outside = BTreeSet::new();
    collect_outside_integrals(&step.before, &mut outside);
    if outside.contains(u) {
        return Err(VerifyFailure::AntiderivativeMismatch);
    }
    let jacobian =
        diff::differentiate(g, &x_var).map_err(|_| VerifyFailure::AntiderivativeMismatch)?;
    let unfolded = unfold_substitution(&step.before, u, &x_var, g, &jacobian, ctx)?;
    compare_unfolded(ctx, &unfolded, &step.after, &x_var)
}

fn compare_unfolded(
    ctx: &Ctx<'_>,
    lhs_expr: &Expr,
    rhs_expr: &Expr,
    x_var: &SymbolId,
) -> StepResult {
    let d_lhs = differentiate_integrals(lhs_expr, x_var, ctx)?;
    let d_rhs = differentiate_integrals(rhs_expr, x_var, ctx)?;
    let mut required = BTreeSet::new();
    domain_check::collect_required(&d_lhs, ctx.active_domain.base_set, &mut required);
    domain_check::collect_required(&d_rhs, ctx.active_domain.base_set, &mut required);
    covers_set(ctx.active_domain, &required)?;
    if check_equiv(ctx, &d_lhs, &d_rhs) {
        Ok(Confidence::Proved)
    } else {
        Err(VerifyFailure::AntiderivativeMismatch)
    }
}

fn is_finite(expr: &Expr) -> bool {
    !expr.is_pos_infinity() && !expr.is_neg_infinity()
}

fn contains_free_in_integral(
    expr: &Expr,
    u: &SymbolId,
    forbidden: &SymbolId,
    ctx: &Ctx<'_>,
) -> bool {
    if let Expr::Integral {
        body,
        var,
        bounds: None,
    } = expr
        && resolve_var(var.as_ref(), body, ctx).as_ref() == Some(u)
    {
        return body.free_symbols().contains(forbidden);
    }
    expr.any_child(|child| contains_free_in_integral(child, u, forbidden, ctx))
}

fn unfold_substitution(
    expr: &Expr,
    u: &SymbolId,
    x_var: &SymbolId,
    g: &Expr,
    jacobian: &Expr,
    ctx: &Ctx<'_>,
) -> Result<Expr, VerifyFailure> {
    match expr {
        Expr::Integral {
            body,
            var,
            bounds: None,
        } if resolve_var(var.as_ref(), body, ctx).as_ref() == Some(u) => {
            let lifted = Expr::mul(vec![substitute(body, u, g, 0), jacobian.clone()]);
            Ok(Expr::integral(lifted, Some(x_var.clone()), None))
        }
        Expr::Add(items) => Ok(Expr::add(
            items
                .iter()
                .map(|i| unfold_substitution(i, u, x_var, g, jacobian, ctx))
                .collect::<Result<Vec<_>, _>>()?,
        )),
        Expr::Mul(items) => Ok(Expr::mul(
            items
                .iter()
                .map(|i| unfold_substitution(i, u, x_var, g, jacobian, ctx))
                .collect::<Result<Vec<_>, _>>()?,
        )),
        other => Ok(other.clone()),
    }
}
