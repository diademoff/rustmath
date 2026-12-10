//! Limit-specific helpers for the compositional M3 step verifiers.

use std::cmp::Ordering;
use std::collections::BTreeSet;

use crate::ast::{
    Answer, BaseSet, Confidence, Constraint, DivergenceKind, Domain, Expr, FuncKind, LimitDir,
    MathConst, Step, SymbolId, VerifyFailure,
};

use super::calc_step_support::{check_equiv, is_zero, substitute};
use super::calc_support::{Ctx, resolve_var};
use super::domain_check_imply::covers_set;
use super::{diff, domain_check, exact_eval, limit_infinity, trig_equiv, trig_equiv_radicals};

/// Exact equality of finite or signed-infinite limit points.
pub(crate) fn point_equiv(left: &Expr, right: &Expr) -> bool {
    if left.is_pos_infinity() || right.is_pos_infinity() {
        return left.is_pos_infinity() && right.is_pos_infinity();
    }
    if left.is_neg_infinity() || right.is_neg_infinity() {
        return left.is_neg_infinity() && right.is_neg_infinity();
    }
    trig_equiv::equivalent(left, right)
}

pub(crate) fn limit_algebraic(ctx: &Ctx<'_>, step: &Step) -> Result<Confidence, VerifyFailure> {
    let (before_body, before_var, before_point, before_dir) = limit_fields(&step.before, ctx)?;
    let (after_body, after_var, after_point, after_dir) = limit_fields(&step.after, ctx)?;
    if before_var != after_var
        || before_dir != after_dir
        || !point_equiv(&before_point, &after_point)
    {
        return Err(VerifyFailure::LimitMismatch);
    }
    if check_equiv(ctx, &before_body, &after_body) {
        return Ok(Confidence::Proved);
    }
    let is_inf = before_point.is_pos_infinity() || before_point.is_neg_infinity();
    let local = local_positive_radicands(
        ctx.active_domain,
        &[&before_body, &after_body],
        &before_var,
        &before_point,
    );
    if (!is_inf
        || (denominators_nonzero_at_infinity(&before_body, &before_var, &before_point)
            && denominators_nonzero_at_infinity(&after_body, &before_var, &before_point)))
        && trig_equiv_radicals::equivalent_with_radicals(
            &before_body,
            &after_body,
            &local,
            local.base_set,
        )
    {
        return Ok(Confidence::Proved);
    }
    Err(VerifyFailure::LimitMismatch)
}

pub(crate) fn limit_lhopital(ctx: &Ctx<'_>, step: &Step) -> Result<Confidence, VerifyFailure> {
    if matches!(
        ctx.answer,
        Some(Answer::Diverges {
            kind: DivergenceKind::DoesNotExist
        })
    ) {
        return Err(VerifyFailure::LimitMismatch);
    }
    let (body, var, point, dir) = limit_fields(&step.before, ctx)?;
    let (after_body, after_var, after_point, after_dir) = limit_fields(&step.after, ctx)?;
    if var != after_var || dir != after_dir || !point_equiv(&point, &after_point) {
        return Err(VerifyFailure::LimitMismatch);
    }
    let (num, den) = limit_infinity::split_quotient(&body).ok_or(VerifyFailure::LimitMismatch)?;
    if !indeterminate(&num, &den, &var, &point) {
        return Err(VerifyFailure::LimitMismatch);
    }
    let top = diff::differentiate(&num, &var).map_err(|_| VerifyFailure::LimitMismatch)?;
    let bottom = diff::differentiate(&den, &var).map_err(|_| VerifyFailure::LimitMismatch)?;
    if is_zero(&bottom) {
        return Err(VerifyFailure::LimitMismatch);
    }
    let quotient = Expr::mul(vec![top, Expr::pow(bottom, Expr::int(-1))]);
    if check_equiv(ctx, &quotient, &after_body) {
        Ok(Confidence::Proved)
    } else {
        Err(VerifyFailure::LimitMismatch)
    }
}

pub(crate) fn limit_subst(
    ctx: &Ctx<'_>,
    step: &Step,
    var: &SymbolId,
    g: &Expr,
) -> Result<Confidence, VerifyFailure> {
    let (before_body, before_var, before_point, before_dir) = limit_fields(&step.before, ctx)?;
    let (after_body, after_var, after_point, after_dir) = limit_fields(&step.after, ctx)?;
    if before_dir != after_dir || after_var != *var {
        return Err(VerifyFailure::LimitMismatch);
    }
    if !g.free_symbols().contains(&before_var)
        || (*var != before_var && g.free_symbols().contains(var))
        || (*var != before_var && after_body.free_symbols().contains(&before_var))
        || after_point.free_symbols().contains(var)
        || after_point.free_symbols().contains(&before_var)
    {
        return Err(VerifyFailure::LimitMismatch);
    }
    let body = substitute(&after_body, var, g, 0);
    let point_ok = if before_point.is_pos_infinity() || before_point.is_neg_infinity() {
        limit_infinity::value_matches(g, &before_var, &before_point, &after_point)
    } else {
        let mapped = domain_check::substitute_expr(g, &before_var, &before_point);
        point_equiv(&mapped, &after_point)
    };
    if point_ok && check_equiv(ctx, &body, &before_body) {
        Ok(Confidence::Proved)
    } else {
        Err(VerifyFailure::LimitMismatch)
    }
}

pub(crate) fn limit_exp_log(ctx: &Ctx<'_>, step: &Step) -> Result<Confidence, VerifyFailure> {
    let (before_body, before_var, before_point, before_dir) = limit_fields(&step.before, ctx)?;
    let Expr::Pow(base, inner) = &step.after else {
        return Err(VerifyFailure::LimitMismatch);
    };
    if !matches!(base.as_ref(), Expr::Const(MathConst::E)) {
        return Err(VerifyFailure::LimitMismatch);
    }
    let (inner_body, inner_var, inner_point, inner_dir) = limit_fields(inner, ctx)?;
    if before_var != inner_var
        || before_dir != inner_dir
        || !point_equiv(&before_point, &inner_point)
    {
        return Err(VerifyFailure::LimitMismatch);
    }
    let Expr::Pow(f, g) = &before_body else {
        return Err(VerifyFailure::LimitMismatch);
    };
    if !base_positive_near_point(ctx, f, &before_var, &before_point) {
        return Err(VerifyFailure::LimitMismatch);
    }
    let expected = Expr::mul(vec![g.as_ref().clone(), Expr::ln(f.as_ref().clone())]);
    if check_equiv(ctx, &expected, &inner_body) {
        Ok(Confidence::Proved)
    } else {
        Err(VerifyFailure::LimitMismatch)
    }
}

fn base_positive_near_point(ctx: &Ctx<'_>, base: &Expr, var: &SymbolId, point: &Expr) -> bool {
    let mut required = BTreeSet::new();
    required.insert(Constraint::Positive(base.clone()));
    if covers_set(ctx.active_domain, &required).is_ok() {
        return true;
    }
    if point.is_pos_infinity() || point.is_neg_infinity() {
        if limit_infinity::finite_rational_at_infinity(base, var, point)
            .is_some_and(|value| value.is_positive())
        {
            return true;
        }
        return matches!(
            limit_infinity::classify_at_infinity(base, var, point),
            Some(super::limit_infinity_class::InfinityClass::Positive)
        );
    }
    let value = domain_check::substitute_expr(base, var, point);
    exact_eval::constant_expr_value(&value)
        .is_some_and(|surd| surd.sign_real().ok() == Some(Ordering::Greater))
        || super::limit_taylor::laurent_limit_matches(base, var, point, &Expr::int(1))
}

fn local_positive_radicands(
    base: &Domain,
    exprs: &[&Expr],
    var: &SymbolId,
    point: &Expr,
) -> Domain {
    let mut local = base.clone();
    if !matches!(local.base_set, BaseSet::Real | BaseSet::Integer) {
        return local;
    }
    for expr in exprs {
        collect_positive_radicands(expr, var, point, &mut local);
    }
    local
}

fn collect_positive_radicands(expr: &Expr, var: &SymbolId, point: &Expr, out: &mut Domain) {
    if let Expr::Func(FuncKind::Sqrt, args) = expr
        && let [radicand] = args.as_slice()
    {
        let positive = if point.is_pos_infinity() || point.is_neg_infinity() {
            limit_infinity::classify_at_infinity(radicand, var, point)
                == Some(super::limit_infinity_class::InfinityClass::Positive)
                || limit_infinity::finite_rational_at_infinity(radicand, var, point)
                    .is_some_and(|value| value.is_positive())
        } else {
            let at_point = domain_check::substitute_expr(radicand, var, point);
            exact_eval::constant_expr_value(&at_point)
                .is_some_and(|surd| surd.sign_real().ok() == Some(Ordering::Greater))
        };
        if positive {
            out.insert(Constraint::NonNegative(radicand.clone()));
        }
    }
    let _ = expr.any_child(|child| {
        collect_positive_radicands(child, var, point, out);
        false
    });
}

/// Ensures no negative-power denominator factor vanishes asymptotically near `±inf`.
fn denominators_nonzero_at_infinity(expr: &Expr, var: &SymbolId, point: &Expr) -> bool {
    if let Expr::Pow(base, exponent) = expr
        && exact_eval::constant_rational(exponent).is_some_and(|val| val.is_negative())
    {
        let nonzero = matches!(
            limit_infinity::classify_at_infinity(base, var, point),
            Some(
                super::limit_infinity_class::InfinityClass::Positive
                    | super::limit_infinity_class::InfinityClass::Negative
            )
        ) || limit_infinity::finite_rational_at_infinity(base, var, point)
            .is_some_and(|val| !val.is_zero());
        if !nonzero {
            return false;
        }
    }
    !expr.any_child(|child| !denominators_nonzero_at_infinity(child, var, point))
}

fn limit_fields(
    expr: &Expr,
    ctx: &Ctx<'_>,
) -> Result<(Expr, SymbolId, Expr, LimitDir), VerifyFailure> {
    let Expr::Limit {
        body,
        var,
        point,
        dir,
    } = expr
    else {
        return Err(VerifyFailure::LimitMismatch);
    };
    let var = resolve_var(var.as_ref(), body, ctx).ok_or(VerifyFailure::LimitMismatch)?;
    Ok((body.as_ref().clone(), var, point.as_ref().clone(), *dir))
}

fn indeterminate(num: &Expr, den: &Expr, var: &SymbolId, point: &Expr) -> bool {
    if point.is_pos_infinity() || point.is_neg_infinity() {
        return limit_infinity::grows_at_infinity(num, var, point)
            && limit_infinity::grows_at_infinity(den, var, point);
    }
    let top = domain_check::substitute_expr(num, var, point);
    let bottom = domain_check::substitute_expr(den, var, point);
    is_zero(&top) && is_zero(&bottom)
}
