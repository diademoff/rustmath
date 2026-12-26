//! Shared context extraction for the M3 calculus obligation checkers.

#![forbid(unsafe_code)]

use super::obligations::VerificationContext;
use crate::ast::{Answer, DivergenceKind, Expr, LimitDir, Step, SymbolId};

pub(crate) type Ctx<'a> = VerificationContext<'a>;

pub(crate) fn derivative_parts(ctx: &Ctx<'_>, step: &Step) -> Option<(Expr, SymbolId, u8)> {
    let node = if matches!(ctx.original_problem, Expr::Deriv { .. }) {
        ctx.original_problem
    } else {
        &step.before
    };
    match node {
        Expr::Deriv { body, var, order } => Some((
            body.as_ref().clone(),
            resolve_var(var.as_ref(), body, ctx)?,
            *order,
        )),
        other => Some((other.clone(), resolve_var(None, other, ctx)?, 1)),
    }
}

pub(crate) fn resolve_var(
    explicit: Option<&SymbolId>,
    body: &Expr,
    ctx: &Ctx<'_>,
) -> Option<SymbolId> {
    explicit
        .cloned()
        .or_else(|| ctx.target_var.cloned())
        .or_else(|| {
            let mut symbols = body.free_symbols();
            (symbols.len() == 1).then(|| symbols.pop_first()).flatten()
        })
}

pub(crate) fn integrand_parts(ctx: &Ctx<'_>, step: &Step) -> Option<(Expr, SymbolId)> {
    let expr = match ctx.original_problem {
        Expr::Integral { bounds: None, .. } => ctx.original_problem,
        _ => match &step.before {
            Expr::Integral { bounds: None, .. } => &step.before,
            other => other,
        },
    };
    match expr {
        Expr::Integral { body, var, .. } => {
            Some((body.as_ref().clone(), resolve_var(var.as_ref(), body, ctx)?))
        }
        other => Some((other.clone(), resolve_var(None, other, ctx)?)),
    }
}

pub(crate) fn witness_antiderivative(step: &Step) -> Option<Expr> {
    step.args.first().cloned()
}

/// True when the integrand is singular at `point`.
pub(crate) fn endpoint_singular(body: &Expr, var: &crate::ast::SymbolId, point: &Expr) -> bool {
    super::numeric_eval::numeric_value(point).is_none_or(|value| {
        if matches!(
            super::numeric_eval::eval_at(body, var, value),
            Some(result) if result.abs() <= 1e7
        ) {
            return false;
        }
        let sub = super::domain_check::substitute_expr(body, var, point);
        let norm = super::calc_deriv_equiv::normalize_real(&sub);
        !matches!(super::numeric_eval::numeric_value(&norm), Some(result) if result.abs() <= 1e7)
    })
}

/// Reads the primitive out of an `EvalBar` side when no witness is given.
pub(crate) fn eval_bar_primitive(step: &Step) -> Option<Expr> {
    match (&step.before, &step.after) {
        (Expr::EvalBar { body, .. }, _) | (_, Expr::EvalBar { body, .. }) => {
            Some(body.as_ref().clone())
        }
        _ => None,
    }
}

pub(crate) struct LimitParts {
    pub(crate) body: Expr,
    pub(crate) var: SymbolId,
    pub(crate) point: Expr,
    pub(crate) dir: LimitDir,
}

pub(crate) fn limit_parts(ctx: &Ctx<'_>, step: &Step) -> Option<LimitParts> {
    let has_sum = |e: &Expr| -> bool {
        fn walk(n: &Expr) -> bool {
            matches!(n, Expr::Sum { .. }) || n.any_child(walk)
        }
        walk(e)
    };
    let expr = if matches!(ctx.original_problem, Expr::Limit { .. })
        && !(has_sum(ctx.original_problem)
            && matches!(step.before, Expr::Limit { .. })
            && !has_sum(&step.before))
    {
        ctx.original_problem
    } else if matches!(step.before, Expr::Limit { .. }) {
        &step.before
    } else {
        return None;
    };
    let Expr::Limit {
        body,
        var,
        point,
        dir,
    } = expr
    else {
        return None;
    };
    Some(LimitParts {
        body: body.as_ref().clone(),
        var: resolve_var(var.as_ref(), body, ctx)?,
        point: point.as_ref().clone(),
        dir: *dir,
    })
}

pub(crate) struct IntegralParts {
    pub(crate) body: Expr,
    pub(crate) var: SymbolId,
    pub(crate) lower: Expr,
    pub(crate) upper: Expr,
}

pub(crate) fn integral_parts(ctx: &Ctx<'_>, step: &Step) -> Option<IntegralParts> {
    let expr = match ctx.original_problem {
        Expr::Integral {
            bounds: Some(_), ..
        } => ctx.original_problem,
        _ => match &step.before {
            Expr::Integral {
                bounds: Some(_), ..
            } => &step.before,
            _ => return None,
        },
    };
    let Expr::Integral {
        body,
        var,
        bounds: Some((lower, upper)),
    } = expr
    else {
        return None;
    };
    Some(IntegralParts {
        body: body.as_ref().clone(),
        var: resolve_var(var.as_ref(), body, ctx)?,
        lower: lower.as_ref().clone(),
        upper: upper.as_ref().clone(),
    })
}

pub(crate) enum IntegralClaim {
    Value(Expr),
    Diverges(DivergenceKind),
}

pub(crate) fn integral_claim(ctx: &Ctx<'_>, step: &Step) -> Option<IntegralClaim> {
    match ctx.answer {
        Some(Answer::Diverges { kind }) => Some(IntegralClaim::Diverges(*kind)),
        _ => Some(IntegralClaim::Value(step.after.clone())),
    }
}
