//! Shared AST helpers for the compositional M3 step verifiers.

use std::collections::BTreeSet;

use crate::ast::{Constraint, Expr, FuncKind, SymbolId, VerifyFailure};

use super::calc_support::{Ctx, resolve_var};
use super::domain_check;
use super::domain_check_imply::covers_set;
use super::{diff, eval, trig_equiv, trig_equiv_radicals};

/// Proves equivalence, allowing sound even-radical and Puiseux-power reduction on `R`.
pub(crate) fn check_equiv(ctx: &Ctx<'_>, a: &Expr, b: &Expr) -> bool {
    if ctx.active_domain.base_set == crate::ast::BaseSet::Complex {
        return eval::eval_diff_is_zero_in(a, b, ctx.active_domain.base_set);
    }
    trig_equiv::equivalent(a, b)
        || trig_equiv_radicals::equivalent_with_radicals(
            a,
            b,
            ctx.active_domain,
            ctx.active_domain.base_set,
        )
        || super::trig_equiv_norm::puiseux_equiv(a, b)
        || super::calc_deriv_terms::rational_puiseux_equiv(a, b, ctx.active_domain)
        || super::calc_deriv_equiv::equivalent_in_domain(a, b, ctx.active_domain)
        || super::log_normal::identity_under(a, b, ctx.active_domain)
}

pub(crate) fn is_zero(expr: &Expr) -> bool {
    eval::eval_diff_is_zero(expr, &Expr::int(0)) || trig_equiv::equivalent(expr, &Expr::int(0))
}

/// Collects differentiability guards (`NonZero(u)` for `abs(u)` / `sign(u)`) inside `Deriv` bodies.
pub(crate) fn collect_deriv_guards(expr: &Expr, out: &mut BTreeSet<Constraint>) {
    match expr {
        Expr::Deriv { body, .. } => collect_body_diff_guards(body, out),
        _ => {
            let _ = expr.any_child(|child| {
                collect_deriv_guards(child, out);
                false
            });
        }
    }
}

fn collect_body_diff_guards(expr: &Expr, out: &mut BTreeSet<Constraint>) {
    if let Expr::Func(FuncKind::Abs | FuncKind::Sign, args) = expr
        && let [arg] = args.as_slice()
    {
        out.insert(Constraint::NonZero(arg.clone()));
    }
    let _ = expr.any_child(|child| {
        collect_body_diff_guards(child, out);
        false
    });
}

/// Replaces every formal derivative in `expr` by its independent value.
pub(crate) fn lower_derivatives(expr: &Expr, ctx: &Ctx<'_>) -> Result<Expr, VerifyFailure> {
    match expr {
        Expr::Deriv { body, var, order } => {
            let resolved =
                resolve_var(var.as_ref(), body, ctx).ok_or(VerifyFailure::DerivativeMismatch)?;
            let inner = lower_derivatives(body, ctx)?;
            diff::differentiate_n(&inner, &resolved, *order)
                .map_err(|_| VerifyFailure::DerivativeMismatch)
        }
        Expr::Add(items) => Ok(Expr::add(lower_list(items, ctx)?)),
        Expr::Mul(items) => Ok(Expr::mul(lower_list(items, ctx)?)),
        Expr::Pow(base, exponent) => Ok(Expr::pow(
            lower_derivatives(base, ctx)?,
            lower_derivatives(exponent, ctx)?,
        )),
        Expr::Func(kind, args) => Ok(Expr::func(*kind, lower_list(args, ctx)?)),
        Expr::Rel(op, left, right) => Ok(Expr::rel(
            *op,
            lower_derivatives(left, ctx)?,
            lower_derivatives(right, ctx)?,
        )),
        other => Ok(other.clone()),
    }
}

fn lower_list(items: &[Expr], ctx: &Ctx<'_>) -> Result<Vec<Expr>, VerifyFailure> {
    items
        .iter()
        .map(|item| lower_derivatives(item, ctx))
        .collect()
}

/// Differentiates `expr` treating `∫ f dx` as its integrand.
pub(crate) fn differentiate_integrals(
    expr: &Expr,
    var: &SymbolId,
    ctx: &Ctx<'_>,
) -> Result<Expr, VerifyFailure> {
    match expr {
        Expr::Integral {
            body,
            var: ivar,
            bounds,
        } => {
            let resolved = resolve_var(ivar.as_ref(), body, ctx)
                .ok_or(VerifyFailure::AntiderivativeMismatch)?;
            match bounds {
                None if resolved == *var => Ok(body.as_ref().clone()),
                None if body.free_symbols().contains(var) => {
                    Err(VerifyFailure::AntiderivativeMismatch)
                }
                None => Ok(Expr::int(0)),
                Some((lower, upper)) => {
                    if lower.free_symbols().contains(var)
                        || upper.free_symbols().contains(var)
                        || body.free_symbols().contains(var)
                    {
                        Err(VerifyFailure::AntiderivativeMismatch)
                    } else {
                        Ok(Expr::int(0))
                    }
                }
            }
        }
        Expr::Add(items) => Ok(Expr::add(
            items
                .iter()
                .map(|item| differentiate_integrals(item, var, ctx))
                .collect::<Result<Vec<_>, _>>()?,
        )),
        Expr::Mul(items) => product_rule(items, var, ctx),
        other => diff::differentiate(other, var).map_err(|_| VerifyFailure::AntiderivativeMismatch),
    }
}

fn product_rule(items: &[Expr], var: &SymbolId, ctx: &Ctx<'_>) -> Result<Expr, VerifyFailure> {
    let mut terms = Vec::with_capacity(items.len());
    for (index, item) in items.iter().enumerate() {
        let derivative = differentiate_integrals(item, var, ctx)?;
        if is_zero(&derivative) {
            continue;
        }
        let mut factors = vec![derivative];
        for (other, factor) in items.iter().enumerate() {
            if other != index {
                factors.push(factor.clone());
            }
        }
        terms.push(Expr::mul(factors));
    }
    Ok(Expr::add(terms))
}

/// True when `expr` contains at least one indefinite integral.
pub(crate) fn has_indefinite_integral(expr: &Expr) -> bool {
    find_integral(expr).is_some()
}

pub(crate) fn integral_var(expr: &Expr, ctx: &Ctx<'_>) -> Option<SymbolId> {
    let Expr::Integral { body, var, .. } = find_integral(expr)? else {
        return None;
    };
    resolve_var(var.as_ref(), body, ctx)
}

fn find_integral(expr: &Expr) -> Option<&Expr> {
    if matches!(expr, Expr::Integral { bounds: None, .. }) {
        return Some(expr);
    }
    match expr {
        Expr::Pow(base, exponent) => find_integral(base).or_else(|| find_integral(exponent)),
        Expr::Mul(items) | Expr::Add(items) | Expr::System(items) | Expr::Func(_, items) => {
            items.iter().find_map(find_integral)
        }
        Expr::Rel(_, left, right) => find_integral(left).or_else(|| find_integral(right)),
        Expr::Deriv { body, .. } => find_integral(body),
        Expr::Limit { body, point, .. } => find_integral(body).or_else(|| find_integral(point)),
        Expr::Integral { body, bounds, .. } => find_integral(body).or_else(|| {
            bounds
                .as_ref()
                .and_then(|(lower, upper)| find_integral(lower).or_else(|| find_integral(upper)))
        }),
        Expr::EvalBar {
            body, lower, upper, ..
        }
        | Expr::Sum {
            body, lower, upper, ..
        } => find_integral(body)
            .or_else(|| find_integral(lower))
            .or_else(|| find_integral(upper)),
        Expr::Matrix(rows) => rows.iter().flatten().find_map(find_integral),
        Expr::Det(inner) => find_integral(inner),
        Expr::FuncCall { args, .. } => args.iter().find_map(find_integral),
        Expr::Int(_) | Expr::Rat(_) | Expr::Const(_) | Expr::Symbol(_) | Expr::Opaque(_) => None,
    }
}

/// Returns the integrand and variable of the original indefinite integral.
pub(crate) fn original_integrand(ctx: &Ctx<'_>) -> Option<(Expr, SymbolId)> {
    let Expr::Integral { body, var, bounds } = ctx.original_problem else {
        return None;
    };
    if bounds.is_some() {
        return None;
    }
    let resolved = resolve_var(var.as_ref(), body, ctx)?;
    Some((body.as_ref().clone(), resolved))
}

pub(crate) fn evaluate_bar(body: &Expr, var: &SymbolId, lower: &Expr, upper: &Expr) -> Expr {
    let upper = domain_check::substitute_expr(body, var, upper);
    let lower = domain_check::substitute_expr(body, var, lower);
    Expr::add(vec![upper, Expr::mul(vec![Expr::int(-1), lower])])
}

pub(crate) fn normalize_ln_abs(ctx: &Ctx<'_>, expr: &Expr) -> Expr {
    if let Expr::Func(FuncKind::Ln, args) = expr
        && let [Expr::Func(FuncKind::Abs, inner_args)] = args.as_slice()
        && let [inner] = inner_args.as_slice()
        && provably_positive(ctx, inner)
    {
        return Expr::ln(inner.clone());
    }
    match expr {
        Expr::Func(kind, args) => Expr::func(
            *kind,
            args.iter().map(|arg| normalize_ln_abs(ctx, arg)).collect(),
        ),
        Expr::Add(items) => Expr::add(
            items
                .iter()
                .map(|item| normalize_ln_abs(ctx, item))
                .collect(),
        ),
        Expr::Mul(items) => Expr::mul(
            items
                .iter()
                .map(|item| normalize_ln_abs(ctx, item))
                .collect(),
        ),
        Expr::Pow(base, exponent) => {
            Expr::pow(normalize_ln_abs(ctx, base), normalize_ln_abs(ctx, exponent))
        }
        other => other.clone(),
    }
}

fn provably_positive(ctx: &Ctx<'_>, expr: &Expr) -> bool {
    let mut required = BTreeSet::new();
    required.insert(Constraint::Positive(expr.clone()));
    if covers_set(ctx.active_domain, &required).is_ok() {
        return true;
    }
    if let Ok(Some(poly)) = crate::poly::multivar::MultiPoly::from_expr(expr) {
        let mut normalized = BTreeSet::new();
        normalized.insert(Constraint::Positive(poly.to_expr()));
        return covers_set(ctx.active_domain, &normalized).is_ok();
    }
    false
}

/// Collects symbols that occur outside every integral body.
pub(crate) fn collect_outside_integrals(expr: &Expr, out: &mut BTreeSet<SymbolId>) {
    match expr {
        Expr::Integral { bounds, .. } => {
            if let Some((lower, upper)) = bounds {
                collect_outside_integrals(lower, out);
                collect_outside_integrals(upper, out);
            }
        }
        Expr::Symbol(name) => {
            out.insert(name.clone());
        }
        _ => {
            let _ = expr.any_child(|child| {
                collect_outside_integrals(child, out);
                false
            });
        }
    }
}

/// Capture-avoiding substitution of `value` for `var`.
pub(crate) fn substitute(expr: &Expr, var: &SymbolId, value: &Expr, depth: usize) -> Expr {
    if depth > 128 {
        return expr.clone();
    }
    let next = depth + 1;
    if let Some(result) = substitute_binder(expr, var, value, next) {
        return result;
    }
    match expr {
        Expr::Symbol(name) if name == var => value.clone(),
        Expr::Pow(base, exponent) => Expr::pow(
            substitute(base, var, value, next),
            substitute(exponent, var, value, next),
        ),
        Expr::Add(items) => Expr::add(
            items
                .iter()
                .map(|item| substitute(item, var, value, next))
                .collect(),
        ),
        Expr::Mul(items) => Expr::mul(
            items
                .iter()
                .map(|item| substitute(item, var, value, next))
                .collect(),
        ),
        Expr::Func(kind, args) => Expr::func(
            *kind,
            args.iter()
                .map(|arg| substitute(arg, var, value, next))
                .collect(),
        ),
        other => other.clone(),
    }
}

fn substitute_binder(expr: &Expr, var: &SymbolId, value: &Expr, next: usize) -> Option<Expr> {
    match expr {
        Expr::Integral {
            body,
            var: bound,
            bounds,
        } => {
            let body = if bound.as_ref() == Some(var) {
                body.as_ref().clone()
            } else {
                substitute(body, var, value, next)
            };
            let bounds = bounds.as_ref().map(|(lower, upper)| {
                (
                    substitute(lower, var, value, next),
                    substitute(upper, var, value, next),
                )
            });
            Some(Expr::integral(body, bound.clone(), bounds))
        }
        Expr::Limit {
            body,
            var: bound,
            point,
            dir,
        } => {
            let body = if bound.as_ref() == Some(var) {
                body.as_ref().clone()
            } else {
                substitute(body, var, value, next)
            };
            Some(Expr::limit(
                body,
                bound.clone(),
                substitute(point, var, value, next),
                *dir,
            ))
        }
        _ => None,
    }
}

/// Checks `derivative == body` under the interval sign and proved nonnegative radicals on `(lower, upper)`.
pub(super) fn ftc_interval_equiv(
    derivative: &Expr,
    body: &Expr,
    var: &SymbolId,
    lower: &Expr,
    upper: &Expr,
    base: &crate::ast::Domain,
) -> bool {
    let (Some(a), Some(b)) = (
        super::numeric_eval::numeric_value(lower),
        super::numeric_eval::numeric_value(upper),
    ) else {
        return false;
    };
    let mut dom = base.clone();
    if a > 0.0 && b > 0.0 {
        dom.insert(Constraint::positive(Expr::Symbol(var.clone())));
    } else if a < 0.0 && b < 0.0 {
        dom.insert(Constraint::negative(Expr::Symbol(var.clone())));
    }
    collect_positive_sqrt_guards(body, var, a.min(b), a.max(b), &mut dom);
    super::calc_deriv_equiv::equivalent_in_domain(derivative, body, &dom)
        || trig_equiv_radicals::equivalent_with_radicals(derivative, body, &dom, dom.base_set)
}

fn collect_positive_sqrt_guards(
    expr: &Expr,
    var: &SymbolId,
    lo: f64,
    hi: f64,
    dom: &mut crate::ast::Domain,
) {
    if let Expr::Func(FuncKind::Sqrt, args) = expr
        && let [rad] = args.as_slice()
        && let Ok(Some(poly)) = crate::poly::unipoly::UniPoly::from_expr(rad, var)
        && let Some(roots) = super::interval_roots::roots_of(&poly)
        && super::sturm::real_root_count(&poly).ok() == Some(roots.len())
        && !roots
            .iter()
            .filter_map(|r| super::numeric_eval::numeric_value(&r.to_expr()))
            .any(|x| x > lo + 1e-9 && x < hi - 1e-9)
        && super::numeric_eval::eval_at(rad, var, 0.5 * (lo + hi)).is_some_and(|v| v > 0.0)
    {
        dom.insert(Constraint::non_negative(rad.clone()));
    }
    let _ = expr.any_child(|child| {
        collect_positive_sqrt_guards(child, var, lo, hi, dom);
        false
    });
}
