//! Independent calculus obligation checkers with strict confidence gating.
//!
//! `Confidence::Proved` rests exclusively on exact symbolic checks; floating-point
//! paths may only ever certify `Confidence::Numeric`.

use crate::ast::{Answer, Confidence, Expr, LimitDir, Step, SymbolId, VerifyFailure};

pub(crate) use super::calc_verify_ext::{check_gradient, check_implicit_derivative, check_taylor};

use super::calc_support::{
    Ctx, IntegralClaim, IntegralParts, LimitParts, derivative_parts, endpoint_singular,
    eval_bar_primitive, integral_claim, integral_parts, integrand_parts, limit_parts,
    witness_antiderivative,
};
use super::numeric_eval::{eval_at, numeric_value};
use super::numeric_interval::{self as numeric, combine_ftc_divergence};
use super::{diff, domain_check, eval, rational_eval, trig_equiv};

type Calc = Result<Confidence, VerifyFailure>;

/// Symbolic derivative check; never downgrades to `Numeric`.
pub(crate) fn check_derivative(ctx: &Ctx<'_>, step: &Step) -> Calc {
    let (body, var, order) =
        derivative_parts(ctx, step).ok_or(VerifyFailure::DerivativeMismatch)?;
    let expected =
        diff::differentiate_n(&body, &var, order).map_err(|_| VerifyFailure::DerivativeMismatch)?;
    if trig_equiv::equivalent(&expected, &step.after) {
        Ok(Confidence::Proved)
    } else {
        Err(VerifyFailure::DerivativeMismatch)
    }
}

/// Symbolic antiderivative proof of `step.after`, falling back to the numerical sampler.
pub(crate) fn check_antiderivative(ctx: &Ctx<'_>, step: &Step) -> Calc {
    antiderivative(ctx, step).ok_or(VerifyFailure::AntiderivativeMismatch)
}

fn antiderivative(ctx: &Ctx<'_>, step: &Step) -> Option<Confidence> {
    let (integrand, var) = integrand_parts(ctx, step)?;
    let candidate = &step.after;
    if let Ok(derivative) = diff::differentiate(candidate, &var)
        && (trig_equiv::equivalent(&derivative, &integrand)
            || super::trig_equiv_norm::puiseux_equiv(&derivative, &integrand))
    {
        return Some(Confidence::Proved);
    }
    numeric::check_antiderivative_numeric(&integrand, candidate, &var)
        .then_some(Confidence::Numeric)
}

/// Symbolic limit classes first, deterministic sequence fallback second.
pub(crate) fn check_limit(ctx: &Ctx<'_>, step: &Step) -> Calc {
    limit(ctx, step).ok_or(VerifyFailure::LimitMismatch)
}

fn limit(ctx: &Ctx<'_>, step: &Step) -> Option<Confidence> {
    let parts = limit_parts(ctx, step)?;
    let claimed = match ctx.answer {
        Some(Answer::Diverges { kind }) => Answer::Diverges { kind: *kind },
        _ => Answer::Expr(step.after.clone()),
    };
    if let Answer::Expr(value) = &claimed
        && symbolic_limit(&parts, value)
    {
        return Some(Confidence::Proved);
    }
    if let Answer::Diverges { kind } = &claimed
        && (super::limit_infinity::exponential_divergence(&parts, *kind)
            || super::limit_infinity::radical_conjugate_divergence(
                &parts.body,
                &parts.var,
                &parts.point,
                *kind,
            ))
    {
        return Some(Confidence::Proved);
    }
    numeric::check_limit_numeric(&parts.body, &parts.var, &parts.point, parts.dir, &claimed)
        .then_some(Confidence::Numeric)
}

fn symbolic_limit(parts: &LimitParts, claimed: &Expr) -> bool {
    let substituted = domain_check::substitute_expr(&parts.body, &parts.var, &parts.point);
    if numeric_value(&substituted).is_some() && trig_equiv::equivalent(&substituted, claimed) {
        return true;
    }
    if parts.point.is_pos_infinity() || parts.point.is_neg_infinity() {
        return rational_limit(&parts.body, &parts.var)
            .is_some_and(|v| trig_equiv::equivalent(&v, claimed))
            || super::limit_infinity::value_matches(
                &parts.body,
                &parts.var,
                &parts.point,
                claimed,
            )
            || super::limit_infinity::radical_conjugate_matches(
                &parts.body,
                &parts.var,
                &parts.point,
                claimed,
            )
            || super::limit_infinity::lhopital_at_infinity(
                &parts.body,
                &parts.var,
                &parts.point,
                claimed,
            )
            || super::limit_taylor::laurent_limit_matches(
                &parts.body,
                &parts.var,
                &parts.point,
                claimed,
            );
    }
    lhopital(&parts.body, &parts.var, &parts.point, claimed, 0)
        || super::limit_taylor::laurent_limit_matches(
            &parts.body,
            &parts.var,
            &parts.point,
            claimed,
        )
}

fn rational_limit(body: &Expr, var: &SymbolId) -> Option<Expr> {
    let (num, den) = rational_eval::fraction(body)?;
    let top = rational_eval::univariate(&num, var)?;
    let bottom = rational_eval::univariate(&den, var)?;
    let (top_degree, bottom_degree) = (*top.keys().next_back()?, *bottom.keys().next_back()?);
    if top_degree < bottom_degree {
        return Some(Expr::int(0));
    }
    if top_degree > bottom_degree {
        return None;
    }
    let lead_num = top.get(&top_degree)?;
    let lead_den = bottom.get(&bottom_degree)?;
    let ratio = lead_num.checked_div(lead_den).ok()?;
    Some(ratio.to_expr())
}

fn is_exact_zero_at(expr: &Expr, var: &SymbolId, point: &Expr) -> bool {
    let substituted = domain_check::substitute_expr(expr, var, point);
    eval::eval_diff_is_zero(&substituted, &Expr::int(0))
        || trig_equiv::equivalent(&substituted, &Expr::int(0))
}

/// Strictly symbolic L'Hôpital check (NEVER accepts `f64` tolerances as `Proved`).
fn lhopital(body: &Expr, var: &SymbolId, point: &Expr, claimed: &Expr, depth: usize) -> bool {
    if depth >= 4 {
        return false;
    }
    let Some((num, den)) = super::limit_infinity::split_quotient(body) else {
        return false;
    };
    if !is_exact_zero_at(&num, var, point) || !is_exact_zero_at(&den, var, point) {
        return false;
    }
    let (Ok(top), Ok(bottom)) = (
        diff::differentiate(&num, var),
        diff::differentiate(&den, var),
    ) else {
        return false;
    };
    let quotient = Expr::mul(vec![top, Expr::pow(bottom.clone(), Expr::int(-1))]);
    let den_at_point = domain_check::substitute_expr(&bottom, var, point);
    if !is_exact_zero_at(&den_at_point, var, point) {
        let substituted = domain_check::substitute_expr(&quotient, var, point);
        if numeric_value(&substituted).is_some() && trig_equiv::equivalent(&substituted, claimed) {
            return true;
        }
    }
    lhopital(&quotient, var, point, claimed, depth + 1)
}

pub(crate) fn check_definite(ctx: &Ctx<'_>, step: &Step) -> Calc {
    // Bind `EvalBar` verification strictly to `ctx.original_problem` so a forged `EvalBar` step
    // on an `Integral` problem cannot bypass `has_interior_discontinuity_for`.
    if let Expr::EvalBar {
        body,
        var,
        lower,
        upper,
    } = ctx.original_problem
    {
        if !matches!(step.before, Expr::EvalBar { .. })
            || !matches!(ctx.answer, None | Some(Answer::Expr(_)))
        {
            return Err(VerifyFailure::DefiniteIntegralMismatch);
        }
        let var = var
            .clone()
            .or_else(|| body.free_symbols().into_iter().next())
            .unwrap_or_else(|| SymbolId::new("x"));
        let parts = IntegralParts {
            body: body.as_ref().clone(),
            var,
            lower: lower.as_ref().clone(),
            upper: upper.as_ref().clone(),
        };
        return ftc_finite(&parts.body, &parts, &step.after)
            .then_some(Confidence::Proved)
            .ok_or(VerifyFailure::DefiniteIntegralMismatch);
    }
    let Some(parts) = integral_parts(ctx, step) else {
        return Err(VerifyFailure::DefiniteIntegralMismatch);
    };
    if numeric::has_interior_discontinuity_for(&parts.body, &parts.var, &parts.lower, &parts.upper)
    {
        return Err(VerifyFailure::DefiniteIntegralDiscontinuity);
    }
    definite(&parts, ctx, step).ok_or(VerifyFailure::DefiniteIntegralMismatch)
}

fn definite(parts: &IntegralParts, ctx: &Ctx<'_>, step: &Step) -> Option<Confidence> {
    let claim = integral_claim(ctx, step)?;
    match (numeric_value(&parts.lower), numeric_value(&parts.upper)) {
        (Some(a), Some(b)) if !is_improper(parts, a, b) => proper(parts, &claim, step, a, b),
        _ => improper_integral(parts, &claim, step),
    }
}

fn is_improper(parts: &IntegralParts, a: f64, b: f64) -> bool {
    !(a.is_finite() && b.is_finite())
        || endpoint_singular(&parts.body, &parts.var, &parts.lower)
        || endpoint_singular(&parts.body, &parts.var, &parts.upper)
}

pub(crate) fn primitive(parts: &IntegralParts, step: &Step) -> Option<(Expr, Confidence)> {
    let candidate = witness_antiderivative(step).or_else(|| eval_bar_primitive(step))?;
    let derivative = diff::differentiate(&candidate, &parts.var).ok()?;
    if trig_equiv::equivalent(&derivative, &parts.body) {
        return Some((candidate, Confidence::Proved));
    }
    numeric::check_antiderivative_numeric(&parts.body, &candidate, &parts.var)
        .then_some((candidate, Confidence::Numeric))
}

fn proper(
    parts: &IntegralParts,
    claim: &IntegralClaim,
    step: &Step,
    a: f64,
    b: f64,
) -> Option<Confidence> {
    let IntegralClaim::Value(claimed) = claim else {
        return None;
    };
    if let Some((f, Confidence::Proved)) = primitive(parts, step)
        && !numeric::has_interior_discontinuity_for(&f, &parts.var, &parts.lower, &parts.upper)
        && ftc_finite(&f, parts, claimed)
    {
        return Some(Confidence::Proved);
    }
    if super::solution_area::exact_abs_definite(parts, claimed).unwrap_or(false) {
        return Some(Confidence::Proved);
    }
    let value = numeric_value(claimed)?;
    let quadrature = numeric::quadrature_gauss_legendre(&parts.body, &parts.var, a, b)?;
    if (quadrature - value).abs() > 1e-5 * (1.0 + value.abs()) {
        return None;
    }
    Some(Confidence::Numeric)
}

fn ftc_finite(f: &Expr, parts: &IntegralParts, claimed: &Expr) -> bool {
    let upper = domain_check::substitute_expr(f, &parts.var, &parts.upper);
    let lower = domain_check::substitute_expr(f, &parts.var, &parts.lower);
    if numeric_value(&upper).is_none() || numeric_value(&lower).is_none() {
        return false;
    }
    let diff_expr = Expr::add(vec![upper, Expr::mul(vec![Expr::int(-1), lower])]);
    if let (Some(value), Some(expected)) = (
        eval::constant_value(&diff_expr),
        eval::constant_value(claimed),
    ) {
        return value == expected;
    }
    trig_equiv::equivalent(&diff_expr, claimed)
}

fn endpoint_descriptors(parts: &IntegralParts) -> [(Expr, LimitDir); 2] {
    let lower = if parts.lower.is_neg_infinity() || parts.lower.is_pos_infinity() {
        LimitDir::Both
    } else {
        LimitDir::Right
    };
    let upper = if parts.upper.is_pos_infinity() || parts.upper.is_neg_infinity() {
        LimitDir::Both
    } else {
        LimitDir::Left
    };
    [(parts.lower.clone(), lower), (parts.upper.clone(), upper)]
}

fn improper_integral(
    parts: &IntegralParts,
    claim: &IntegralClaim,
    step: &Step,
) -> Option<Confidence> {
    let (f, confidence) = primitive(parts, step)?;
    let [(lower_point, lower_dir), (upper_point, upper_dir)] = endpoint_descriptors(parts);
    match claim {
        IntegralClaim::Value(claimed) => {
            let finite =
                numeric_value(&parts.lower).is_some() && numeric_value(&parts.upper).is_some();
            if finite && ftc_finite(&f, parts, claimed) {
                return Some(if confidence == Confidence::Proved {
                    Confidence::Proved
                } else {
                    Confidence::Numeric
                });
            }
            let upper = endpoint_limit_val(&f, parts, &upper_point, upper_dir)?;
            let lower = endpoint_limit_val(&f, parts, &lower_point, lower_dir)?;
            let value = numeric_value(claimed)?;
            ((upper - lower - value).abs() <= 1e-3 * (1.0 + value.abs()))
                .then_some(Confidence::Numeric)
        }
        IntegralClaim::Diverges(kind) => {
            let upper = numeric::classify_endpoint_limit(&f, &parts.var, &upper_point, upper_dir)?;
            let lower = numeric::classify_endpoint_limit(&f, &parts.var, &lower_point, lower_dir)?;
            let combined = combine_ftc_divergence(upper, lower)?;
            (combined == *kind).then_some(Confidence::Numeric)
        }
    }
}

fn endpoint_limit_val(f: &Expr, parts: &IntegralParts, point: &Expr, dir: LimitDir) -> Option<f64> {
    if let Some(pt) = numeric_value(point)
        && !endpoint_singular(&parts.body, &parts.var, point)
        && let Some(val) = eval_at(f, &parts.var, pt)
        && let Some(step_sign) = match dir {
            LimitDir::Left => Some(-1.0),
            LimitDir::Right => Some(1.0),
            LimitDir::Both => None,
        }
        && eval_at(f, &parts.var, pt + step_sign * 1e-7)
            .is_some_and(|near| (near - val).abs() <= 1e-4 * (1.0 + val.abs()))
    {
        return Some(val);
    }
    numeric::limit_value(f, &parts.var, point, dir)
}

/// Non-negative total area against `|f|` quadrature, exact partition when proved.
pub(crate) fn check_area(ctx: &Ctx<'_>, step: &Step) -> Calc {
    area(ctx, step).ok_or(VerifyFailure::AreaPartitionIncomplete)
}

fn area(ctx: &Ctx<'_>, step: &Step) -> Option<Confidence> {
    let parts = integral_parts(ctx, step)?;
    let IntegralClaim::Value(claimed) = integral_claim(ctx, step)? else {
        return None;
    };
    let value = numeric_value(&claimed)?;
    let body = &parts.body;
    if value < 0.0
        || numeric::has_interior_discontinuity_for(body, &parts.var, &parts.lower, &parts.upper)
    {
        return None;
    }
    if super::solution::exact_area(&parts, &claimed, step).unwrap_or(false) {
        return Some(Confidence::Proved);
    }
    let (a, b) = (numeric_value(&parts.lower)?, numeric_value(&parts.upper)?);
    let (lo, hi) = if a <= b { (a, b) } else { (b, a) };
    let quadrature = numeric::quadrature_abs_partitioned(body, &parts.var, lo, hi)?;
    if (quadrature - value).abs() > 1e-5 * (1.0 + value.abs()) {
        return None;
    }
    Some(Confidence::Numeric)
}
