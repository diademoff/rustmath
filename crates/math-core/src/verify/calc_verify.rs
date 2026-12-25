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
    if matches!((&step.before, &step.after), (Expr::Rel(..), Expr::Rel(..))) {
        return super::deriv_rel_verify::check_deriv_rel(ctx, step);
    }
    if matches!(ctx.original_problem,Expr::FuncCall{name,..} if name.as_str()=="eval_at") {
        return point::check(ctx, step)
            .filter(|v| *v)
            .map(|_| Confidence::Proved)
            .ok_or(VerifyFailure::DerivativeMismatch);
    }
    let (body, var, order) =
        derivative_parts(ctx, step).ok_or(VerifyFailure::DerivativeMismatch)?;
    let is_leibniz = matches!(body, Expr::Integral { .. });
    if (is_leibniz || super::calc_improper_asym::contains_abs_or_sign(&body, 0))
        && !matches!(
            ctx.active_domain.base_set,
            crate::ast::BaseSet::Real | crate::ast::BaseSet::Integer
        )
    {
        return Err(VerifyFailure::DerivativeMismatch);
    }
    let expected =
        diff::differentiate_n(&body, &var, order).map_err(|_| VerifyFailure::DerivativeMismatch)?;
    if is_leibniz {
        super::domain_check::check_domain(ctx.active_domain, &expected, &step.after)?;
    }
    let ok = if ctx.active_domain.base_set == crate::ast::BaseSet::Complex {
        eval::eval_diff_is_zero_in(&expected, &step.after, ctx.active_domain.base_set)
    } else {
        trig_equiv::equivalent(&expected, &step.after)
            || super::diff_leibniz_order::equivalent_linear_pole_sum(&expected, &step.after, &var)
            || super::calc_deriv_equiv::equivalent_in_domain(
                &expected,
                &step.after,
                ctx.active_domain,
            )
    };
    if ok {
        Ok(Confidence::Proved)
    } else {
        Err(VerifyFailure::DerivativeMismatch)
    }
}
#[path = "derivative_point.rs"]
mod point;

/// Symbolic antiderivative proof of `step.after`, falling back to the numerical sampler.
pub(crate) fn check_antiderivative(ctx: &Ctx<'_>, step: &Step) -> Calc {
    antiderivative(ctx, step).ok_or(VerifyFailure::AntiderivativeMismatch)
}

fn antiderivative(ctx: &Ctx<'_>, step: &Step) -> Option<Confidence> {
    let (integrand, var) = integrand_parts(ctx, step)?;
    let candidate = &step.after;
    if let Ok(derivative) = diff::differentiate(candidate, &var) {
        let dom = ctx.active_domain;
        let proved = if dom.base_set == crate::ast::BaseSet::Complex {
            eval::eval_diff_is_zero_in(&derivative, &integrand, dom.base_set)
        } else {
            trig_equiv::equivalent(&derivative, &integrand)
                || super::trig_equiv_norm::puiseux_equiv(&derivative, &integrand)
                || super::calc_deriv_terms::rational_puiseux_equiv(&derivative, &integrand, dom)
                || super::calc_deriv_equiv::equivalent_in_domain(&derivative, &integrand, dom)
                || super::log_normal::identity_under(&derivative, &integrand, dom)
        };
        if proved {
            return Some(Confidence::Proved);
        }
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
    if ctx.active_domain.base_set == crate::ast::BaseSet::Complex {
        return sequence::check(ctx, step, &parts);
    }
    if matches!(ctx.answer, Some(Answer::FunctionAnalysis(_)))
        && (step.after.is_pos_infinity() || step.after.is_neg_infinity())
    {
        return super::func_verify_poles::signed_pole(&parts, &step.after)?
            .then_some(Confidence::Proved);
    }
    if let Some(valid) = mixed::check(&parts, step) {
        return valid.then_some(Confidence::Proved);
    }
    let claimed = match ctx.answer {
        Some(Answer::Diverges { kind }) => Answer::Diverges { kind: *kind },
        _ => Answer::Expr(step.after.clone()),
    };
    if let Answer::Expr(value) = &claimed
        && symbolic_limit(ctx, &parts, value)
    {
        return Some(Confidence::Proved);
    }
    if let Answer::Diverges { kind } = &claimed
        && (super::limit_fractional::diverges(&parts, *kind, &step.after, ctx.active_domain)
            || super::limit_asym_dom::dominant_diverges(&parts, *kind, ctx.active_domain)
            || super::limit_infinity::exponential_divergence(&parts, *kind)
            || super::limit_laurent_ext::exp_pole_limit_diverges(&parts, *kind)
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
#[path = "limit_mixed.rs"]
mod mixed;
#[path = "limit_sequence.rs"]
mod sequence;

fn symbolic_limit(ctx: &Ctx<'_>, parts: &LimitParts, claimed: &Expr) -> bool {
    if contains_sign(&parts.body)
        || super::limit_radical_domain::outside(
            &parts.body,
            &parts.var,
            &parts.point,
            parts.dir,
            ctx.active_domain,
        )
    {
        return false;
    }
    let substituted = domain_check::substitute_expr(&parts.body, &parts.var, &parts.point);
    if numeric_value(&substituted).is_some() && trig_equiv::equivalent(&substituted, claimed) {
        return true;
    }
    if parts.point.is_pos_infinity() || parts.point.is_neg_infinity() {
        let (b, v, p, d) = (&parts.body, &parts.var, &parts.point, ctx.active_domain);
        return super::algebraic_limits::cosine_power(b, v, p, claimed, d)
            || rational_limit(b, v).is_some_and(|val| trig_equiv::equivalent(&val, claimed))
            || super::limit_infinity::value_matches(b, v, p, claimed)
            || super::limit_infinity::radical_conjugate_matches(b, v, p, claimed)
            || super::limit_infinity::lhopital_at_infinity(b, v, p, claimed)
            || super::limit_taylor::laurent_limit_matches(b, v, p, claimed)
            || super::limit_laurent_ext::finite_matches(parts, claimed)
            || super::limit_asym_dom::dominant_radical_or_exp_limit(b, v, p, claimed, d)
            || super::limit_squeeze::certified_squeeze_zero(b, v, p, claimed, d)
            || super::limit_log_pow::matches(ctx, parts, claimed);
    }
    let (b, v, p) = (&parts.body, &parts.var, &parts.point);
    lhopital(b, v, p, claimed, 0)
        || super::limit_param::symbolic_lhopital(ctx, b, v, p, parts.dir, claimed)
        || super::limit_taylor::laurent_limit_matches(b, v, p, claimed)
        || super::limit_laurent_ext::finite_matches(parts, claimed)
        || super::limit_log_pow::matches(ctx, parts, claimed)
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
    if let Some(ok) = super::definite_forms::check(ctx, step, false) {
        return ok
            .then_some(Confidence::Proved)
            .ok_or(VerifyFailure::DefiniteIntegralMismatch);
    }
    if let Some(result) = super::calc_verify_iterated::check(ctx, step) {
        return result;
    }
    if ctx.active_domain.base_set == crate::ast::BaseSet::Complex {
        return Err(VerifyFailure::DefiniteIntegralMismatch);
    }
    ordinary_definite(ctx, step)
}
fn ordinary_definite(ctx: &Ctx<'_>, step: &Step) -> Calc {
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
        if let Some(crate::ast::StepDetail::Calculations(lines)) = &step.detail {
            let upper = domain_check::substitute_expr(&parts.body, &parts.var, &parts.upper);
            let lower = domain_check::substitute_expr(&parts.body, &parts.var, &parts.lower);
            let difference = Expr::add(vec![upper, Expr::mul(vec![Expr::int(-1), lower])]);
            if !matches!(lines.as_slice(), [line] if line.chain.first()==Some(&difference) && line.chain.last()==Some(&step.after))
            {
                return Err(VerifyFailure::DefiniteIntegralMismatch);
            }
        }
        return ftc_finite(&parts.body, &parts, &step.after)
            .then_some(Confidence::Proved)
            .ok_or(VerifyFailure::DefiniteIntegralMismatch);
    }
    let Some(parts) = integral_parts(ctx, step) else {
        return Err(VerifyFailure::DefiniteIntegralMismatch);
    };
    if let Some(valid) = super::odd_substitution::reciprocal_split(&parts, step) {
        return (valid && matches!(ctx.answer, None | Some(Answer::Expr(_))))
            .then_some(Confidence::Proved)
            .ok_or(VerifyFailure::DefiniteIntegralMismatch);
    }
    if numeric::has_interior_discontinuity_for(&parts.body, &parts.var, &parts.lower, &parts.upper)
    {
        if let Some(claim) = integral_claim(ctx, step)
            && let Some(conf) =
                super::calc_improper_verify::verify_interior_split(&parts, &claim, step)
        {
            return Ok(conf);
        }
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
    if trig_equiv::equivalent(&derivative, &parts.body)
        || super::calc_deriv_equiv::equivalent_in_domain(
            &derivative,
            &parts.body,
            &crate::ast::Domain::real(),
        )
    {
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
    let norm_upper = super::calc_deriv_equiv::normalize_real(&upper);
    let norm_lower = super::calc_deriv_equiv::normalize_real(&lower);
    if (numeric_value(&upper).is_none() && numeric_value(&norm_upper).is_none())
        || (numeric_value(&lower).is_none() && numeric_value(&norm_lower).is_none())
    {
        return false;
    }
    let diff_expr = super::trig_equiv_identities::exact_values(
        &Expr::add(vec![upper, Expr::mul(vec![Expr::int(-1), lower])]),
        0,
    );
    if let (Some(value), Some(expected)) = (
        eval::constant_value(&diff_expr),
        eval::constant_value(claimed),
    ) {
        return value == expected;
    }
    trig_equiv::equivalent(&diff_expr, claimed)
        || super::calc_deriv_equiv::equivalent_in_domain(
            &diff_expr,
            claimed,
            &crate::ast::Domain::real(),
        )
}

fn improper_integral(
    parts: &IntegralParts,
    claim: &IntegralClaim,
    step: &Step,
) -> Option<Confidence> {
    let (f, confidence) = primitive(parts, step)?;
    if numeric::has_interior_discontinuity_for(&f, &parts.var, &parts.lower, &parts.upper) {
        return None;
    }
    let [(lower_point, lower_dir), (upper_point, upper_dir)] =
        super::calc_improper_asym::endpoint_descriptors(parts)?;
    let exact_dirs = super::calc_improper_asym::exact_endpoint_descriptors(parts);
    if confidence == Confidence::Proved
        && let Some([(_, lo_d), (_, hi_d)]) = &exact_dirs
        && let Some(conf) =
            super::calc_improper_verify::symbolic_improper(&f, parts, claim, *lo_d, *hi_d)
    {
        return Some(conf);
    }
    match claim {
        IntegralClaim::Value(claimed) => {
            let finite =
                numeric_value(&parts.lower).is_some() && numeric_value(&parts.upper).is_some();
            if finite && ftc_finite(&f, parts, claimed) {
                if confidence == Confidence::Proved
                    && let Some([(_, lo_d), (_, hi_d)]) = &exact_dirs
                    && super::calc_improper_asym::endpoints_continuous(&f, parts, *lo_d, *hi_d)
                {
                    return Some(Confidence::Proved);
                }
                if super::calc_improper_asym::endpoints_continuous(&f, parts, lower_dir, upper_dir)
                {
                    return Some(Confidence::Numeric);
                }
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
    if let Some(proved) =
        super::solution_area::affine_radical_area(&parts, &claimed, step, ftc_finite)
    {
        return proved.then_some(Confidence::Proved);
    }
    if value < 0.0
        || numeric::has_interior_discontinuity_for(body, &parts.var, &parts.lower, &parts.upper)
    {
        return None;
    }
    let a = super::solution_area::area_bound(&parts.lower)?;
    let b = super::solution_area::area_bound(&parts.upper)?;
    if is_improper(&parts, a, b) {
        return super::solution_area::improper_nonneg(&parts, a, b)
            .then(|| improper_integral(&parts, &IntegralClaim::Value(claimed), step))
            .flatten();
    }
    if super::solution::exact_area(&parts, &claimed, step).unwrap_or(false) {
        return Some(Confidence::Proved);
    }
    let (lo, hi) = if a <= b { (a, b) } else { (b, a) };
    let quadrature = numeric::quadrature_abs_partitioned(body, &parts.var, lo, hi)?;
    ((quadrature - value).abs() <= 1e-5 * (1.0 + value.abs())).then_some(Confidence::Numeric)
}

fn contains_sign(expr: &Expr) -> bool {
    matches!(expr, Expr::Func(crate::ast::FuncKind::Sign, _)) || expr.any_child(contains_sign)
}
