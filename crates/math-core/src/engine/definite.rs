//! Definite, improper, evaluation-bar and rectangular iterated integrals.

use crate::ast::{Answer, Expr, FuncKind, Obligation, SymbolId, Unsupported};
use crate::canon::canon;
use crate::canon::eval::as_rat;
use crate::poly::rational;
use crate::poly::unipoly::UniPoly;

use super::area;
use super::definite_endpoint::{combine, endpoint_dir, endpoint_limit, zero_at};
use super::integrate;
use super::kernels::{KernelOutcome, outcome};
use super::limits_helpers;

/// Directly evaluates an evaluation bar `F(x)|_a^b = F(b) - F(a)`.
pub(crate) fn eval_bar_step(
    current: &Expr,
    target: Option<&SymbolId>,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Expr::EvalBar {
        body,
        var,
        lower,
        upper,
    } = current
    else {
        return Ok(None);
    };
    let Some(var) = var.clone().or_else(|| target.cloned()) else {
        return Ok(None);
    };
    if !finite(lower) || !finite(upper) {
        return Ok(None);
    }
    let value = antiderivative_difference(body, &var, lower, upper)?;
    let mut args = Vec::new();
    if let Some(bar) = super::steps_m3_integral::ftc_bar(body, &var, lower, upper) {
        super::steps_m3::push_unique(&mut args, bar, &value);
    }
    Ok(Some(outcome(
        value.clone(),
        Obligation::DefiniteIntegralCheck,
        Some(Answer::Expr(value)),
        args,
    )))
}

/// Reduces a rectangular iterated integral to one definite integral.
pub(crate) fn reduce_iterated(
    problem: &Expr,
    target: Option<&SymbolId>,
) -> Result<Option<Expr>, Unsupported> {
    let Expr::Integral {
        body,
        var,
        bounds: Some((lower, upper)),
    } = problem
    else {
        return Ok(None);
    };
    if !contains_integral(body) {
        return Ok(None);
    }
    let (inferred_outer, inferred_inner) = ambiguous_vars(body, var.as_ref(), target)?;
    let Some(reduced) = evaluate_nested(body, inferred_inner.as_ref())? else {
        return Ok(None);
    };
    Ok(Some(Expr::integral(
        reduced,
        var.clone().or(inferred_outer),
        Some((lower.as_ref().clone(), upper.as_ref().clone())),
    )))
}

/// Legacy inference for nested integrals whose variables are both omitted.
fn ambiguous_vars(
    body: &Expr,
    outer: Option<&SymbolId>,
    target: Option<&SymbolId>,
) -> Result<(Option<SymbolId>, Option<SymbolId>), Unsupported> {
    if outer.is_some() {
        return Ok((None, None));
    }
    let Expr::Integral {
        body: innermost,
        var: inner,
        ..
    } = body
    else {
        return Ok((None, None));
    };
    if inner.is_some() || contains_integral(innermost) {
        return Ok((None, None));
    }
    let symbols: Vec<SymbolId> = innermost.free_symbols().into_iter().collect();
    if symbols.len() != 2 {
        return Err(Unsupported::NeedsAssumption {
            reason: "multiple_variables_specify_target",
            symbols,
        });
    }
    let outer = target.cloned().unwrap_or_else(|| symbols[0].clone());
    let inner = if symbols[1] != outer {
        symbols[1].clone()
    } else {
        symbols[0].clone()
    };
    Ok((Some(outer), Some(inner)))
}

/// Evaluates the innermost integral and returns its value in the enclosing body.
fn evaluate_nested(expr: &Expr, hint: Option<&SymbolId>) -> Result<Option<Expr>, Unsupported> {
    let Expr::Integral {
        body,
        var,
        bounds: Some((lower, upper)),
    } = expr
    else {
        return Ok(None);
    };
    for bound in [lower.as_ref(), upper.as_ref()] {
        if !bound.free_symbols().is_empty() {
            return Err(Unsupported::OutOfScope("iterated_variable_bounds: M4"));
        }
    }
    let inner_body = if contains_integral(body) {
        match evaluate_nested(body, None)? {
            Some(value) => value,
            None => return Ok(None),
        }
    } else {
        body.as_ref().clone()
    };
    let Some(var) = resolve_integration_var(var.as_ref(), &inner_body, hint) else {
        return Err(Unsupported::NeedsAssumption {
            reason: "multiple_variables_specify_target",
            symbols: inner_body.free_symbols().into_iter().collect(),
        });
    };
    if interior_singularity(&inner_body, &var, lower, upper)? {
        return Err(Unsupported::OutOfScope("interior_singularity"));
    }
    let (primitive, _) = integrate::find_antiderivative(&inner_body, &var)?;
    Ok(Some(antiderivative_difference(
        &primitive, &var, lower, upper,
    )?))
}

fn contains_integral(expr: &Expr) -> bool {
    match expr {
        Expr::Integral { .. } => true,
        Expr::Add(items) | Expr::Mul(items) => items.iter().any(contains_integral),
        Expr::Pow(base, exponent) => contains_integral(base) || contains_integral(exponent),
        Expr::Func(_, args) => args.iter().any(contains_integral),
        _ => false,
    }
}

fn resolve_integration_var(
    explicit: Option<&SymbolId>,
    body: &Expr,
    hint: Option<&SymbolId>,
) -> Option<SymbolId> {
    if let Some(var) = explicit {
        return Some(var.clone());
    }
    let symbols: Vec<SymbolId> = body.free_symbols().into_iter().collect();
    if let Some(hint) = hint.filter(|hint| symbols.contains(hint)) {
        return Some(hint.clone());
    }
    if symbols.len() == 1 {
        return Some(symbols[0].clone());
    }
    None
}

/// Evaluates a proper definite integral with the Newton-Leibniz formula.
pub(crate) fn proper_step(
    current: &Expr,
    target: Option<&SymbolId>,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let reduced = reduce_iterated(current, target)?;
    let node = reduced.as_ref().unwrap_or(current);
    let Some((body, var, lower, upper)) = parts(node, target) else {
        return Ok(None);
    };
    if !finite(&lower) || !finite(&upper) {
        return Ok(None);
    }
    if endpoint_singular(&body, &var, &lower)? || endpoint_singular(&body, &var, &upper)? {
        return Ok(None);
    }
    if interior_singularity(&body, &var, &lower, &upper)? {
        return Err(Unsupported::OutOfScope("interior_singularity"));
    }
    if let Some(outcome) = area::definite_abs_step(node, &body, &var, &lower, &upper)? {
        return Ok(Some(outcome));
    }
    let (primitive, method) = integrate::find_antiderivative(&body, &var)?;
    if interior_singularity(&primitive, &var, &lower, &upper)? {
        return Err(Unsupported::OutOfScope("antiderivative_discontinuity"));
    }
    let value = antiderivative_difference(&primitive, &var, &lower, &upper)?;
    let chain = super::m3_def_area_steps::Chain {
        var: &var,
        body: &body,
        primitive: &primitive,
        method,
        lower: &lower,
        upper: &upper,
    };
    Ok(Some(super::m3_def_area_steps::definite_outcome(
        &chain, value,
    )))
}

/// Evaluates an improper integral through one-sided or infinite limits.
pub(crate) fn improper_step(
    current: &Expr,
    target: Option<&SymbolId>,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let reduced = reduce_iterated(current, target)?;
    let node = reduced.as_ref().unwrap_or(current);
    let Some((body, var, lower, upper)) = parts(node, target) else {
        return Ok(None);
    };
    let infinite = !finite(&lower) || !finite(&upper);
    let singular =
        endpoint_singular(&body, &var, &lower)? || endpoint_singular(&body, &var, &upper)?;
    if interior_singularity(&body, &var, &lower, &upper)? {
        return Err(Unsupported::OutOfScope("interior_singularity"));
    }
    if !infinite && !singular {
        return Ok(None);
    }
    let (primitive, method) = integrate::find_antiderivative(&body, &var)?;
    if interior_singularity(&primitive, &var, &lower, &upper)? {
        return Err(Unsupported::OutOfScope("antiderivative_discontinuity"));
    }
    // The constant shift only conditions endpoint limits; it never reaches steps.
    let shifted = canon(&Expr::add(vec![primitive.clone(), Expr::int(1)]))?;
    let high = endpoint_limit(&shifted, &var, &upper, endpoint_dir(&upper, false))?;
    let low = endpoint_limit(&shifted, &var, &lower, endpoint_dir(&lower, true))?;
    let (Some(high), Some(low)) = (high, low) else {
        return Ok(None);
    };
    let mut combined = combine(current, high, low, primitive.clone())?;
    let Some(answer) = combined.answer.take() else {
        return Ok(None);
    };
    let chain = super::m3_def_area_steps::Chain {
        var: &var,
        body: &body,
        primitive: &primitive,
        method,
        lower: &lower,
        upper: &upper,
    };
    Ok(Some(super::m3_def_area_steps::improper_outcome(
        &chain,
        &shifted,
        combined.step,
        answer,
    )))
}

fn parts(node: &Expr, target: Option<&SymbolId>) -> Option<(Expr, SymbolId, Expr, Expr)> {
    let Expr::Integral {
        body,
        var,
        bounds: Some((lower, upper)),
    } = node
    else {
        return None;
    };
    let var = var.clone().or_else(|| target.cloned())?;
    Some((
        body.as_ref().clone(),
        var,
        lower.as_ref().clone(),
        upper.as_ref().clone(),
    ))
}

fn finite(expr: &Expr) -> bool {
    !expr.is_pos_infinity() && !expr.is_neg_infinity()
}

fn endpoint_singular(body: &Expr, var: &SymbolId, point: &Expr) -> Result<bool, Unsupported> {
    if !finite(point) {
        return Ok(false);
    }
    let mut risky = Vec::new();
    collect_risky(body, &mut risky);
    if risky.iter().any(|expr| zero_at(expr, var, point)) {
        return Ok(true);
    }
    if let Some(form) = rational::extract_rational(body, var)?
        && zero_at(&form.denom.to_expr(var), var, point)
    {
        return Ok(true);
    }
    Ok(false)
}

fn interior_singularity(
    body: &Expr,
    var: &SymbolId,
    lower: &Expr,
    upper: &Expr,
) -> Result<bool, Unsupported> {
    let mut risky = Vec::new();
    collect_risky(body, &mut risky);
    if let Some(form) = rational::extract_rational(body, var)? {
        risky.push(form.denom.to_expr(var));
    }
    for candidate in risky {
        if let Expr::Func(kind @ (FuncKind::Sin | FuncKind::Cos), args) = &candidate
            && let Some(arg) = args.first()
            && let Some(roots) = area::trig_zeros(*kind, arg, var, lower, upper)
            && !roots.is_empty()
        {
            return Ok(true);
        }
        let Ok(Some(poly)) = UniPoly::from_expr(&candidate, var) else {
            continue;
        };
        if let Some(roots) = area::polynomial_roots(&poly) {
            if roots
                .iter()
                .any(|root| area::strictly_inside(&root.to_expr(), lower, upper))
            {
                return Ok(true);
            }
        } else if crate::verify::sturm_real_root_count(&poly).ok() != Some(0) {
            // Fail closed whenever an unfactored denominator has a real root.
            return Ok(true);
        }
    }
    Ok(false)
}

fn collect_risky(expr: &Expr, out: &mut Vec<Expr>) {
    match expr {
        Expr::Pow(base, exponent) => {
            if as_rat(exponent).is_some_and(|value| value.is_negative()) {
                out.push(base.as_ref().clone());
                if let Expr::Func(FuncKind::Sqrt, args) = base.as_ref()
                    && let Some(arg) = args.first()
                {
                    out.push(arg.clone());
                }
            }
            collect_risky(base, out);
            collect_risky(exponent, out);
        }
        Expr::Func(FuncKind::Ln, args) => {
            if let Some(argument) = args.first() {
                out.push(argument.clone());
                collect_risky(argument, out);
            }
        }
        Expr::Func(FuncKind::Tan | FuncKind::Sec, args) => {
            if let Some(argument) = args.first() {
                out.push(Expr::func(FuncKind::Cos, vec![argument.clone()]));
                collect_risky(argument, out);
            }
        }
        Expr::Func(FuncKind::Cot | FuncKind::Csc, args) => {
            if let Some(argument) = args.first() {
                out.push(Expr::func(FuncKind::Sin, vec![argument.clone()]));
                collect_risky(argument, out);
            }
        }
        Expr::Add(items) | Expr::Mul(items) => {
            for item in items {
                collect_risky(item, out);
            }
        }
        Expr::Func(_, args) => {
            for argument in args {
                collect_risky(argument, out);
            }
        }
        _ => {}
    }
}

fn antiderivative_difference(
    primitive: &Expr,
    var: &SymbolId,
    lower: &Expr,
    upper: &Expr,
) -> Result<Expr, Unsupported> {
    let high = canon(&limits_helpers::substitute(primitive, var, upper))?;
    let low = canon(&limits_helpers::substitute(primitive, var, lower))?;
    let diff = Expr::add(vec![high, Expr::mul(vec![Expr::int(-1), low])]);
    crate::canon::canon_expand(&diff).or_else(|_| canon(&diff))
}
