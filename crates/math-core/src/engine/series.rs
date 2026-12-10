//! M4-08 finite sums: classification, dispatch and closed forms.
#![forbid(unsafe_code)]

use crate::ast::{
    Answer, Expr, MAX_FINITE_SUM_DIRECT, MethodId, Obligation, Opts, PhaseId, SeriesCheckKind,
    SeriesTestKind, SymbolId, Unsupported,
};
use crate::canon::canon;
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use super::classifier::{Classification, ProblemKind};
use super::kernels::KernelOutcome;
use super::limits_helpers::{rat_expr, substitute};
use super::m4_complex_steps::assemble;
use super::m4_series_conic_steps::{conclusion, sum_step};
use super::series_conv::{self, geometric_parts, int_value, rat_value};

pub(crate) use super::series_geo::telescope_head;
use super::series_power::telescope_parts;

fn out_of_scope(reason: &'static str) -> Unsupported {
    Unsupported::OutOfScope(reason)
}
fn class(input: &Expr, method: MethodId) -> Classification {
    Classification {
        problem: input.clone(),
        kind: ProblemKind::M4Direct(method),
        target_vars: Vec::new(),
        target: None,
    }
}

/// Routes series inputs to their methods or defers to the pending gate.
pub(crate) fn classify(input: &Expr, opts: &Opts) -> Option<Result<Classification, Unsupported>> {
    if let Some(method) = opts.method() {
        return forced_method(input, method, opts);
    }
    let Expr::Sum {
        body,
        var,
        lower,
        upper,
    } = input
    else {
        return None;
    };
    if opts.area_mode() {
        return Some(Err(out_of_scope("area_m4_conflict")));
    }
    if opts.deriv_order().is_some() {
        return Some(Err(out_of_scope("deriv_order_m4_conflict")));
    }
    auto_detect(input, body, var, lower, upper)
}
fn forced_method(
    input: &Expr,
    method: MethodId,
    opts: &Opts,
) -> Option<Result<Classification, Unsupported>> {
    if !matches!(
        method,
        MethodId::SumFinite | MethodId::SeriesConvergence | MethodId::SeriesRadius
    ) {
        return None;
    }
    if opts.area_mode() {
        return Some(Err(out_of_scope("area_m4_conflict")));
    }
    if opts.deriv_order().is_some() {
        return Some(Err(out_of_scope("deriv_order_m4_conflict")));
    }
    if matches!(input, Expr::Sum { .. }) {
        Some(Ok(class(input, method)))
    } else {
        Some(Err(out_of_scope("method_problem_mismatch")))
    }
}
fn auto_detect(
    input: &Expr,
    body: &Expr,
    var: &SymbolId,
    lower: &Expr,
    upper: &Expr,
) -> Option<Result<Classification, Unsupported>> {
    if lower.free_symbols().contains(var)
        || upper.free_symbols().contains(var)
        || int_value(lower).is_none()
    {
        return None;
    }
    let mut extra = body.free_symbols();
    extra.remove(var);
    if upper.is_pos_infinity() {
        extra.extend(lower.free_symbols());
        return match extra.len() {
            0 => Some(Ok(class(input, MethodId::SeriesConvergence))),
            1 => Some(Ok(class(input, MethodId::SeriesRadius))),
            _ => None,
        };
    }
    extra.extend(lower.free_symbols());
    extra.extend(upper.free_symbols());
    let upper_syms = upper.free_symbols();
    let shaped = int_value(upper).is_some() || matches!(upper, Expr::Symbol(name) if name != var);
    if shaped && extra.iter().all(|symbol| upper_syms.contains(symbol)) {
        Some(Ok(class(input, MethodId::SumFinite)))
    } else {
        None
    }
}

/// Ordered kernel phases for the series methods.
pub(crate) fn phases(method: MethodId) -> Option<&'static [PhaseId]> {
    Some(match method {
        MethodId::SumFinite => &[PhaseId::SumClosedForm],
        MethodId::SeriesConvergence => &[PhaseId::SeriesTestConvergence],
        MethodId::SeriesRadius => &[PhaseId::SeriesFindRadius],
        _ => return None,
    })
}

fn closed(
    after: Expr,
    kind: SeriesCheckKind,
    formula: Option<Expr>,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let mut steps = Vec::new();
    if let Some(formula) = formula {
        steps.push(sum_step(formula, "sum_finite_eval"));
    }
    steps.push(conclusion(
        after.clone(),
        Obligation::SeriesCheck { kind },
        None,
        "sum_finite_eval",
    ));
    Ok(assemble(steps, Some(Answer::Expr(after))))
}
pub(crate) fn finite_kernel(
    problem: &Expr,
    current: &Expr,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let node = match current {
        Expr::Sum { .. } => current,
        _ => problem,
    };
    let Expr::Sum {
        body,
        var,
        lower,
        upper,
    } = node
    else {
        return Ok(None);
    };
    let Some(lower) = int_value(lower) else {
        return Err(out_of_scope("sum_finite_bounds"));
    };
    if upper.is_pos_infinity() {
        return Err(out_of_scope("method_problem_mismatch"));
    }
    if let Some(upper) = int_value(upper) {
        return concrete_finite(body, var, lower, upper);
    }
    if matches!(upper.as_ref(), Expr::Symbol(name) if name == var) {
        return Err(out_of_scope("sum_finite_bounds"));
    }
    let Expr::Symbol(name) = upper.as_ref() else {
        return Err(out_of_scope("sum_finite_bounds"));
    };
    symbolic_finite(body, var, lower, name)
}
fn concrete_finite(
    body: &Expr,
    var: &SymbolId,
    lower: i64,
    upper: i64,
) -> Result<Option<KernelOutcome>, Unsupported> {
    if upper < lower {
        return Err(out_of_scope("sum_empty_bounds"));
    }
    if let Some(outcome) = super::series_telescope::concrete_telescoping(body, var, lower, upper)? {
        return Ok(Some(outcome));
    }
    let span = upper
        .checked_sub(lower)
        .ok_or_else(|| out_of_scope("sum_direct_budget"))?;
    if span <= MAX_FINITE_SUM_DIRECT {
        let value = direct_sum(body, var, lower, upper)?;
        let formula = super::m4_series_conic_steps::poly_formula(body, var, lower, upper)
            .or_else(|| super::m4_series_conic_steps::expanded_terms(body, var, lower, upper));
        return closed(value, SeriesCheckKind::FiniteDirect, formula);
    }
    if let Some((formula, value)) = poly_closed_concrete(body, var, lower, upper)? {
        return closed(value, SeriesCheckKind::Telescoping, Some(formula));
    }
    let parts = geometric_parts(body, var).ok_or_else(|| out_of_scope("sum_direct_budget"))?;
    if matches!(rat_value(&parts.ratio), Some(one) if one.is_one()) {
        return Err(out_of_scope("sum_direct_budget"));
    }
    let formula = geo_finite(&parts, body, var, lower, upper)
        .ok_or_else(|| out_of_scope("sum_direct_budget"))?;
    let after = canon(&formula)?;
    let step = (span <= MAX_FINITE_SUM_DIRECT).then_some(formula);
    closed(after, SeriesCheckKind::GeometricSum, step)
}

fn symbolic_finite(
    body: &Expr,
    var: &SymbolId,
    lower: i64,
    upper: &SymbolId,
) -> Result<Option<KernelOutcome>, Unsupported> {
    if let Some(after) = poly_closed(body, var, upper, lower) {
        return closed(after.clone(), SeriesCheckKind::Telescoping, Some(after));
    }
    if let Some(after) = tele_closed(body, var, upper, lower) {
        return closed(after.clone(), SeriesCheckKind::Telescoping, Some(after));
    }
    Err(out_of_scope("sum_no_closed_form"))
}
fn direct_sum(body: &Expr, var: &SymbolId, lower: i64, upper: i64) -> Result<Expr, Unsupported> {
    let mut total = Expr::int(0);
    let mut k = lower;
    while k <= upper {
        let term = canon(&substitute(body, var, &Expr::int(k)))?;
        total = canon(&Expr::add(vec![total, term]))?;
        k = k
            .checked_add(1)
            .ok_or_else(|| out_of_scope("sum_direct_budget"))?;
    }
    Ok(total)
}
fn prefix_sum(power: usize, point: Expr) -> Option<Expr> {
    let shifted = Expr::add(vec![point.clone(), Expr::int(1)]);
    match power {
        0 => Some(point),
        1 => Some(Expr::mul(vec![point, shifted, Expr::rat(1, 2)])),
        2 => {
            let odd = Expr::add(vec![
                Expr::mul(vec![Expr::int(2), point.clone()]),
                Expr::int(1),
            ]);
            Some(Expr::mul(vec![point, shifted, odd, Expr::rat(1, 6)]))
        }
        3 => {
            let half = Expr::mul(vec![point, shifted, Expr::rat(1, 2)]);
            Some(Expr::mul(vec![half.clone(), half]))
        }
        _ => None,
    }
}
fn poly_closed_concrete(
    body: &Expr,
    var: &SymbolId,
    lower: i64,
    upper: i64,
) -> Result<Option<(Expr, Expr)>, Unsupported> {
    let Some(poly) = UniPoly::from_expr(body, var)? else {
        return Ok(None);
    };
    let deg = poly.degree().unwrap_or(0);
    if deg > 3 {
        return Ok(None);
    }
    let Some(prev) = lower.checked_sub(1) else {
        return Ok(None);
    };
    let mut terms = Vec::new();
    for index in 0..=deg {
        let coeff = poly.coeff(index);
        if coeff.is_zero() {
            continue;
        }
        let (Some(hi), Some(lo)) = (
            prefix_sum(index, Expr::int(upper)),
            prefix_sum(index, Expr::int(prev)),
        ) else {
            return Ok(None);
        };
        let diff = Expr::add(vec![hi, Expr::mul(vec![Expr::int(-1), lo])]);
        terms.push(Expr::mul(vec![rat_expr(&coeff), diff]));
    }
    let formula = if terms.is_empty() {
        Expr::int(0)
    } else {
        Expr::add(terms)
    };
    let value = canon(&formula)?;
    Ok(Some((formula, value)))
}

pub(crate) fn poly_closed(
    body: &Expr,
    var: &SymbolId,
    upper: &SymbolId,
    lower: i64,
) -> Option<Expr> {
    let poly = UniPoly::from_expr(body, var).ok()??;
    if poly.degree().unwrap_or(0) > 3 {
        return None;
    }
    let point = Expr::Symbol(upper.clone());
    let mut terms = Vec::new();
    for index in 0..=poly.degree().unwrap_or(0) {
        let coeff = poly.coeff(index);
        if coeff.is_zero() {
            continue;
        }
        let diff = Expr::add(vec![
            prefix_sum(index, point.clone())?,
            Expr::mul(vec![
                Expr::int(-1),
                prefix_sum(index, Expr::int(lower.checked_sub(1)?))?,
            ]),
        ]);
        terms.push(Expr::mul(vec![rat_expr(&coeff), diff]));
    }
    if terms.is_empty() {
        return Some(Expr::int(0));
    }
    canon(&Expr::add(terms)).ok()
}
fn tele_closed(body: &Expr, var: &SymbolId, upper: &SymbolId, lower: i64) -> Option<Expr> {
    let parts = telescope_parts(body, var)?;
    let (scale, head) = telescope_head(&parts, lower)?;
    let gap = parts.shift_b.checked_sub(parts.shift_a)?;
    let point = Expr::Symbol(upper.clone());
    let mut tail = vec![rat_expr(&head)];
    for offset in 1..=gap {
        let shifted = Expr::add(vec![
            point.clone(),
            Expr::int(parts.shift_a.checked_add(offset)?),
        ]);
        tail.push(Expr::mul(vec![
            Expr::int(-1),
            Expr::pow(shifted, Expr::int(-1)),
        ]));
    }
    canon(&Expr::mul(vec![rat_expr(&scale), Expr::add(tail)])).ok()
}

/// Simplifies `a_{n+1} / a_n` into a rational expression when factors are powers,
/// exponentials `c^(a*n + b)`, rational expressions, or factorials `(n + s)!`.
pub(crate) fn simplified_ratio(body: &Expr, var: &SymbolId) -> Option<Expr> {
    let mut factors = Vec::new();
    flatten_mul_refs(body, &mut factors);
    let mut parts = Vec::new();
    let mut saw_non_rational = false;
    for factor in factors {
        if !factor.free_symbols().contains(var) {
            continue;
        }
        if let Some(piece) = factor_ratio(factor, var) {
            saw_non_rational = true;
            parts.push(piece);
            continue;
        }
        let shifted = substitute(
            factor,
            var,
            &Expr::add(vec![Expr::Symbol(var.clone()), Expr::int(1)]),
        );
        parts.push(shifted);
        parts.push(Expr::pow(factor.clone(), Expr::int(-1)));
    }
    if !saw_non_rational || parts.is_empty() {
        return None;
    }
    canon(&Expr::mul(parts)).ok()
}

fn flatten_mul_refs<'a>(expr: &'a Expr, out: &mut Vec<&'a Expr>) {
    match expr {
        Expr::Mul(items) => {
            for item in items {
                flatten_mul_refs(item, out);
            }
        }
        other => out.push(other),
    }
}

fn factor_ratio(factor: &Expr, var: &SymbolId) -> Option<Expr> {
    match factor {
        Expr::Func(crate::ast::FuncKind::Factorial, args) if args.len() == 1 => {
            let shift = linear_unit_shift(&args[0], var)?;
            Some(Expr::add(vec![
                Expr::Symbol(var.clone()),
                Expr::int(shift.checked_add(1)?),
            ]))
        }
        Expr::Pow(base, exponent) => {
            if let Some(power) = series_conv::int_value(exponent) {
                if let Expr::Func(crate::ast::FuncKind::Factorial, args) = base.as_ref()
                    && args.len() == 1
                    && power.abs() <= 4
                {
                    let shift = linear_unit_shift(&args[0], var)?;
                    let step = Expr::add(vec![
                        Expr::Symbol(var.clone()),
                        Expr::int(shift.checked_add(1)?),
                    ]);
                    return Some(Expr::pow(step, Expr::int(power)));
                }
                if let Expr::Pow(inner_base, inner_exp) = base.as_ref()
                    && !inner_base.free_symbols().contains(var)
                    && let Some(slope) = linear_slope_int(inner_exp, var)
                {
                    return Some(Expr::pow(
                        inner_base.as_ref().clone(),
                        Expr::int(slope.checked_mul(power)?),
                    ));
                }
                return None;
            }
            if !base.free_symbols().contains(var)
                && let Some(slope) = linear_slope_int(exponent, var)
            {
                return Some(Expr::pow(base.as_ref().clone(), Expr::int(slope)));
            }
            None
        }
        _ => None,
    }
}

fn linear_unit_shift(expr: &Expr, var: &SymbolId) -> Option<i64> {
    let poly = UniPoly::from_expr(expr, var).ok()??;
    if poly.degree() != Some(1) || !poly.coeff(1).is_one() || !poly.coeff(0).is_integer() {
        return None;
    }
    poly.coeff(0).numer().to_i64()
}

fn linear_slope_int(expr: &Expr, var: &SymbolId) -> Option<i64> {
    let poly = UniPoly::from_expr(expr, var).ok()??;
    if poly.degree() != Some(1) || !poly.coeff(1).is_integer() {
        return None;
    }
    poly.coeff(1).numer().to_i64()
}

/// Ratio test via the exact limit of `a_{n+1} / a_n`, mirroring the certificate.
pub(crate) fn ratio_term(body: &Expr, var: &SymbolId) -> Option<series_conv::ConvResult> {
    let quotient = simplified_ratio(body, var).unwrap_or_else(|| {
        let shifted = Expr::add(vec![Expr::Symbol(var.clone()), Expr::int(1)]);
        Expr::mul(vec![
            substitute(body, var, &shifted),
            Expr::pow(body.clone(), Expr::int(-1)),
        ])
    });
    let limit = match series_conv::limit_at_inf(&quotient, var)? {
        series_conv::InfLimit::Zero => Rat::zero(),
        series_conv::InfLimit::Finite(value) => value,
        series_conv::InfLimit::Infinite => {
            return Some(series_conv::diverges(SeriesTestKind::RatioTest));
        }
    };
    let gap = Rat::one()
        .checked_sub(&limit.checked_mul(&limit).ok()?)
        .ok()?;
    if gap.is_zero() {
        return None;
    }
    if gap.is_positive() {
        Some(series_conv::absolute(SeriesTestKind::RatioTest, None))
    } else {
        Some(series_conv::diverges(SeriesTestKind::RatioTest))
    }
}
fn geo_finite(
    parts: &series_conv::GeoParts,
    body: &Expr,
    var: &SymbolId,
    lower: i64,
    upper: i64,
) -> Option<Expr> {
    let first = canon(&substitute(body, var, &Expr::int(lower))).ok()?;
    let count = upper.checked_sub(lower)?.checked_add(1)?;
    if matches!(rat_value(&parts.ratio), Some(one) if one.is_one()) {
        return canon(&Expr::mul(vec![Expr::int(count), first])).ok();
    }
    let ratio = parts.ratio.clone();
    let growth = Expr::pow(ratio.clone(), Expr::int(count));
    let rest = Expr::add(vec![Expr::int(1), Expr::mul(vec![Expr::int(-1), growth])]);
    let denom = Expr::add(vec![Expr::int(1), Expr::mul(vec![Expr::int(-1), ratio])]);
    canon(&Expr::mul(vec![
        first,
        rest,
        Expr::pow(denom, Expr::int(-1)),
    ]))
    .ok()
}
