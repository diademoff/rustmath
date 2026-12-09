//! Concrete-bound telescoping finite sums: rational partial fractions,
//! radical-conjugate differences and direct shifted differences.
//!
//! Each solved sum emits explicit textbook steps: rewrite the summand into a
//! telescoping difference (when needed), cancel inner terms down to boundary
//! terms, and simplify to the final exact value.

#![forbid(unsafe_code)]

use crate::ast::{Expr, FuncKind, Obligation, SeriesCheckKind, SymbolId, Unsupported};
use crate::canon::canon;
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use super::kernels::{KernelOutcome, KernelStep};
use super::limits_helpers::{rat_expr, substitute};
use super::m4_complex_steps::assemble;
use super::m4_series_conic_steps::{conclusion, sum_step};
use super::series_conv::rat_value;
use super::series_power::telescope_parts;

const MAX_TELESCOPE_GAP: i64 = 8;

/// Solves a concrete-bound telescoping sum with explicit stepwise cancellation.
pub(crate) fn concrete_telescoping(
    body: &Expr,
    var: &SymbolId,
    lower: i64,
    upper: i64,
) -> Result<Option<KernelOutcome>, Unsupported> {
    if upper < lower {
        return Ok(None);
    }
    if let Some(plan) = rational_plan(body, var, lower, upper)
        .or_else(|| radical_conjugate_plan(body, var, lower, upper))
        .or_else(|| direct_diff_plan(body, var, lower, upper))
    {
        return build_outcome(body, var, lower, upper, plan);
    }
    Ok(None)
}

struct TelescopePlan {
    rewritten_body: Option<(&'static str, Expr)>,
    boundary: Expr,
}

fn build_outcome(
    original_body: &Expr,
    var: &SymbolId,
    lower: i64,
    upper: i64,
    plan: TelescopePlan,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let final_value = canon(&plan.boundary)?;
    let mut steps: Vec<KernelStep> = Vec::new();
    if let Some((rule, rewritten)) = plan.rewritten_body
        && rewritten != *original_body
    {
        let rewritten_sum = Expr::sum(rewritten, var.clone(), Expr::int(lower), Expr::int(upper));
        steps.push(sum_step(rewritten_sum, rule));
    }
    if plan.boundary != final_value && plan.boundary.to_string() != final_value.to_string() {
        steps.push(sum_step(plan.boundary, "kernel_sum_telescope_cancel"));
    }
    steps.push(conclusion(
        final_value.clone(),
        Obligation::SeriesCheck {
            kind: SeriesCheckKind::Telescoping,
        },
        None,
        "sum_finite_eval",
    ));
    Ok(assemble(steps, Some(crate::ast::Answer::Expr(final_value))))
}

fn rational_plan(body: &Expr, var: &SymbolId, lower: i64, upper: i64) -> Option<TelescopePlan> {
    let parts = telescope_parts(body, var)?;
    let gap = parts.shift_b.checked_sub(parts.shift_a)?;
    if !(1..=MAX_TELESCOPE_GAP).contains(&gap) {
        return None;
    }
    if hits_zero_on_range(lower, upper, parts.shift_a)?
        || hits_zero_on_range(lower, upper, parts.shift_b)?
    {
        return None;
    }
    let scale = parts.coeff.checked_div(&Rat::from_i64(gap)).ok()?;
    let low_term = recip_shifted_var(var, parts.shift_a);
    let high_term = recip_shifted_var(var, parts.shift_b);
    let diff = Expr::add(vec![low_term, negate(high_term)]);
    let rewritten_body = scale_expr(&scale, diff);

    let count = surviving_count(lower, upper, gap)?;
    let mut terms = Vec::with_capacity(usize::try_from(count).ok()? * 2);
    for j in 0..count {
        let lo_den = lower.checked_add(parts.shift_a)?.checked_add(j)?;
        terms.push(recip_int(lo_den));
    }
    for j in 0..count {
        let hi_den = upper.checked_add(parts.shift_b)?.checked_sub(j)?;
        terms.push(negate(recip_int(hi_den)));
    }
    let boundary = scale_expr(&scale, Expr::add(terms));
    Some(TelescopePlan {
        rewritten_body: Some(("kernel_sum_telescope_partial_fractions", rewritten_body)),
        boundary,
    })
}

fn radical_conjugate_plan(
    body: &Expr,
    var: &SymbolId,
    lower: i64,
    upper: i64,
) -> Option<TelescopePlan> {
    let (numer, denom) = split_const_over_denom(body)?;
    let Expr::Add(terms) = denom else {
        return None;
    };
    let [first, second] = terms.as_slice() else {
        return None;
    };
    let (s1, c1) = linear_sqrt_arg(first, var)?;
    let (s2, c2) = linear_sqrt_arg(second, var)?;
    if s1 != s2 || s1.is_zero() || c1 == c2 {
        return None;
    }
    let delta = c2.checked_sub(&c1).ok()?;
    let shift_rat = delta.checked_div(&s1).ok()?;
    if !shift_rat.is_integer() {
        return None;
    }
    let mut gap = shift_rat.numer().to_i64()?;
    let (mut low_c, mut high_c) = (c1, c2);
    if gap < 0 {
        gap = gap.checked_neg()?;
        core::mem::swap(&mut low_c, &mut high_c);
    }
    if !(1..=MAX_TELESCOPE_GAP).contains(&gap) {
        return None;
    }
    if !linear_nonneg_on_range(&s1, &low_c, lower, upper)?
        || !linear_nonneg_on_range(&s1, &high_c, lower, upper)?
    {
        return None;
    }
    let denom_diff = high_c.checked_sub(&low_c).ok()?;
    let scale = numer.checked_div(&denom_diff).ok()?;
    let high_sqrt = sqrt_linear_expr(&s1, &high_c, var);
    let low_sqrt = sqrt_linear_expr(&s1, &low_c, var);
    let rewritten_body = scale_expr(&scale, Expr::add(vec![high_sqrt, negate(low_sqrt)]));

    let count = surviving_count(lower, upper, gap)?;
    let mut boundary_terms = Vec::with_capacity(usize::try_from(count).ok()? * 2);
    for j in (0..count).rev() {
        let point = upper.checked_sub(j)?;
        let val = eval_linear(&s1, &high_c, point)?;
        boundary_terms.push(Expr::func(FuncKind::Sqrt, vec![rat_expr(&val)]));
    }
    for j in 0..count {
        let point = lower.checked_add(j)?;
        let val = eval_linear(&s1, &low_c, point)?;
        boundary_terms.push(negate(Expr::func(FuncKind::Sqrt, vec![rat_expr(&val)])));
    }
    let boundary = scale_expr(&scale, Expr::add(boundary_terms));
    Some(TelescopePlan {
        rewritten_body: Some(("kernel_sum_telescope_conjugate", rewritten_body)),
        boundary,
    })
}

fn direct_diff_plan(body: &Expr, var: &SymbolId, lower: i64, upper: i64) -> Option<TelescopePlan> {
    let (scale, left, right) = split_scaled_diff(body)?;
    for (sign, pos, neg) in [(1i64, left, right), (-1i64, right, left)] {
        if let Some((gap, boundary)) = match_shifted_pair(pos, neg, var, lower, upper) {
            if !(1..=MAX_TELESCOPE_GAP).contains(&gap) {
                continue;
            }
            let total_scale = scale.checked_mul(&Rat::from_i64(sign)).ok()?;
            return Some(TelescopePlan {
                rewritten_body: None,
                boundary: scale_expr(&total_scale, boundary),
            });
        }
    }
    None
}

fn match_shifted_pair(
    pos: &Expr,
    neg: &Expr,
    var: &SymbolId,
    lower: i64,
    upper: i64,
) -> Option<(i64, Expr)> {
    // Only collapse well-defined linear-radical or linear-reciprocal differences.
    if let (Some((s1, c1)), Some((s2, c2))) = (linear_sqrt_arg(pos, var), linear_sqrt_arg(neg, var))
    {
        if s1 != s2 || s1.is_zero() {
            return None;
        }
        let gap = rat_gap(&c1, &c2, &s1)?;
        if !linear_nonneg_on_range(&s1, &c2, lower, upper)?
            || !linear_nonneg_on_range(&s1, &c1, lower, upper)?
        {
            return None;
        }
        let count = surviving_count(lower, upper, gap)?;
        let mut terms = Vec::new();
        for j in (0..count).rev() {
            let val = eval_linear(&s1, &c1, upper.checked_sub(j)?)?;
            terms.push(Expr::func(FuncKind::Sqrt, vec![rat_expr(&val)]));
        }
        for j in 0..count {
            let val = eval_linear(&s1, &c2, lower.checked_add(j)?)?;
            terms.push(negate(Expr::func(FuncKind::Sqrt, vec![rat_expr(&val)])));
        }
        return Some((gap, Expr::add(terms)));
    }
    let pos_shift = linear_recip_shift(pos, var)?;
    let neg_shift = linear_recip_shift(neg, var)?;
    let gap = pos_shift.checked_sub(neg_shift)?;
    if !(1..=MAX_TELESCOPE_GAP).contains(&gap)
        || hits_zero_on_range(lower, upper, pos_shift)?
        || hits_zero_on_range(lower, upper, neg_shift)?
    {
        return None;
    }
    let count = surviving_count(lower, upper, gap)?;
    let mut terms = Vec::new();
    for j in (0..count).rev() {
        let point = upper.checked_sub(j)?;
        terms.push(substitute(pos, var, &Expr::int(point)));
    }
    for j in 0..count {
        let point = lower.checked_add(j)?;
        terms.push(negate(substitute(neg, var, &Expr::int(point))));
    }
    Some((gap, Expr::add(terms)))
}

fn split_const_over_denom(expr: &Expr) -> Option<(Rat, &Expr)> {
    match expr {
        Expr::Pow(base, exp) if rat_value(exp) == Some(Rat::from_i64(-1)) => {
            Some((Rat::one(), base))
        }
        Expr::Mul(items) => {
            let mut coeff = Rat::one();
            let mut denom = None;
            for item in items {
                if let Some(val) = rat_value(item) {
                    coeff = coeff.checked_mul(&val).ok()?;
                } else if let Expr::Pow(base, exp) = item
                    && rat_value(exp) == Some(Rat::from_i64(-1))
                    && denom.is_none()
                {
                    denom = Some(base.as_ref());
                } else {
                    return None;
                }
            }
            (!coeff.is_zero()).then_some((coeff, denom?))
        }
        _ => None,
    }
}

fn split_scaled_diff(expr: &Expr) -> Option<(Rat, &Expr, &Expr)> {
    let (scale, inner) = match expr {
        Expr::Mul(items) => {
            let mut coeff = Rat::one();
            let mut add = None;
            for item in items {
                if let Some(val) = rat_value(item) {
                    coeff = coeff.checked_mul(&val).ok()?;
                } else if matches!(item, Expr::Add(_)) && add.is_none() {
                    add = Some(item);
                } else {
                    return None;
                }
            }
            (coeff, add?)
        }
        Expr::Add(_) => (Rat::one(), expr),
        _ => return None,
    };
    let Expr::Add(terms) = inner else {
        return None;
    };
    let [a, b] = terms.as_slice() else {
        return None;
    };
    if let Some(pos_b) = strip_neg_unit(b) {
        return Some((scale, a, pos_b));
    }
    if let Some(pos_a) = strip_neg_unit(a) {
        return Some((scale, b, pos_a));
    }
    None
}

fn strip_neg_unit(expr: &Expr) -> Option<&Expr> {
    let Expr::Mul(items) = expr else {
        return None;
    };
    if items.len() == 2 && rat_value(&items[0]) == Some(Rat::from_i64(-1)) {
        return Some(&items[1]);
    }
    if items.len() == 2 && rat_value(&items[1]) == Some(Rat::from_i64(-1)) {
        return Some(&items[0]);
    }
    None
}

fn linear_sqrt_arg(expr: &Expr, var: &SymbolId) -> Option<(Rat, Rat)> {
    let arg = match expr {
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => &args[0],
        Expr::Pow(base, exp)
            if rat_value(exp) == Some(Rat::from_i64(1).checked_div(&Rat::from_i64(2)).ok()?) =>
        {
            base.as_ref()
        }
        _ => return None,
    };
    let poly = UniPoly::from_expr(arg, var).ok()??;
    if poly.degree() != Some(1) {
        return None;
    }
    Some((poly.coeff(1), poly.coeff(0)))
}

fn linear_recip_shift(expr: &Expr, var: &SymbolId) -> Option<i64> {
    let Expr::Pow(base, exp) = expr else {
        return None;
    };
    if rat_value(exp) != Some(Rat::from_i64(-1)) {
        return None;
    }
    let poly = UniPoly::from_expr(base, var).ok()??;
    if poly.degree() != Some(1) || !poly.coeff(1).is_one() || !poly.coeff(0).is_integer() {
        return None;
    }
    poly.coeff(0).numer().to_i64()
}

fn rat_gap(c1: &Rat, c2: &Rat, slope: &Rat) -> Option<i64> {
    let ratio = c1.checked_sub(c2).ok()?.checked_div(slope).ok()?;
    if !ratio.is_integer() {
        return None;
    }
    let gap = ratio.numer().to_i64()?;
    (1..=MAX_TELESCOPE_GAP).contains(&gap).then_some(gap)
}

fn eval_linear(slope: &Rat, offset: &Rat, point: i64) -> Option<Rat> {
    slope
        .checked_mul(&Rat::from_i64(point))
        .ok()?
        .checked_add(offset)
        .ok()
}

fn linear_nonneg_on_range(slope: &Rat, offset: &Rat, lower: i64, upper: i64) -> Option<bool> {
    let lo = eval_linear(slope, offset, lower)?;
    let hi = eval_linear(slope, offset, upper)?;
    Some(!lo.is_negative() && !hi.is_negative())
}

fn hits_zero_on_range(lower: i64, upper: i64, shift: i64) -> Option<bool> {
    let lo = lower.checked_add(shift)?;
    let hi = upper.checked_add(shift)?;
    Some(lo <= 0 && 0 <= hi)
}

fn surviving_count(lower: i64, upper: i64, gap: i64) -> Option<i64> {
    let len = upper.checked_sub(lower)?.checked_add(1)?;
    Some(gap.min(len))
}

fn recip_shifted_var(var: &SymbolId, shift: i64) -> Expr {
    let denom = if shift == 0 {
        Expr::Symbol(var.clone())
    } else {
        Expr::add(vec![Expr::Symbol(var.clone()), Expr::int(shift)])
    };
    Expr::pow(denom, Expr::int(-1))
}

fn recip_int(value: i64) -> Expr {
    if value == 1 {
        Expr::int(1)
    } else if value == -1 {
        Expr::int(-1)
    } else {
        Expr::rat(1, value)
    }
}

fn sqrt_linear_expr(slope: &Rat, offset: &Rat, var: &SymbolId) -> Expr {
    let linear = if slope.is_one() {
        Expr::Symbol(var.clone())
    } else {
        Expr::mul(vec![rat_expr(slope), Expr::Symbol(var.clone())])
    };
    let arg = if offset.is_zero() {
        linear
    } else {
        Expr::add(vec![linear, rat_expr(offset)])
    };
    Expr::func(FuncKind::Sqrt, vec![arg])
}

fn scale_expr(scale: &Rat, expr: Expr) -> Expr {
    if scale.is_one() {
        expr
    } else {
        Expr::mul(vec![rat_expr(scale), expr])
    }
}

fn negate(expr: Expr) -> Expr {
    Expr::mul(vec![Expr::int(-1), expr])
}
