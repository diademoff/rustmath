//! Root extraction, interval bisection and sign-chart finishing helpers.

use core::cmp::Ordering;
use std::collections::BTreeMap;

use crate::ast::{
    Answer, BaseSet, Bound, Condition, Constraint, Expr, FuncKind, Interval, Obligation, SymbolId,
    Unsupported,
};
use crate::canon::interval::coalesce_intervals;
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use super::alg_eq;
use super::kernels::{KernelOutcome, outcome};
use super::poly_extract::num_error;

pub(super) fn roots_of(poly: &UniPoly) -> Result<Vec<QuadSurd>, Unsupported> {
    let extraction = alg_eq::real_roots(poly)?;
    if extraction.unresolved_real {
        return Err(Unsupported::OutOfScope("irreducible_high_degree_poly"));
    }
    let mut roots = Vec::with_capacity(extraction.roots.len());
    for (expr, _) in extraction.roots {
        let Some(value) = QuadSurd::try_from_expr(&expr)? else {
            return Err(Unsupported::OutOfScope("irreducible_high_degree_poly"));
        };
        roots.push(value);
    }
    Ok(roots)
}

pub(super) fn sorted_roots(mut roots: Vec<QuadSurd>) -> Result<Vec<QuadSurd>, Unsupported> {
    let mut failed = false;
    roots.sort_by(|left, right| match left.cmp_real(right) {
        Ok(ordering) => ordering,
        Err(_) => {
            failed = true;
            Ordering::Equal
        }
    });
    if failed {
        return Err(Unsupported::OutOfScope("unorderable_interval_endpoint"));
    }
    roots.dedup();
    Ok(roots)
}

pub(super) fn intervals_from_checks<F, G>(
    critical: &[QuadSurd],
    mut cell_holds: F,
    mut point_holds: G,
) -> Result<Vec<Interval>, Unsupported>
where
    F: FnMut(&QuadSurd) -> Result<bool, Unsupported>,
    G: FnMut(&QuadSurd) -> Result<bool, Unsupported>,
{
    let one = QuadSurd::from_rat(&Rat::one());
    let two = QuadSurd::from_rat(&Rat::from_i64(2));
    let zero = QuadSurd::from_rat(&Rat::zero());
    let mut raw = Vec::new();
    let Some(first) = critical.first() else {
        if cell_holds(&zero)? {
            raw.push(Interval::all_reals());
        }
        return coalesce_intervals(raw, &Condition::empty());
    };
    if cell_holds(&first.checked_sub(&one)?)? {
        raw.push(Interval::new(
            Bound::neg_inf(),
            Bound::open(first.to_expr()),
        )?);
    }
    for pair in critical.windows(2) {
        let [low, high] = pair else { continue };
        let sample = sample_between(low, high, &two)?;
        if cell_holds(&sample)? {
            raw.push(Interval::new(
                Bound::open(low.to_expr()),
                Bound::open(high.to_expr()),
            )?);
        }
    }
    let last = critical
        .last()
        .ok_or(Unsupported::OutOfScope("unorderable_interval_endpoint"))?;
    if cell_holds(&last.checked_add(&one)?)? {
        raw.push(Interval::new(
            Bound::open(last.to_expr()),
            Bound::pos_inf(),
        )?);
    }
    for root in critical {
        if point_holds(root)? {
            raw.push(Interval::point(root.to_expr()));
        }
    }
    coalesce_intervals(raw, &Condition::empty())
}

fn sample_between(
    low: &QuadSurd,
    high: &QuadSurd,
    two: &QuadSurd,
) -> Result<QuadSurd, Unsupported> {
    if let Ok(sum) = low.checked_add(high) {
        return sum.checked_div(two);
    }
    let radius = |s: &QuadSurd| -> Result<Rat, Unsupported> {
        let a_abs = if s.a().is_negative() {
            s.a().neg_val()
        } else {
            s.a().clone()
        };
        let b_abs = if s.b().is_negative() {
            s.b().neg_val()
        } else {
            s.b().clone()
        };
        let d_plus = Rat::from_int(s.d().clone())
            .checked_add(&Rat::one())
            .map_err(num_error)?;
        a_abs
            .checked_add(&b_abs.checked_mul(&d_plus).map_err(num_error)?)
            .map_err(num_error)
    };
    let bound = radius(low)?
        .checked_add(&radius(high)?)
        .map_err(num_error)?
        .checked_add(&Rat::one())
        .map_err(num_error)?;
    let (mut lo, mut hi, half) = (bound.neg_val(), bound, Rat::from_i64(2));
    for _ in 0..64 {
        let mid = lo
            .checked_add(&hi)
            .map_err(num_error)?
            .checked_div(&half)
            .map_err(num_error)?;
        let candidate = QuadSurd::from_rat(&mid);
        match (candidate.cmp_real(low)?, candidate.cmp_real(high)?) {
            (Ordering::Greater, Ordering::Less) => return Ok(candidate),
            (Ordering::Less | Ordering::Equal, _) => lo = mid,
            (_, Ordering::Greater | Ordering::Equal) => hi = mid,
        }
    }
    Err(Unsupported::OutOfScope("unorderable_interval_endpoint"))
}

pub(super) fn finish(
    current: &Expr,
    var: &SymbolId,
    intervals: Vec<Interval>,
    guards: Vec<Constraint>,
) -> Result<Option<KernelOutcome>, Unsupported> {
    if intervals.is_empty() {
        let answer = Answer::NoSolution {
            base_set: BaseSet::Real,
        };
        let mut result = outcome(
            current.clone(),
            Obligation::NoSolutionProof,
            Some(answer),
            Vec::new(),
        );
        result.guards = guards;
        return Ok(Some(result));
    }
    let answer = Answer::IntervalSet {
        var: var.clone(),
        intervals,
    };
    let mut result = outcome(
        current.clone(),
        Obligation::IntervalSignProof,
        Some(answer),
        Vec::new(),
    );
    result.guards = guards;
    Ok(Some(result))
}

/// Structural residual `left - right` or the expression itself.
pub(super) fn residual_expr(expr: &Expr) -> Expr {
    match expr {
        Expr::Rel(_, left, right) => Expr::add(vec![
            left.as_ref().clone(),
            Expr::mul(vec![Expr::int(-1), right.as_ref().clone()]),
        ]),
        _ => expr.clone(),
    }
}

/// One as an exact surd.
pub(super) fn one() -> QuadSurd {
    QuadSurd::from_rat(&Rat::one())
}

/// True when `point` lies in one of the answer intervals.
pub(super) fn point_in_intervals(
    point: &QuadSurd,
    intervals: &[Interval],
    inclusive: bool,
) -> bool {
    intervals.iter().any(|interval| {
        bound_ok(interval.lower(), point, inclusive, true)
            && bound_ok(interval.upper(), point, inclusive, false)
    })
}

fn bound_ok(bound: &Bound, point: &QuadSurd, inclusive: bool, lower: bool) -> bool {
    match bound.endpoint() {
        crate::ast::Endpoint::NegInf => lower,
        crate::ast::Endpoint::PosInf => !lower,
        crate::ast::Endpoint::Finite(expr) => {
            let Some(ordering) = QuadSurd::try_from_expr(expr)
                .ok()
                .flatten()
                .and_then(|value| value.cmp_real(point).ok())
            else {
                return false;
            };
            let interior = if lower {
                ordering == Ordering::Less
            } else {
                ordering == Ordering::Greater
            };
            interior || (inclusive && bound.is_inclusive() && ordering == Ordering::Equal)
        }
    }
}

/// True when `point` violates one of the chart's domain guards.
pub(super) fn guard_violated(guards: &[Constraint], var: &SymbolId, point: &QuadSurd) -> bool {
    guards.iter().any(|constraint| {
        let expr = match constraint {
            Constraint::NonZero(expr)
            | Constraint::NonNegative(expr)
            | Constraint::Positive(expr)
            | Constraint::Negative(expr)
            | Constraint::Zero(expr) => expr,
        };
        let mut bindings = BTreeMap::new();
        bindings.insert(var.clone(), point.to_expr());
        let substituted = super::parametric_helpers::substitute_into(expr, &bindings);
        let Some(sign) = exact_value(&substituted).and_then(|value| value.sign_real().ok()) else {
            return true;
        };
        match constraint {
            Constraint::NonZero(_) => sign == Ordering::Equal,
            Constraint::NonNegative(_) => sign == Ordering::Less,
            Constraint::Positive(_) => sign != Ordering::Greater,
            Constraint::Negative(_) => sign != Ordering::Less,
            Constraint::Zero(_) => sign != Ordering::Equal,
        }
    })
}

/// Exact value of a variable-free expression in `Q(sqrt(d))`.
pub(super) fn exact_value(expr: &Expr) -> Option<QuadSurd> {
    match expr {
        Expr::Int(value) => Some(QuadSurd::from_rat(&Rat::from_int(value.clone()))),
        Expr::Rat(value) => Some(QuadSurd::from_rat(value)),
        Expr::Add(items) => fold(
            items,
            QuadSurd::from_rat(&Rat::zero()),
            QuadSurd::checked_add,
        ),
        Expr::Mul(items) => fold(
            items,
            QuadSurd::from_rat(&Rat::one()),
            QuadSurd::checked_mul,
        ),
        Expr::Pow(base, exponent) => {
            let power = exponent_i64(exponent)?;
            let magnitude = u32::try_from(power.unsigned_abs()).ok()?;
            let value = exact_value(base)?.checked_pow(magnitude).ok()?;
            if power < 0 {
                QuadSurd::from_rat(&Rat::one()).checked_div(&value).ok()
            } else {
                Some(value)
            }
        }
        Expr::Func(FuncKind::Sqrt, args) => {
            let [argument] = args.as_slice() else {
                return None;
            };
            let value = exact_value(argument)?;
            if !value.b().is_zero() || value.a().is_negative() {
                return None;
            }
            QuadSurd::from_sqrt_rat(value.a()).ok()
        }
        Expr::Func(FuncKind::Abs, args) => {
            let [argument] = args.as_slice() else {
                return None;
            };
            let value = exact_value(argument)?;
            if value.sign_real().ok()? == Ordering::Less {
                value
                    .checked_mul(&QuadSurd::from_rat(&Rat::from_i64(-1)))
                    .ok()
            } else {
                Some(value)
            }
        }
        _ => None,
    }
}

fn fold(
    items: &[Expr],
    mut total: QuadSurd,
    combine: fn(&QuadSurd, &QuadSurd) -> Result<QuadSurd, Unsupported>,
) -> Option<QuadSurd> {
    for item in items {
        total = combine(&total, &exact_value(item)?).ok()?;
    }
    Some(total)
}

fn exponent_i64(expr: &Expr) -> Option<i64> {
    match expr {
        Expr::Int(value) => value.to_i64(),
        Expr::Rat(value) if value.is_integer() => value.numer().to_i64(),
        _ => None,
    }
}

/// True when the verifier can evaluate an exact test value for `expr`.
pub(super) fn test_value_supported(expr: &Expr) -> bool {
    match expr {
        Expr::Func(FuncKind::Abs, args) => args.iter().all(test_value_supported),
        Expr::Func(_, _) => false,
        Expr::Pow(base, exponent) => {
            exponent_i64(exponent).is_some()
                && test_value_supported(base)
                && test_value_supported(exponent)
        }
        Expr::Add(items) | Expr::Mul(items) | Expr::System(items) => {
            items.iter().all(test_value_supported)
        }
        Expr::Rel(_, left, right) => test_value_supported(left) && test_value_supported(right),
        _ => true,
    }
}
