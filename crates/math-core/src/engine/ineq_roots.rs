//! Root extraction, interval bisection and sign-chart finishing helpers.

use core::cmp::Ordering;

use crate::ast::{
    Answer, BaseSet, Bound, Condition, Constraint, Expr, Interval, Obligation, SymbolId,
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
