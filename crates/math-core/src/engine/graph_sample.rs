//! Deterministic feature-centered fixed-point graph sampling.
//!
//! Only integer arithmetic and [`crate::num::fixed_eval`] are used here; no
//! platform floating-point or libm function is consulted.

use std::collections::BTreeSet;

use crate::ast::{Expr, SymbolId};
use crate::canon::surd::QuadSurd;
use crate::num::{Rat, fixed_eval};

const GRID_STEPS: i64 = 80;
const POLE_MARGIN: i64 = fixed_eval::SCALE / 2;
const JUMP: i128 = 100_000_000;

/// Builds deterministic graph segments that split at poles and jumps.
pub(super) fn samples(
    function: &Expr,
    var: &SymbolId,
    features: &[QuadSurd],
    breaks: &[QuadSurd],
) -> Vec<Vec<(i64, i64)>> {
    let low = -10 * fixed_eval::SCALE;
    let high = 10 * fixed_eval::SCALE;
    let break_points = fixed_values(breaks);
    let mut xs = BTreeSet::new();
    for step in 0..=GRID_STEPS {
        xs.insert(low + (high - low) * step / GRID_STEPS);
    }
    for feature in fixed_values(features) {
        for offset in [0, fixed_eval::SCALE / 2, -fixed_eval::SCALE / 2] {
            insert_clamped(&mut xs, feature + offset, low, high);
        }
    }
    for point in &break_points {
        for offset in [fixed_eval::SCALE / 4, -fixed_eval::SCALE / 4] {
            insert_clamped(&mut xs, point.saturating_add(offset), low, high);
        }
    }
    let points = thin(xs.into_iter().collect(), crate::ast::MAX_GRAPH_SAMPLES);
    segments(function, var, &points, &break_points)
}

fn insert_clamped(xs: &mut BTreeSet<i64>, value: i64, low: i64, high: i64) {
    if (low..=high).contains(&value) {
        xs.insert(value);
    }
}

fn fixed_values(values: &[QuadSurd]) -> Vec<i64> {
    let mut fixed = values.iter().filter_map(fixed_of).collect::<Vec<_>>();
    fixed.sort();
    fixed.dedup();
    fixed
}

fn thin(mut points: Vec<i64>, limit: usize) -> Vec<i64> {
    if points.len() <= limit || limit < 2 {
        return points;
    }
    let last = points.len() - 1;
    let mut kept = Vec::with_capacity(limit);
    for index in 0..limit {
        let source = index * last / (limit - 1);
        if kept.last() != Some(&points[source]) {
            kept.push(points[source]);
        }
    }
    points = kept;
    points
}

fn segments(
    function: &Expr,
    var: &SymbolId,
    points: &[i64],
    breaks: &[i64],
) -> Vec<Vec<(i64, i64)>> {
    let mut output = Vec::new();
    let mut current: Vec<(i64, i64)> = Vec::new();
    let mut previous: Option<i64> = None;
    for x in points {
        if breaks.iter().any(|point| (x - point).abs() <= POLE_MARGIN) {
            continue;
        }
        if let Some(prev) = previous
            && breaks.iter().any(|point| prev < *point && *point < *x)
        {
            flush(&mut output, &mut current);
            previous = None;
        }
        let Ok(y) = fixed_eval::eval(function, var, *x) else {
            flush(&mut output, &mut current);
            previous = None;
            continue;
        };
        if previous.is_some()
            && let Some((_, prev_y)) = current.last()
            && (i128::from(y) - i128::from(*prev_y)).abs() > JUMP
        {
            flush(&mut output, &mut current);
        }
        current.push((*x, y));
        previous = Some(*x);
    }
    flush(&mut output, &mut current);
    output
}

fn flush(output: &mut Vec<Vec<(i64, i64)>>, current: &mut Vec<(i64, i64)>) {
    if !current.is_empty() {
        output.push(std::mem::take(current));
    }
}

fn fixed_of(value: &QuadSurd) -> Option<i64> {
    let scale = i128::from(fixed_eval::SCALE);
    let mut total = scaled(value.a(), scale)?;
    if !value.b().is_zero() {
        let radicand = value.d().to_i64()?;
        let root = integer_sqrt(
            u128::try_from(radicand).ok()?
                * u128::try_from(fixed_eval::SCALE).ok()?
                * u128::try_from(fixed_eval::SCALE).ok()?,
        );
        let root = i128::try_from(root).ok()?;
        total = total.checked_add(scaled(value.b(), root)?)?;
    }
    i64::try_from(total).ok()
}

fn scaled(value: &Rat, factor: i128) -> Option<i128> {
    let numer = i128::from(value.numer().to_i64()?);
    let denom = i128::from(value.denom().to_i64()?);
    numer.checked_mul(factor)?.checked_div(denom)
}

fn integer_sqrt(value: u128) -> u128 {
    if value < 2 {
        return value;
    }
    let mut guess = value / 2 + 1;
    let mut next = (guess + value / guess) / 2;
    while next < guess {
        guess = next;
        next = (guess + value / guess) / 2;
    }
    guess
}
