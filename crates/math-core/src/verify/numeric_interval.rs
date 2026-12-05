//! Deterministic numerical verification: adaptive sampling, Gauss-Legendre
//! quadrature, and directional limit sequences.

use crate::ast::{Answer, DivergenceKind, Expr, LimitDir, SymbolId};

use super::diff;
use super::numeric_eval::{
    Claim, GAUSS_NODES, GAUSS_WEIGHTS, candidates, diverges, eval_at, numeric_value,
    sequence_matches,
};
pub(crate) use super::numeric_scan::{has_interior_discontinuity, has_interior_discontinuity_for};

const SAMPLE_TARGET: usize = 24;
const MIN_SAMPLES: usize = 10;
const SAMPLE_LIMIT: f64 = 1e7;
const CENTRAL_STEP: f64 = 1e-6;

/// Classification of one directional endpoint limit for improper integrals.
#[derive(Clone, Copy, Debug, PartialEq)]
pub(crate) enum LimitOutcome {
    Finite(f64),
    PosInfinity,
    NegInfinity,
    DoesNotExist,
}

/// Combines `F(b-) - F(a+)` signed divergence kinds without sign inversion.
pub(crate) fn combine_ftc_divergence(
    upper: LimitOutcome,
    lower: LimitOutcome,
) -> Option<DivergenceKind> {
    use LimitOutcome::{DoesNotExist, Finite, NegInfinity, PosInfinity};
    match (upper, lower) {
        (Finite(_), Finite(_)) => None,
        (PosInfinity, Finite(_) | NegInfinity) | (Finite(_), NegInfinity) => {
            Some(DivergenceKind::PosInfinity)
        }
        (NegInfinity, Finite(_) | PosInfinity) | (Finite(_), PosInfinity) => {
            Some(DivergenceKind::NegInfinity)
        }
        (PosInfinity, PosInfinity)
        | (NegInfinity, NegInfinity)
        | (DoesNotExist, _)
        | (_, DoesNotExist) => Some(DivergenceKind::DoesNotExist),
    }
}

/// Independently differentiates `antideriv` and cross-checks it against
/// `integrand` on up to 24 domain-valid deterministic samples.
pub(crate) fn check_antiderivative_numeric(
    integrand: &Expr,
    antideriv: &Expr,
    var: &SymbolId,
) -> bool {
    let Ok(derivative) = diff::differentiate(antideriv, var) else {
        return false;
    };
    let mut valid = 0usize;
    for point in candidates() {
        let (Some(value), Some(slope)) = (
            eval_at(integrand, var, point),
            eval_at(&derivative, var, point),
        ) else {
            continue;
        };
        if value.abs() > SAMPLE_LIMIT || slope.abs() > SAMPLE_LIMIT {
            continue;
        }
        if (slope - value).abs() > 1e-8 * (1.0 + value.abs())
            || !central_agrees(antideriv, var, point, value)
        {
            return false;
        }
        valid += 1;
        if valid >= SAMPLE_TARGET {
            break;
        }
    }
    valid >= MIN_SAMPLES
}

fn central_agrees(antideriv: &Expr, var: &SymbolId, point: f64, value: f64) -> bool {
    let (Some(left), Some(right)) = (
        eval_at(antideriv, var, point - CENTRAL_STEP),
        eval_at(antideriv, var, point + CENTRAL_STEP),
    ) else {
        return true;
    };
    if left.abs() > SAMPLE_LIMIT || right.abs() > SAMPLE_LIMIT {
        return true;
    }
    let central = (right - left) / (2.0 * CENTRAL_STEP);
    (central - value).abs() <= 1e-4 * (1.0 + value.abs())
}

fn gauss8(integrand: &Expr, var: &SymbolId, a: f64, b: f64) -> Option<f64> {
    let (middle, half) = (0.5 * (a + b), 0.5 * (b - a));
    let mut total = 0.0;
    for (node, weight) in GAUSS_NODES.iter().zip(GAUSS_WEIGHTS.iter()) {
        let left = eval_at(integrand, var, middle - half * node)?;
        let right = eval_at(integrand, var, middle + half * node)?;
        total += weight * (left + right);
    }
    Some(half * total)
}

/// Adaptive composite 8-point Gauss-Legendre quadrature (exact for degree
/// `<= 15`), subdividing up to depth seven and handling reversed bounds `a > b`.
pub(crate) fn quadrature_gauss_legendre(
    integrand: &Expr,
    var: &SymbolId,
    a: f64,
    b: f64,
) -> Option<f64> {
    if !a.is_finite() || !b.is_finite() {
        return None;
    }
    if (a - b).abs() == 0.0 {
        return Some(0.0);
    }
    if a > b {
        return adaptive(integrand, var, b, a, 0).map(|value| -value);
    }
    adaptive(integrand, var, a, b, 0)
}

fn adaptive(integrand: &Expr, var: &SymbolId, a: f64, b: f64, depth: usize) -> Option<f64> {
    let coarse = gauss8(integrand, var, a, b)?;
    let middle = 0.5 * (a + b);
    if !(a < middle && middle < b) {
        return Some(coarse);
    }
    let fine = gauss8(integrand, var, a, middle)? + gauss8(integrand, var, middle, b)?;
    if (fine - coarse).abs() <= 1e-9 * (1.0 + fine.abs()) {
        return Some(fine);
    }
    if depth >= 7 {
        return ((fine - coarse).abs() <= 1e-4 * (1.0 + fine.abs())).then_some(fine);
    }
    let left = adaptive(integrand, var, a, middle, depth + 1)?;
    let right = adaptive(integrand, var, middle, b, depth + 1)?;
    Some(left + right)
}

fn claim_of(answer: &Answer) -> Option<Claim> {
    match answer {
        Answer::Expr(value) => Some(Claim::Finite(numeric_value(value)?)),
        Answer::Diverges { kind } => Some(Claim::Diverges(*kind)),
        _ => None,
    }
}

/// Validates a claimed limit against a deterministic directional sequence.
pub(crate) fn check_limit_numeric(
    body: &Expr,
    var: &SymbolId,
    point: &Expr,
    dir: LimitDir,
    claimed: &Answer,
) -> bool {
    let (Some(claim), Some(sides)) = (claim_of(claimed), sequences(body, var, point, dir)) else {
        return false;
    };
    if matches!(claim, Claim::Diverges(DivergenceKind::DoesNotExist)) {
        return check_dne(&sides);
    }
    sides.iter().all(|seq| sequence_matches(seq, &claim))
}

fn check_dne(sides: &[Vec<f64>]) -> bool {
    if sides.len() == 2 {
        let left = classify_seq(&sides[1]);
        let right = classify_seq(&sides[0]);
        return match (left, right) {
            (LimitOutcome::Finite(a), LimitOutcome::Finite(b)) => {
                (a - b).abs() > 1e-2 * (1.0 + a.abs().max(b.abs()))
            }
            (LimitOutcome::PosInfinity, LimitOutcome::PosInfinity)
            | (LimitOutcome::NegInfinity, LimitOutcome::NegInfinity) => false,
            _ => true,
        };
    }
    sides
        .first()
        .is_some_and(|seq| matches!(classify_seq(seq), LimitOutcome::DoesNotExist))
}

/// Classifies a single directional endpoint limit.
pub(crate) fn classify_endpoint_limit(
    body: &Expr,
    var: &SymbolId,
    point: &Expr,
    dir: LimitDir,
) -> Option<LimitOutcome> {
    let sides = sequences(body, var, point, dir)?;
    let seq = sides.first()?;
    Some(classify_seq(seq))
}

fn classify_seq(seq: &[f64]) -> LimitOutcome {
    if seq.len() < 3 {
        return LimitOutcome::DoesNotExist;
    }
    if diverges(seq, true) {
        return LimitOutcome::PosInfinity;
    }
    if diverges(seq, false) {
        return LimitOutcome::NegInfinity;
    }
    let last = seq[seq.len() - 1];
    let spread = (last - seq[seq.len() - 2])
        .abs()
        .max((last - seq[seq.len() - 3]).abs());
    if last.is_finite() && spread <= 1e-3 * (1.0 + last.abs()) {
        LimitOutcome::Finite(last)
    } else {
        LimitOutcome::DoesNotExist
    }
}

/// Returns a converged finite limit value from a directional sequence.
pub(crate) fn limit_value(body: &Expr, var: &SymbolId, point: &Expr, dir: LimitDir) -> Option<f64> {
    match classify_endpoint_limit(body, var, point, dir)? {
        LimitOutcome::Finite(value) => Some(value),
        _ => None,
    }
}

fn sequences(body: &Expr, var: &SymbolId, point: &Expr, dir: LimitDir) -> Option<Vec<Vec<f64>>> {
    if point.is_pos_infinity() || point.is_neg_infinity() {
        let sign = if point.is_pos_infinity() { 1.0 } else { -1.0 };
        let xs: Vec<f64> = (1..=6).map(|k| sign * 10f64.powi(k)).collect();
        return Some(vec![sequence(body, var, &xs)?]);
    }
    let center = numeric_value(point)?;
    if !center.is_finite() {
        return None;
    }
    // Cap scale so large centers still sample the local neighborhood accurately.
    let scale = center.abs().clamp(1.0, 100.0);
    let offsets = [1e-2, 1e-3, 1e-4, 1e-5, 1e-6];
    let signs: &[f64] = match dir {
        LimitDir::Both => &[1.0, -1.0],
        LimitDir::Right => &[1.0],
        LimitDir::Left => &[-1.0],
    };
    let mut sides = Vec::new();
    for &sign in signs {
        let xs: Vec<f64> = offsets.iter().map(|h| center + sign * h * scale).collect();
        sides.push(sequence(body, var, &xs)?);
    }
    Some(sides)
}

fn sequence(body: &Expr, var: &SymbolId, xs: &[f64]) -> Option<Vec<f64>> {
    xs.iter().map(|&x| eval_at(body, var, x)).collect()
}
