//! Invariant classification and exact measurement helpers for the
//! independent conic checker. Measurement helpers return `None` whenever an
//! exact value is unavailable so callers fail closed.

use core::cmp::Ordering;

use crate::ast::{ConicKind, VerifyFailure};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;

use super::eval::Polynomial;

pub(super) use super::conic_classify_helpers::{
    Point, asymptote_slope2, axis_of, center_point, cross2, dot2, ellipse_major, eval_line,
    hyperbola_axis, line_coeffs, norm2, point_value, qform, quad_coeffs, relation_residual, sub2,
    substitute_pair,
};

pub(super) struct Coeffs {
    a: QuadSurd,
    b: QuadSurd,
    c: QuadSurd,
    d: QuadSurd,
    e: QuadSurd,
    f: QuadSurd,
}

pub(super) fn coefficients(
    poly: &Polynomial,
    x: &crate::ast::SymbolId,
    y: &crate::ast::SymbolId,
) -> Result<Coeffs, VerifyFailure> {
    let zero = q(0);
    let mut coeffs = Coeffs {
        a: zero.clone(),
        b: zero.clone(),
        c: zero.clone(),
        d: zero.clone(),
        e: zero.clone(),
        f: zero,
    };
    for (monomial, value) in poly {
        let xp = *monomial.get(x).unwrap_or(&0);
        let yp = *monomial.get(y).unwrap_or(&0);
        let slot = match (xp, yp) {
            (2, 0) => &mut coeffs.a,
            (1, 1) => &mut coeffs.b,
            (0, 2) => &mut coeffs.c,
            (1, 0) => &mut coeffs.d,
            (0, 1) => &mut coeffs.e,
            (0, 0) => &mut coeffs.f,
            _ => return Err(VerifyFailure::ConicMismatch),
        };
        *slot = qadd(slot, value)?;
    }
    Ok(coeffs)
}

pub(super) fn invariants(c: &Coeffs) -> Result<(QuadSurd, QuadSurd), VerifyFailure> {
    let half_b = qdiv(&c.b, &q(2))?;
    let delta = qsub(&qmul(&c.a, &c.c)?, &qmul(&half_b, &half_b)?)?;
    let half_d = qdiv(&c.d, &q(2))?;
    let half_e = qdiv(&c.e, &q(2))?;
    let matrix = [
        [c.a.clone(), half_b.clone(), half_d.clone()],
        [half_b, c.c.clone(), half_e.clone()],
        [half_d, half_e, c.f.clone()],
    ];
    Ok((delta, det3(&matrix)?))
}

pub(super) fn classify(c: &Coeffs, delta: &QuadSurd, big_delta: &QuadSurd) -> Option<ConicKind> {
    let delta_sign = qsign(delta)?;
    let big_sign = qsign(big_delta)?;
    if delta_sign == Ordering::Equal {
        if big_sign == Ordering::Equal {
            return Some(parallel_lines(c));
        }
        return Some(ConicKind::Parabola);
    }
    if big_sign == Ordering::Equal {
        return Some(if delta_sign == Ordering::Greater {
            ConicKind::DegeneratePoint
        } else {
            ConicKind::DegenerateLines
        });
    }
    if delta_sign == Ordering::Less {
        return Some(ConicKind::Hyperbola);
    }
    let ratio_sign = qsign(&qdiv(big_delta, delta).ok()?)?;
    if ratio_sign == Ordering::Equal {
        return Some(ConicKind::DegeneratePoint);
    }
    if ratio_sign == qsign(&c.a)? {
        return Some(ConicKind::DegenerateEmpty);
    }
    if c.a == c.c && c.b.is_zero() {
        Some(ConicKind::Circle)
    } else {
        Some(ConicKind::Ellipse)
    }
}

fn parallel_lines(c: &Coeffs) -> ConicKind {
    // A rank-one quadratic either factors into two real lines or has no real point.
    let sample = |x: i64, y: i64| -> Option<Rat> {
        let x = Rat::from_i64(x);
        let y = Rat::from_i64(y);
        let mut value = c.f.a().clone();
        value = value.checked_add(&c.d.a().checked_mul(&x).ok()?).ok()?;
        value = value.checked_add(&c.e.a().checked_mul(&y).ok()?).ok()?;
        value = value
            .checked_add(&c.a.a().checked_mul(&x.checked_mul(&x).ok()?).ok()?)
            .ok()?;
        value = value
            .checked_add(&c.b.a().checked_mul(&x.checked_mul(&y).ok()?).ok()?)
            .ok()?;
        value = value
            .checked_add(&c.c.a().checked_mul(&y.checked_mul(&y).ok()?).ok()?)
            .ok()?;
        Some(value)
    };
    let mut signs = std::collections::BTreeSet::new();
    for x in -2..=2 {
        for y in -2..=2 {
            let Some(value) = sample(x, y) else {
                continue;
            };
            if value.is_zero() {
                return ConicKind::DegenerateLines;
            }
            signs.insert(value.is_positive());
            if signs.len() > 1 {
                return ConicKind::DegenerateLines;
            }
        }
    }
    ConicKind::DegenerateEmpty
}

pub(super) fn q(value: i64) -> QuadSurd {
    QuadSurd::from_rat(&Rat::from_i64(value))
}

pub(super) fn qadd(left: &QuadSurd, right: &QuadSurd) -> Result<QuadSurd, VerifyFailure> {
    left.checked_add(right)
        .map_err(|_| VerifyFailure::ConicMismatch)
}

pub(super) fn qsub(left: &QuadSurd, right: &QuadSurd) -> Result<QuadSurd, VerifyFailure> {
    left.checked_sub(right)
        .map_err(|_| VerifyFailure::ConicMismatch)
}

pub(super) fn qmul(left: &QuadSurd, right: &QuadSurd) -> Result<QuadSurd, VerifyFailure> {
    left.checked_mul(right)
        .map_err(|_| VerifyFailure::ConicMismatch)
}

pub(super) fn qdiv(left: &QuadSurd, right: &QuadSurd) -> Result<QuadSurd, VerifyFailure> {
    left.checked_div(right)
        .map_err(|_| VerifyFailure::ConicMismatch)
}

pub(super) fn qsign(value: &QuadSurd) -> Option<Ordering> {
    value.sign_real().ok()
}

fn det3(matrix: &[[QuadSurd; 3]; 3]) -> Result<QuadSurd, VerifyFailure> {
    let first = qmul(
        &matrix[0][0],
        &qsub(
            &qmul(&matrix[1][1], &matrix[2][2])?,
            &qmul(&matrix[1][2], &matrix[2][1])?,
        )?,
    )?;
    let second = qmul(
        &matrix[0][1],
        &qsub(
            &qmul(&matrix[1][0], &matrix[2][2])?,
            &qmul(&matrix[1][2], &matrix[2][0])?,
        )?,
    )?;
    let third = qmul(
        &matrix[0][2],
        &qsub(
            &qmul(&matrix[1][0], &matrix[2][1])?,
            &qmul(&matrix[1][1], &matrix[2][0])?,
        )?,
    )?;
    qsub(&qadd(&first, &third)?, &second)
}
