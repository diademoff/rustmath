//! Conic foci, directrix, asymptote, and parabola-focus certificates.
//!
//! All helpers fail closed: any inexact step rejects the claimed answer.

use core::cmp::Ordering;

use crate::ast::{ConicKind, ConicProperties, Expr, SymbolId, VerifyFailure};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;

use super::conic_classify::{
    Point, asymptote_slope2, axis_of, center_point, cross2, dot2, ellipse_major, eval_line,
    hyperbola_axis, line_coeffs, norm2, point_value, qform, quad_coeffs, relation_residual, sub2,
    substitute_pair,
};
use super::eval::{self, Polynomial};

macro_rules! mismatch {
    ($expr:expr) => {
        $expr.ok_or(VerifyFailure::ConicMismatch)?
    };
}

pub(super) fn check_foci(
    properties: &ConicProperties,
    original: &Polynomial,
    x: &SymbolId,
    y: &SymbolId,
) -> Result<(), VerifyFailure> {
    if properties.kind == ConicKind::Circle {
        if let Some(center) = properties.center.as_ref() {
            for focus in &properties.foci {
                if focus != center {
                    return Err(VerifyFailure::ConicMismatch);
                }
            }
        }
        return Ok(());
    }
    match properties.kind {
        ConicKind::Parabola => check_parabola_focus(properties, original, x, y),
        ConicKind::Ellipse => check_ellipse_foci(properties),
        ConicKind::Hyperbola => check_hyperbola_foci(properties, x, y),
        _ => Ok(()),
    }
}

fn check_ellipse_foci(properties: &ConicProperties) -> Result<(), VerifyFailure> {
    let origin = center_point(properties).ok_or(VerifyFailure::ConicMismatch)?;
    let (_, major2) = ellipse_major(properties, &origin).ok_or(VerifyFailure::ConicMismatch)?;
    for focus in &properties.foci {
        let point = point_value(focus).ok_or(VerifyFailure::ConicMismatch)?;
        let leg = mismatch!(sub2(&point, &origin));
        if mismatch!(qsub(&mismatch!(norm2(&leg)), &major2))
            .sign_real()
            .ok()
            != Some(Ordering::Less)
        {
            return Err(VerifyFailure::ConicMismatch);
        }
    }
    Ok(())
}

pub(super) fn check_asymptotes(
    properties: &ConicProperties,
    original: &Polynomial,
    x: &SymbolId,
    y: &SymbolId,
) -> Result<(), VerifyFailure> {
    if properties.asymptotes.is_empty() {
        return Ok(());
    }
    if !matches!(
        properties.kind,
        ConicKind::Hyperbola | ConicKind::DegenerateLines
    ) {
        return Err(VerifyFailure::ConicMismatch);
    }
    let (qa, qb, qc) = quad_coeffs(original, x, y).ok_or(VerifyFailure::ConicMismatch)?;
    let (h, k) = properties
        .center
        .clone()
        .unwrap_or((Expr::int(0), Expr::int(0)));
    for asymptote in &properties.asymptotes {
        let line = relation_residual(asymptote).ok_or(VerifyFailure::ConicMismatch)?;
        let (a, b, _) = line_coeffs(&line, x, y).ok_or(VerifyFailure::ConicMismatch)?;
        let at_center = substitute_pair(&line, x, &h, y, &k);
        if !matches!(eval::constant_value(&at_center), Some(value) if value.is_zero()) {
            return Err(VerifyFailure::ConicMismatch);
        }
        let direction = (b, mismatch!(qneg(&a)));
        if mismatch!(qform(&qa, &qb, &qc, &direction)).is_zero() {
            continue;
        }
        return Err(VerifyFailure::ConicMismatch);
    }
    Ok(())
}

fn check_hyperbola_foci(
    properties: &ConicProperties,
    x: &SymbolId,
    y: &SymbolId,
) -> Result<(), VerifyFailure> {
    if properties.foci.len() != 2 {
        return Err(VerifyFailure::ConicMismatch);
    }
    let origin = center_point(properties).ok_or(VerifyFailure::ConicMismatch)?;
    let (axis, major2) = hyperbola_axis(properties, &origin).ok_or(VerifyFailure::ConicMismatch)?;
    let first = properties
        .asymptotes
        .first()
        .ok_or(VerifyFailure::ConicMismatch)?;
    let slope2 = asymptote_slope2(first, &axis, x, y).ok_or(VerifyFailure::ConicMismatch)?;
    let focal2 = mismatch!(qadd(&major2, &mismatch!(qmul(&major2, &slope2))));
    for focus in &properties.foci {
        let point = point_value(focus).ok_or(VerifyFailure::ConicMismatch)?;
        let leg = mismatch!(sub2(&point, &origin));
        if mismatch!(cross2(&leg, &axis)).is_zero() && mismatch!(norm2(&leg)) == focal2 {
            continue;
        }
        return Err(VerifyFailure::ConicMismatch);
    }
    Ok(())
}

fn check_parabola_focus(
    properties: &ConicProperties,
    original: &Polynomial,
    x: &SymbolId,
    y: &SymbolId,
) -> Result<(), VerifyFailure> {
    if properties.foci.len() != 1 {
        return Err(VerifyFailure::ConicMismatch);
    }
    let [focus] = properties.foci.as_slice() else {
        return Err(VerifyFailure::ConicMismatch);
    };
    let expected =
        parabola_focus(properties, original, x, y).ok_or(VerifyFailure::ConicMismatch)?;
    if point_value(focus).ok_or(VerifyFailure::ConicMismatch)? == expected {
        Ok(())
    } else {
        Err(VerifyFailure::ConicMismatch)
    }
}

fn parabola_focus(
    properties: &ConicProperties,
    original: &Polynomial,
    x: &SymbolId,
    y: &SymbolId,
) -> Option<Point> {
    let (qa, qb, qc) = quad_coeffs(original, x, y)?;
    let axis = axis_of(&qa, &qb, &qc)?;
    let across = (qneg(&axis.1)?, axis.0.clone());
    let origin = point_value(properties.vertices.first()?)?;
    let gradient = poly_gradient(original, x, y, &origin)?;
    if !dot2(&gradient, &across)?.is_zero() {
        return None;
    }
    let beta = dot2(&gradient, &axis)?;
    let alpha = qform(&qa, &qb, &qc, &across)?;
    if alpha.is_zero() || beta.is_zero() {
        return None;
    }
    let double = qadd(&alpha, &alpha)?;
    let shift = qdiv(&qneg(&beta)?, &qadd(&double, &double)?)?;
    let step = (qmul(&shift, &axis.0)?, qmul(&shift, &axis.1)?);
    Some((qadd(&origin.0, &step.0)?, qadd(&origin.1, &step.1)?))
}

fn poly_gradient(poly: &Polynomial, x: &SymbolId, y: &SymbolId, at: &Point) -> Option<Point> {
    let zero = QuadSurd::from_rat(&Rat::zero());
    let (mut gx, mut gy) = (zero.clone(), zero.clone());
    for (mon, coeff) in poly {
        if mon.keys().any(|name| name != x && name != y) {
            return None;
        }
        let xp = *mon.get(x).unwrap_or(&0);
        let yp = *mon.get(y).unwrap_or(&0);
        if xp > 2 || yp > 2 || xp + yp > 2 {
            return None;
        }
        if xp >= 1 {
            gx = qadd(&gx, &scaled_term(coeff, xp, &at.0, xp - 1, &at.1, yp)?)?;
        }
        if yp >= 1 {
            gy = qadd(&gy, &scaled_term(coeff, yp, &at.1, yp - 1, &at.0, xp)?)?;
        }
    }
    Some((gx, gy))
}

fn scaled_term(
    coeff: &QuadSurd,
    factor: i32,
    main: &QuadSurd,
    main_exp: i32,
    other: &QuadSurd,
    other_exp: i32,
) -> Option<QuadSurd> {
    let mut value = if factor == 2 {
        qadd(coeff, coeff)?
    } else {
        coeff.clone()
    };
    for _ in 0..main_exp {
        value = qmul(&value, main)?;
    }
    for _ in 0..other_exp {
        value = qmul(&value, other)?;
    }
    Some(value)
}

pub(super) fn check_directrices(
    properties: &ConicProperties,
    original: &Polynomial,
    x: &SymbolId,
    y: &SymbolId,
) -> Result<(), VerifyFailure> {
    if properties.directrices.is_empty() {
        return Ok(());
    }
    match properties.kind {
        ConicKind::Parabola => check_parabola_directrix(properties, original, x, y),
        ConicKind::Ellipse => check_eccentric_directrix(properties, None, x, y),
        ConicKind::Hyperbola => {
            let origin = center_point(properties).ok_or(VerifyFailure::ConicMismatch)?;
            let axis = hyperbola_axis(properties, &origin).ok_or(VerifyFailure::ConicMismatch)?;
            check_eccentric_directrix(properties, Some(axis), x, y)
        }
        _ => Err(VerifyFailure::ConicMismatch),
    }
}

fn check_parabola_directrix(
    properties: &ConicProperties,
    original: &Polynomial,
    x: &SymbolId,
    y: &SymbolId,
) -> Result<(), VerifyFailure> {
    let (Some(vertex), Some(focus)) = (properties.vertices.first(), properties.foci.first()) else {
        return Err(VerifyFailure::ConicMismatch);
    };
    let (qa, qb, qc) = quad_coeffs(original, x, y).ok_or(VerifyFailure::ConicMismatch)?;
    let axis = axis_of(&qa, &qb, &qc).ok_or(VerifyFailure::ConicMismatch)?;
    let origin = point_value(vertex).ok_or(VerifyFailure::ConicMismatch)?;
    let target = point_value(focus).ok_or(VerifyFailure::ConicMismatch)?;
    for line in &properties.directrices {
        let residual = relation_residual(line).ok_or(VerifyFailure::ConicMismatch)?;
        let (a, b, c) = line_coeffs(&residual, x, y).ok_or(VerifyFailure::ConicMismatch)?;
        let normal = mismatch!(cross2(&(a.clone(), b.clone()), &axis));
        if !normal.is_zero() {
            return Err(VerifyFailure::ConicMismatch);
        }
        let at_vertex = mismatch!(eval_line(&a, &b, &c, &origin));
        let at_focus = mismatch!(eval_line(&a, &b, &c, &target));
        if at_vertex.is_zero()
            || at_focus.is_zero()
            || at_vertex.sign_real().ok() != at_focus.sign_real().ok()
        {
            return Err(VerifyFailure::ConicMismatch);
        }
        let gap = mismatch!(qmul(&at_vertex, &at_vertex));
        let leg = mismatch!(sub2(&target, &origin));
        if gap != mismatch!(qmul(&mismatch!(norm2(&leg)), &mismatch!(norm2(&(a, b))))) {
            return Err(VerifyFailure::ConicMismatch);
        }
    }
    Ok(())
}

fn check_eccentric_directrix(
    properties: &ConicProperties,
    axis: Option<(Point, QuadSurd)>,
    x: &SymbolId,
    y: &SymbolId,
) -> Result<(), VerifyFailure> {
    let origin = center_point(properties).ok_or(VerifyFailure::ConicMismatch)?;
    let (axis, _) = match axis {
        Some(found) => found,
        None => ellipse_major(properties, &origin).ok_or(VerifyFailure::ConicMismatch)?,
    };
    let raw = properties
        .eccentricity
        .as_ref()
        .ok_or(VerifyFailure::ConicMismatch)?;
    let ecc = eval::constant_value(raw).ok_or(VerifyFailure::ConicMismatch)?;
    for line in &properties.directrices {
        let residual = relation_residual(line).ok_or(VerifyFailure::ConicMismatch)?;
        let (a, b, c) = line_coeffs(&residual, x, y).ok_or(VerifyFailure::ConicMismatch)?;
        if !mismatch!(cross2(&(a.clone(), b.clone()), &axis)).is_zero() {
            return Err(VerifyFailure::ConicMismatch);
        }
        let at_center = mismatch!(eval_line(&a, &b, &c, &origin));
        let aligned = mismatch!(dot2(&(a, b), &axis));
        if mismatch!(qmul(
            &mismatch!(qmul(&at_center, &ecc)),
            &mismatch!(qmul(&at_center, &ecc))
        )) != mismatch!(qmul(&aligned, &aligned))
        {
            return Err(VerifyFailure::ConicMismatch);
        }
    }
    Ok(())
}

fn qadd(left: &QuadSurd, right: &QuadSurd) -> Option<QuadSurd> {
    left.checked_add(right).ok()
}
fn qsub(left: &QuadSurd, right: &QuadSurd) -> Option<QuadSurd> {
    left.checked_sub(right).ok()
}
fn qmul(left: &QuadSurd, right: &QuadSurd) -> Option<QuadSurd> {
    left.checked_mul(right).ok()
}
fn qdiv(left: &QuadSurd, right: &QuadSurd) -> Option<QuadSurd> {
    left.checked_div(right).ok()
}
fn qneg(value: &QuadSurd) -> Option<QuadSurd> {
    QuadSurd::from_rat(&Rat::zero()).checked_sub(value).ok()
}
