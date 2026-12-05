//! Invariant classification and exact measurement helpers for the
//! independent conic checker. Measurement helpers return `None` whenever an
//! exact value is unavailable so callers fail closed.

use core::cmp::Ordering;

use crate::ast::{ConicKind, ConicProperties, Expr, RelOp, SymbolId, VerifyFailure};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;

use super::eval::{self, Polynomial};

/// Exact point as quadratic-surd coordinates.
pub(super) type Point = (QuadSurd, QuadSurd);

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
    x: &SymbolId,
    y: &SymbolId,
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

fn q(value: i64) -> QuadSurd {
    QuadSurd::from_rat(&Rat::from_i64(value))
}

fn qadd(left: &QuadSurd, right: &QuadSurd) -> Result<QuadSurd, VerifyFailure> {
    left.checked_add(right)
        .map_err(|_| VerifyFailure::ConicMismatch)
}

fn qsub(left: &QuadSurd, right: &QuadSurd) -> Result<QuadSurd, VerifyFailure> {
    left.checked_sub(right)
        .map_err(|_| VerifyFailure::ConicMismatch)
}

pub(super) fn qmul(left: &QuadSurd, right: &QuadSurd) -> Result<QuadSurd, VerifyFailure> {
    left.checked_mul(right)
        .map_err(|_| VerifyFailure::ConicMismatch)
}

fn qdiv(left: &QuadSurd, right: &QuadSurd) -> Result<QuadSurd, VerifyFailure> {
    left.checked_div(right)
        .map_err(|_| VerifyFailure::ConicMismatch)
}

/// Reads the quadratic-part coefficients `(x^2, xy, y^2)`.
pub(super) fn quad_coeffs(
    poly: &Polynomial,
    x: &SymbolId,
    y: &SymbolId,
) -> Option<(QuadSurd, QuadSurd, QuadSurd)> {
    let zero = QuadSurd::from_rat(&Rat::zero());
    let (mut qa, mut qb, mut qc) = (zero.clone(), zero.clone(), zero);
    for (mon, coeff) in poly {
        if mon.keys().any(|name| name != x && name != y) {
            return None;
        }
        match (*mon.get(x).unwrap_or(&0), *mon.get(y).unwrap_or(&0)) {
            (2, 0) => qa = coeff.clone(),
            (1, 1) => qb = coeff.clone(),
            (0, 2) => qc = coeff.clone(),
            (0, 0) | (1, 0) | (0, 1) => {}
            _ => return None,
        }
    }
    Some((qa, qb, qc))
}

/// Reads a straight-line residual as `(x, y, constant)` coefficients.
pub(super) fn line_coeffs(
    residual: &Expr,
    x: &SymbolId,
    y: &SymbolId,
) -> Option<(QuadSurd, QuadSurd, QuadSurd)> {
    let poly = eval::polynomial(residual).ok().flatten()?;
    let zero = QuadSurd::from_rat(&Rat::zero());
    let (mut a, mut b, mut c) = (zero.clone(), zero.clone(), zero);
    for (mon, coeff) in &poly {
        if mon.keys().any(|name| name != x && name != y) {
            return None;
        }
        match (*mon.get(x).unwrap_or(&0), *mon.get(y).unwrap_or(&0)) {
            (1, 0) => a = coeff.clone(),
            (0, 1) => b = coeff.clone(),
            (0, 0) => c = coeff.clone(),
            _ => return None,
        }
    }
    if a.is_zero() && b.is_zero() {
        return None;
    }
    Some((a, b, c))
}

/// Null direction of the quadratic part, or the transverse axis fallback.
pub(super) fn axis_of(qa: &QuadSurd, qb: &QuadSurd, qc: &QuadSurd) -> Option<Point> {
    if !qa.is_zero() || !qb.is_zero() {
        Some((qb.clone(), qsub(&q(0), &qadd(qa, qa).ok()?).ok()?))
    } else if !qc.is_zero() {
        Some((qsub(&q(0), &qadd(qc, qc).ok()?).ok()?, qb.clone()))
    } else {
        None
    }
}

/// Exact center of a claimed conic.
pub(super) fn center_point(properties: &ConicProperties) -> Option<Point> {
    let (h, k) = properties
        .center
        .clone()
        .unwrap_or((Expr::int(0), Expr::int(0)));
    Some((eval::constant_value(&h)?, eval::constant_value(&k)?))
}

/// Reads exact coordinates of a claimed point.
pub(super) fn point_value(point: &(Expr, Expr)) -> Option<Point> {
    Some((
        eval::constant_value(&point.0)?,
        eval::constant_value(&point.1)?,
    ))
}

/// Transverse leg and squared semi-axis from symmetric vertices.
pub(super) fn hyperbola_axis(
    properties: &ConicProperties,
    origin: &Point,
) -> Option<(Point, QuadSurd)> {
    let [first, second] = properties.vertices.as_slice() else {
        return None;
    };
    let leg = |vertex: &(Expr, Expr)| sub2(&point_value(vertex)?, origin);
    let first_leg = leg(first)?;
    let second_leg = leg(second)?;
    if norm2(&first_leg)? != norm2(&second_leg)? {
        return None;
    }
    Some((first_leg, norm2(&second_leg)?))
}

/// Farthest vertex leg and squared distance, for the major axis.
pub(super) fn ellipse_major(
    properties: &ConicProperties,
    origin: &Point,
) -> Option<(Point, QuadSurd)> {
    let mut best: Option<(Point, QuadSurd)> = None;
    for vertex in &properties.vertices {
        let leg = sub2(&point_value(vertex)?, origin)?;
        let dist2 = norm2(&leg)?;
        let keep = match &best {
            Some((_, top)) => qsub(&dist2, top).ok()?.sign_real().ok()? == Ordering::Greater,
            None => true,
        };
        if keep {
            best = Some((leg, dist2));
        }
    }
    best
}

/// Squared slope of an asymptote against the transverse leg.
pub(super) fn asymptote_slope2(
    line: &Expr,
    axis: &Point,
    x: &SymbolId,
    y: &SymbolId,
) -> Option<QuadSurd> {
    let residual = relation_residual(line)?;
    let (a, b, _) = line_coeffs(&residual, x, y)?;
    let direction = (b, qsub(&q(0), &a).ok()?);
    let along = dot2(&direction, axis)?;
    if along.is_zero() {
        return None;
    }
    let across = dot2(&direction, &(qsub(&q(0), &axis.1).ok()?, axis.0.clone()))?;
    qdiv(&qmul(&across, &across).ok()?, &qmul(&along, &along).ok()?).ok()
}

/// Simultaneous substitution of both curve variables.
pub(super) fn substitute_pair(expr: &Expr, x: &SymbolId, u: &Expr, y: &SymbolId, v: &Expr) -> Expr {
    let go = |item: &Expr| substitute_pair(item, x, u, y, v);
    match expr {
        Expr::Symbol(name) if name == x => u.clone(),
        Expr::Symbol(name) if name == y => v.clone(),
        Expr::Pow(base, exponent) => Expr::pow(go(base), go(exponent)),
        Expr::Mul(items) => Expr::mul(items.iter().map(go).collect()),
        Expr::Add(items) => Expr::add(items.iter().map(go).collect()),
        Expr::Func(kind, args) => Expr::func(*kind, args.iter().map(go).collect()),
        Expr::System(items) => Expr::system(items.iter().map(go).collect()),
        Expr::Rel(op, left, right) => Expr::rel(*op, go(left), go(right)),
        _ => expr.clone(),
    }
}

/// Residual of an equation, or the expression itself.
pub(super) fn relation_residual(expr: &Expr) -> Option<Expr> {
    match expr {
        Expr::Rel(RelOp::Eq, left, right) => Some(Expr::add(vec![
            left.as_ref().clone(),
            Expr::mul(vec![Expr::int(-1), right.as_ref().clone()]),
        ])),
        _ => Some(expr.clone()),
    }
}

/// Exact quadratic-form value along a direction.
pub(super) fn qform(
    qa: &QuadSurd,
    qb: &QuadSurd,
    qc: &QuadSurd,
    direction: &Point,
) -> Option<QuadSurd> {
    let (dx, dy) = direction;
    let xx = qmul(dx, dx).ok()?;
    let xy = qmul(dx, dy).ok()?;
    let yy = qmul(dy, dy).ok()?;
    let first = qadd(&qmul(qa, &xx).ok()?, &qmul(qb, &xy).ok()?).ok()?;
    qadd(&first, &qmul(qc, &yy).ok()?).ok()
}

/// Exact dot product.
pub(super) fn dot2(first: &Point, second: &Point) -> Option<QuadSurd> {
    qadd(
        &qmul(&first.0, &second.0).ok()?,
        &qmul(&first.1, &second.1).ok()?,
    )
    .ok()
}

/// Exact squared length.
pub(super) fn norm2(point: &Point) -> Option<QuadSurd> {
    dot2(point, point)
}

/// Exact 2D cross product.
pub(super) fn cross2(first: &Point, second: &Point) -> Option<QuadSurd> {
    qsub(
        &qmul(&first.0, &second.1).ok()?,
        &qmul(&first.1, &second.0).ok()?,
    )
    .ok()
}

/// Exact point difference.
pub(super) fn sub2(first: &Point, second: &Point) -> Option<Point> {
    Some((
        qsub(&first.0, &second.0).ok()?,
        qsub(&first.1, &second.1).ok()?,
    ))
}

/// Exact line value at a point.
pub(super) fn eval_line(
    a: &QuadSurd,
    b: &QuadSurd,
    c: &QuadSurd,
    point: &Point,
) -> Option<QuadSurd> {
    let through = qadd(&qmul(a, &point.0).ok()?, &qmul(b, &point.1).ok()?).ok()?;
    qadd(&through, c).ok()
}

fn qsign(value: &QuadSurd) -> Option<Ordering> {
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
