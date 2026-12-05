//! Exact conic rotation, point mapping and straight-line helpers.
#![allow(clippy::too_many_arguments)]

use super::conics::{
    Coeffs, IRRATIONAL_ROTATION, one, qadd, qdiv, qexpr, qmul, qsub, rat, sum_terms, term, zero,
};
use crate::ast::{ConicProperties, Expr, RelOp, SymbolId, Unsupported};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;

/// Multiplies two exact values, folding pure radical products of any radicand.
pub(super) fn qvalue(left: &QuadSurd, right: &QuadSurd) -> Result<QuadSurd, Unsupported> {
    if left.b().is_zero() || right.b().is_zero() {
        return left.checked_mul(right);
    }
    if left.a().is_zero() && right.a().is_zero() {
        let coeff = left
            .b()
            .checked_mul(right.b())
            .map_err(|_| Unsupported::OutOfScope("conic_coefficient_budget"))?;
        let radicand = left
            .d()
            .checked_mul(right.d())
            .map_err(|_| Unsupported::OutOfScope("conic_coefficient_budget"))?;
        return QuadSurd::new(Rat::zero(), coeff, radicand);
    }
    left.checked_mul(right)
}

pub(super) fn sqrt_value(value: &QuadSurd) -> Result<QuadSurd, Unsupported> {
    if !value.b().is_zero() {
        return Err(Unsupported::OutOfScope(IRRATIONAL_ROTATION));
    }
    QuadSurd::from_sqrt_rat(value.a())
}

pub(super) fn rotation(coeffs: &Coeffs) -> Result<Option<(QuadSurd, QuadSurd)>, Unsupported> {
    if coeffs.b.is_zero() {
        return Ok(Some((one(), zero())));
    }
    let p = qsub(&coeffs.a, &coeffs.c)?;
    if p.is_zero() {
        let half = QuadSurd::new(
            Rat::zero(),
            Rat::new(crate::num::Int::one(), crate::num::Int::from_i64(2))
                .map_err(|_| Unsupported::OutOfScope("conic_coefficient_budget"))?,
            crate::num::Int::from_i64(2),
        )?;
        return Ok(Some((half.clone(), half)));
    }
    let radicand = qadd(&qmul(&p, &p)?, &qmul(&coeffs.b, &coeffs.b)?)?;
    if !radicand.b().is_zero() {
        return Ok(None);
    }
    let Some(root) = radicand
        .a()
        .checked_exact_sqrt()
        .map_err(|_| Unsupported::OutOfScope("conic_coefficient_budget"))?
    else {
        return Ok(None);
    };
    let r = QuadSurd::from_rat(&root);
    let cos2 = qdiv(&p, &r)?;
    let sin2 = qdiv(&coeffs.b, &r)?;
    let cos_sq = qdiv(&qadd(&one(), &cos2)?, &rat(2))?;
    let sin_sq = qdiv(&qsub(&one(), &cos2)?, &rat(2))?;
    let Ok(cos) = sqrt_value(&cos_sq) else {
        return Ok(None);
    };
    let Ok(mut sin) = sqrt_value(&sin_sq) else {
        return Ok(None);
    };
    if coeffs.b.sign_real()? == core::cmp::Ordering::Less {
        sin = qsub(&zero(), &sin)?;
    }
    let identity = qadd(&qmul(&cos, &cos)?, &qmul(&sin, &sin)?)?;
    let cross = qmul(&cos, &sin)?;
    if identity == one() && cross == qdiv(&sin2, &rat(2))? {
        return Ok(Some((cos, sin)));
    }
    Ok(None)
}

pub(super) fn rotated(
    coeffs: &Coeffs,
    cos: &QuadSurd,
    sin: &QuadSurd,
) -> Result<Coeffs, Unsupported> {
    let cc = qmul(cos, cos)?;
    let ss = qmul(sin, sin)?;
    let cs = qmul(cos, sin)?;
    let a = qadd(
        &qadd(&qmul(&coeffs.a, &cc)?, &qmul(&coeffs.b, &cs)?)?,
        &qmul(&coeffs.c, &ss)?,
    )?;
    let c = qadd(
        &qsub(&qmul(&coeffs.a, &ss)?, &qmul(&coeffs.b, &cs)?)?,
        &qmul(&coeffs.c, &cc)?,
    )?;
    let d = qadd(&qmul(&coeffs.d, cos)?, &qmul(&coeffs.e, sin)?)?;
    let e = qsub(&qmul(&coeffs.e, cos)?, &qmul(&coeffs.d, sin)?)?;
    Ok(Coeffs {
        a,
        b: zero(),
        c,
        d,
        e,
        f: coeffs.f.clone(),
    })
}

fn compatible(values: &[QuadSurd]) -> bool {
    let mut field = None;
    for value in values {
        if value.b().is_zero() {
            continue;
        }
        match &field {
            None => field = Some(value.d().clone()),
            Some(found) if found == value.d() => {}
            Some(_) => return false,
        }
    }
    true
}

pub(super) fn linear(
    a: &QuadSurd,
    b: &QuadSurd,
    c: &QuadSurd,
    x: &SymbolId,
    y: &SymbolId,
) -> Option<Expr> {
    if !compatible(&[a.clone(), b.clone(), c.clone()]) {
        return None;
    }
    let expr = sum_terms(vec![
        term(a, vec![Expr::Symbol(x.clone())]),
        term(b, vec![Expr::Symbol(y.clone())]),
        term(c, Vec::new()),
    ]);
    Some(Expr::rel(RelOp::Eq, expr, Expr::int(0)))
}

pub(super) fn map_point(
    u: &QuadSurd,
    v: &QuadSurd,
    cos: &QuadSurd,
    sin: &QuadSurd,
    origin: &(QuadSurd, QuadSurd),
) -> Result<(QuadSurd, QuadSurd), Unsupported> {
    let x = qadd(&origin.0, &qsub(&qvalue(cos, u)?, &qvalue(sin, v)?)?)?;
    let y = qadd(&origin.1, &qadd(&qvalue(sin, u)?, &qvalue(cos, v)?)?)?;
    Ok((x, y))
}

fn sorted_exprs(mut exprs: Vec<Expr>) -> Vec<Expr> {
    exprs.sort();
    exprs.dedup();
    exprs
}

fn offset(a: &QuadSurd, b: &QuadSurd, origin: &(QuadSurd, QuadSurd)) -> Option<QuadSurd> {
    qadd(&qmul(a, &origin.0).ok()?, &qmul(b, &origin.1).ok()?).ok()
}

pub(super) fn asymptote_line(
    slope: &QuadSurd,
    along_u: bool,
    cos: &QuadSurd,
    sin: &QuadSurd,
    origin: &(QuadSurd, QuadSurd),
    x: &SymbolId,
    y: &SymbolId,
) -> Option<Expr> {
    let (ax, ay) = if along_u {
        (
            qsub(&qsub(&zero(), sin).ok()?, &qmul(slope, cos).ok()?).ok()?,
            qsub(cos, &qmul(slope, sin).ok()?).ok()?,
        )
    } else {
        (
            qadd(cos, &qmul(slope, sin).ok()?).ok()?,
            qsub(sin, &qmul(slope, cos).ok()?).ok()?,
        )
    };
    let constant = qsub(&zero(), &offset(&ax, &ay, origin)?).ok()?;
    linear(&ax, &ay, &constant, x, y)
}

pub(super) fn directrices(
    major2: &QuadSurd,
    c2: &QuadSurd,
    horizontal: bool,
    cos: &QuadSurd,
    sin: &QuadSurd,
    origin: &(QuadSurd, QuadSurd),
    x: &SymbolId,
    y: &SymbolId,
) -> Result<Vec<Expr>, Unsupported> {
    let dist2 = qdiv(&qmul(major2, major2)?, c2)?;
    let Ok(dist) = sqrt_value(&dist2) else {
        return Ok(Vec::new());
    };
    let (ax, ay) = if horizontal {
        (cos.clone(), sin.clone())
    } else {
        (qsub(&zero(), sin)?, cos.clone())
    };
    let shift = match offset(&ax, &ay, origin) {
        Some(value) => value,
        None => return Ok(Vec::new()),
    };
    let mut lines = Vec::new();
    for sign in [&one(), &rat(-1)] {
        let constant = qsub(&qsub(&zero(), &shift)?, &qmul(sign, &dist)?)?;
        if let Some(line) = linear(&ax, &ay, &constant, x, y) {
            lines.push(line);
        }
    }
    Ok(sorted_exprs(lines))
}

pub(super) fn center(
    coeffs: &Coeffs,
    delta: &QuadSurd,
) -> Result<(QuadSurd, QuadSurd), Unsupported> {
    let four = rat(4);
    let denominator = qmul(delta, &four)?;
    let h = qdiv(
        &qsub(
            &qmul(&coeffs.b, &coeffs.e)?,
            &qmul(&rat(2), &qmul(&coeffs.c, &coeffs.d)?)?,
        )?,
        &denominator,
    )?;
    let k = qdiv(
        &qsub(
            &qmul(&rat(2), &qmul(&coeffs.a, &coeffs.e)?)?,
            &qmul(&coeffs.b, &coeffs.d)?,
        )?,
        &qmul(&denominator, &rat(-1))?,
    )?;
    Ok((h, k))
}

pub(super) fn semi_axis(value: &QuadSurd) -> Result<QuadSurd, Unsupported> {
    if value.sign_real()? == core::cmp::Ordering::Less {
        return Err(Unsupported::OutOfScope("conic_coefficient_budget"));
    }
    sqrt_value(value)
}

pub(super) fn rotation_expr(
    coeffs: &Coeffs,
    cos: &QuadSurd,
    sin: &QuadSurd,
) -> Option<(Expr, Expr)> {
    (!coeffs.b.is_zero()).then(|| (qexpr(cos), qexpr(sin)))
}

pub(super) fn fill_circle(
    properties: &mut ConicProperties,
    turn: &Coeffs,
    f: &QuadSurd,
    cos: &QuadSurd,
    sin: &QuadSurd,
    origin: &(QuadSurd, QuadSurd),
) -> Result<(), Unsupported> {
    let radius = semi_axis(&qdiv(&qsub(&zero(), f)?, &turn.a)?)?;
    let points = [(&radius, &zero()), (&zero(), &radius)];
    let mut vertices = Vec::new();
    for (u, v) in points {
        for sign in [&one(), &rat(-1)] {
            let du = qmul(sign, u)?;
            let dv = qmul(sign, v)?;
            vertices.push(mapped_point(&du, &dv, cos, sin, origin)?);
        }
    }
    properties.vertices = sorted_points(vertices);
    properties.foci = sorted_points(vec![mapped_point(&zero(), &zero(), cos, sin, origin)?]);
    properties.eccentricity = Some(Expr::int(0));
    Ok(())
}

pub(super) fn mapped_point(
    u: &QuadSurd,
    v: &QuadSurd,
    cos: &QuadSurd,
    sin: &QuadSurd,
    origin: &(QuadSurd, QuadSurd),
) -> Result<(Expr, Expr), Unsupported> {
    let point = map_point(u, v, cos, sin, origin)?;
    Ok((qexpr(&point.0), qexpr(&point.1)))
}

pub(super) fn sorted_points(mut points: Vec<(Expr, Expr)>) -> Vec<(Expr, Expr)> {
    points.sort();
    points.dedup();
    points
}
