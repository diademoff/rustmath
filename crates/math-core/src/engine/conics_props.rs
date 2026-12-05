//! Conic property extraction: center, axes, foci, directrices and asymptotes.
#![allow(clippy::too_many_arguments)]

use super::conics::{
    Coeffs, invariants, kind_of, one, parse, qadd, qdiv, qexpr, qmul, qsub, rat, square, sum_terms,
    term, zero,
};
use super::conics_rot::{
    asymptote_line, center, directrices, fill_circle, linear, mapped_point, rotated, rotation,
    rotation_expr, semi_axis, sorted_points,
};
use crate::ast::{ConicKind, ConicProperties, Expr, RelOp, SymbolId, Unsupported};
use crate::canon::surd::QuadSurd;

fn centered(a: &QuadSurd, c: &QuadSurd, f: &QuadSurd, x: &SymbolId, y: &SymbolId) -> Expr {
    Expr::rel(
        RelOp::Eq,
        sum_terms(vec![
            term(a, vec![square(x)]),
            term(c, vec![square(y)]),
            term(f, Vec::new()),
        ]),
        Expr::int(0),
    )
}

fn shifted_square(coeff: &QuadSurd, shift: &QuadSurd, var: &SymbolId) -> Option<Expr> {
    let base = Expr::add(vec![
        Expr::Symbol(var.clone()),
        Expr::mul(vec![Expr::int(-1), qexpr(shift)]),
    ]);
    term(coeff, vec![Expr::pow(base, Expr::int(2))])
}

fn shifted_constant(coeffs: &Coeffs, h: &QuadSurd, k: &QuadSurd) -> Result<QuadSurd, Unsupported> {
    let quadratic = qadd(
        &qadd(
            &qmul(&coeffs.a, &qmul(h, h)?)?,
            &qmul(&coeffs.b, &qmul(h, k)?)?,
        )?,
        &qmul(&coeffs.c, &qmul(k, k)?)?,
    )?;
    qsub(&coeffs.f, &quadratic)
}

fn centered_properties(
    kind: ConicKind,
    coeffs: &Coeffs,
    turn: &Coeffs,
    cos: &QuadSurd,
    sin: &QuadSurd,
    x: &SymbolId,
    y: &SymbolId,
) -> Result<ConicProperties, Unsupported> {
    let delta = invariants(coeffs)?.0;
    let (h, k) = center(coeffs, &delta)?;
    let f = shifted_constant(coeffs, &h, &k)?;
    let mut properties = ConicProperties {
        kind,
        canonical_eq: centered(&turn.a, &turn.c, &f, x, y),
        center: Some((qexpr(&h), qexpr(&k))),
        rotation: rotation_expr(coeffs, cos, sin),
        foci: Vec::new(),
        vertices: Vec::new(),
        eccentricity: None,
        asymptotes: Vec::new(),
        directrices: Vec::new(),
    };
    let origin = (h, k);
    match kind {
        ConicKind::Circle => fill_circle(&mut properties, turn, &f, cos, sin, &origin)?,
        ConicKind::Ellipse => {
            fill_ellipse(&mut properties, turn, &f, cos, sin, &origin, x, y)?;
        }
        ConicKind::Hyperbola => {
            fill_hyperbola(&mut properties, turn, &f, cos, sin, &origin, x, y)?;
        }
        _ => {}
    }
    Ok(properties)
}

fn fill_ellipse(
    properties: &mut ConicProperties,
    turn: &Coeffs,
    f: &QuadSurd,
    cos: &QuadSurd,
    sin: &QuadSurd,
    origin: &(QuadSurd, QuadSurd),
    x: &SymbolId,
    y: &SymbolId,
) -> Result<(), Unsupported> {
    let a2 = qdiv(&qsub(&zero(), f)?, &turn.a)?;
    let b2 = qdiv(&qsub(&zero(), f)?, &turn.c)?;
    let horizontal = a2.cmp_real(&b2)? != core::cmp::Ordering::Less;
    let (major2, minor2) = if horizontal {
        (a2.clone(), b2.clone())
    } else {
        (b2, a2)
    };
    let a = semi_axis(&major2)?;
    let b = semi_axis(&minor2)?;
    let (ux, uy, vx, vy) = if horizontal {
        (a.clone(), zero(), zero(), b.clone())
    } else {
        (zero(), a.clone(), b.clone(), zero())
    };
    let vertices = vec![
        mapped_point(&ux, &uy, cos, sin, origin)?,
        mapped_point(
            &qmul(&rat(-1), &ux)?,
            &qmul(&rat(-1), &uy)?,
            cos,
            sin,
            origin,
        )?,
        mapped_point(&vx, &vy, cos, sin, origin)?,
        mapped_point(
            &qmul(&rat(-1), &vx)?,
            &qmul(&rat(-1), &vy)?,
            cos,
            sin,
            origin,
        )?,
    ];
    properties.vertices = sorted_points(vertices);
    let c2 = qsub(&major2, &minor2)?;
    if c2.is_zero() {
        properties.foci = sorted_points(vec![mapped_point(&zero(), &zero(), cos, sin, origin)?]);
        properties.eccentricity = Some(Expr::int(0));
        return Ok(());
    }
    let c = semi_axis(&c2)?;
    let (fx, fy) = if horizontal {
        (c.clone(), zero())
    } else {
        (zero(), c)
    };
    properties.foci = sorted_points(vec![
        mapped_point(&fx, &fy, cos, sin, origin)?,
        mapped_point(
            &qmul(&rat(-1), &fx)?,
            &qmul(&rat(-1), &fy)?,
            cos,
            sin,
            origin,
        )?,
    ]);
    properties.eccentricity = Some(qexpr(&semi_axis(&qdiv(&c2, &major2)?)?));
    properties.directrices = directrices(&major2, &c2, horizontal, cos, sin, origin, x, y)?;
    Ok(())
}

fn fill_hyperbola(
    properties: &mut ConicProperties,
    turn: &Coeffs,
    f: &QuadSurd,
    cos: &QuadSurd,
    sin: &QuadSurd,
    origin: &(QuadSurd, QuadSurd),
    x: &SymbolId,
    y: &SymbolId,
) -> Result<(), Unsupported> {
    let minus_f = qsub(&zero(), f)?;
    let along_u = qmul(&minus_f, &turn.a)?.sign_real()? == core::cmp::Ordering::Greater;
    let (a2, b2) = if along_u {
        (qdiv(&minus_f, &turn.a)?, qdiv(f, &turn.c)?)
    } else {
        (qdiv(&minus_f, &turn.c)?, qdiv(f, &turn.a)?)
    };
    let a = semi_axis(&a2)?;
    let (ax, ay) = if along_u {
        (a.clone(), zero())
    } else {
        (zero(), a.clone())
    };
    properties.vertices = sorted_points(vec![
        mapped_point(&ax, &ay, cos, sin, origin)?,
        mapped_point(
            &qmul(&rat(-1), &ax)?,
            &qmul(&rat(-1), &ay)?,
            cos,
            sin,
            origin,
        )?,
    ]);
    let c2 = qadd(&a2, &b2)?;
    let c = semi_axis(&c2)?;
    let (fx, fy) = if along_u {
        (c.clone(), zero())
    } else {
        (zero(), c)
    };
    properties.foci = sorted_points(vec![
        mapped_point(&fx, &fy, cos, sin, origin)?,
        mapped_point(
            &qmul(&rat(-1), &fx)?,
            &qmul(&rat(-1), &fy)?,
            cos,
            sin,
            origin,
        )?,
    ]);
    properties.eccentricity = Some(qexpr(&semi_axis(&qdiv(&c2, &a2)?)?));
    let slope = semi_axis(&qdiv(&b2, &a2)?)?;
    let mut asymptotes = Vec::new();
    for sign in [&one(), &rat(-1)] {
        let k = qmul(sign, &slope)?;
        if let Some(expr) = asymptote_line(&k, along_u, cos, sin, origin, x, y) {
            asymptotes.push(expr);
        }
    }
    properties.asymptotes = sorted_exprs(asymptotes);
    properties.directrices = directrices(&a2, &c2, along_u, cos, sin, origin, x, y)?;
    Ok(())
}

fn zero_delta_properties(
    kind: ConicKind,
    coeffs: &Coeffs,
    turn: &Coeffs,
    cos: &QuadSurd,
    sin: &QuadSurd,
    x: &SymbolId,
    y: &SymbolId,
) -> Result<ConicProperties, Unsupported> {
    let mut properties = ConicProperties {
        kind,
        canonical_eq: Expr::rel(RelOp::Eq, qexpr(&turn.f), Expr::int(0)),
        center: None,
        rotation: rotation_expr(coeffs, cos, sin),
        foci: Vec::new(),
        vertices: Vec::new(),
        eccentricity: None,
        asymptotes: Vec::new(),
        directrices: Vec::new(),
    };
    let origin = (zero(), zero());
    if !turn.a.is_zero() {
        let h = qdiv(&qsub(&zero(), &turn.d)?, &qmul(&rat(2), &turn.a)?)?;
        let f = qsub(&turn.f, &qmul(&turn.a, &qmul(&h, &h)?)?)?;
        let canonical = sum_terms(vec![
            shifted_square(&turn.a, &h, x),
            term(&turn.e, vec![Expr::Symbol(y.clone())]),
            term(&f, Vec::new()),
        ]);
        properties.canonical_eq = Expr::rel(RelOp::Eq, canonical, Expr::int(0));
        if kind == ConicKind::Parabola && !turn.e.is_zero() {
            let v = qdiv(&qsub(&zero(), &f)?, &turn.e)?;
            let p = qdiv(&qsub(&zero(), &turn.e)?, &qmul(&rat(4), &turn.a)?)?;
            properties.vertices = sorted_points(vec![mapped_point(&h, &v, cos, sin, &origin)?]);
            properties.foci =
                sorted_points(vec![mapped_point(&h, &qadd(&v, &p)?, cos, sin, &origin)?]);
            let directrix = qsub(&v, &p)?;
            if let Some(line) = linear(&qsub(&zero(), sin)?, cos, &qsub(&zero(), &directrix)?, x, y)
            {
                properties.directrices = vec![line];
            }
            properties.eccentricity = Some(Expr::int(1));
        }
        return Ok(properties);
    }
    if !turn.c.is_zero() {
        let k = qdiv(&qsub(&zero(), &turn.e)?, &qmul(&rat(2), &turn.c)?)?;
        let f = qsub(&turn.f, &qmul(&turn.c, &qmul(&k, &k)?)?)?;
        let canonical = sum_terms(vec![
            shifted_square(&turn.c, &k, y),
            term(&turn.d, vec![Expr::Symbol(x.clone())]),
            term(&f, Vec::new()),
        ]);
        properties.canonical_eq = Expr::rel(RelOp::Eq, canonical, Expr::int(0));
        if kind == ConicKind::Parabola && !turn.d.is_zero() {
            let u = qdiv(&qsub(&zero(), &f)?, &turn.d)?;
            let p = qdiv(&qsub(&zero(), &turn.d)?, &qmul(&rat(4), &turn.c)?)?;
            properties.vertices = sorted_points(vec![mapped_point(&u, &k, cos, sin, &origin)?]);
            properties.foci =
                sorted_points(vec![mapped_point(&qadd(&u, &p)?, &k, cos, sin, &origin)?]);
            let directrix = qsub(&u, &p)?;
            if let Some(line) = linear(cos, sin, &qsub(&zero(), &directrix)?, x, y) {
                properties.directrices = vec![line];
            }
            properties.eccentricity = Some(Expr::int(1));
        }
    }
    Ok(properties)
}

pub(super) fn properties(problem: &Expr) -> Result<Option<ConicProperties>, Unsupported> {
    let Some((coeffs, x, y)) = parse(problem)? else {
        return Ok(None);
    };
    let kind = kind_of(&coeffs)?;
    let Some((cos, sin)) = rotation(&coeffs)? else {
        return Err(Unsupported::OutOfScope(super::conics::IRRATIONAL_ROTATION));
    };
    let turn = rotated(&coeffs, &cos, &sin)?;
    let delta = invariants(&coeffs)?.0;
    let props = if delta.is_zero() {
        zero_delta_properties(kind, &coeffs, &turn, &cos, &sin, &x, &y)?
    } else {
        centered_properties(kind, &coeffs, &turn, &cos, &sin, &x, &y)?
    };
    Ok(Some(props))
}

fn sorted_exprs(mut exprs: Vec<Expr>) -> Vec<Expr> {
    exprs.sort();
    exprs.dedup();
    exprs
}
