//! 2D radical-domain polytope bounding for integer radical equations.
#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use crate::ast::{Expr, FuncKind, SymbolId};
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;

use super::super::parse::{
    DiophProblem, assignment_satisfies, ceil_rat_i64, floor_rat_i64, rat_map_to_expr_map,
};
use super::MAX_ENUM_POINTS;

/// Solves 2D integer radical equations bounded by linear radicand polytopes.
pub(super) fn try_2d_radical_polytope(
    prob: &DiophProblem,
) -> Option<Vec<BTreeMap<SymbolId, Expr>>> {
    if prob.vars.len() != 2 || !prob.all_integer() {
        return None;
    }
    let (x, y) = (&prob.vars[0], &prob.vars[1]);
    let mut halfplanes = Vec::new();
    for rel in &prob.rels {
        collect_2d_sqrt_halfplanes(rel, x, y, &mut halfplanes);
    }
    if halfplanes.len() < 3 {
        return None;
    }
    let (x_lo, x_hi, y_lo, y_hi) = bounded_polygon_box(&halfplanes)?;
    let xl = x_lo.max(prob.var_kind(x).min_int().unwrap_or(i64::MIN));
    let yl = y_lo.max(prob.var_kind(y).min_int().unwrap_or(i64::MIN));
    if xl > x_hi || yl > y_hi || (x_hi - xl + 1).checked_mul(y_hi - yl + 1)? > MAX_ENUM_POINTS {
        return None;
    }
    let mut out = Vec::new();
    for xv in xl..=x_hi {
        for yv in yl..=y_hi {
            let mut m = BTreeMap::new();
            m.insert(x.clone(), Rat::from_i64(xv));
            m.insert(y.clone(), Rat::from_i64(yv));
            if assignment_satisfies(prob, &m) {
                out.push(rat_map_to_expr_map(&m));
            }
        }
    }
    Some(out)
}

fn collect_2d_sqrt_halfplanes(
    expr: &Expr,
    x: &SymbolId,
    y: &SymbolId,
    out: &mut Vec<(Rat, Rat, Rat)>,
) {
    match expr {
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => {
            if let Ok(Some(p)) = MultiPoly::from_expr(&args[0])
                && let Some(hp) = extract_2d_linear(&p, x, y)
            {
                out.push(hp);
            }
            collect_2d_sqrt_halfplanes(&args[0], x, y, out);
        }
        Expr::Rel(_, l, r) => {
            collect_2d_sqrt_halfplanes(l, x, y, out);
            collect_2d_sqrt_halfplanes(r, x, y, out);
        }
        Expr::Add(xs) | Expr::Mul(xs) | Expr::Func(_, xs) => {
            for item in xs {
                collect_2d_sqrt_halfplanes(item, x, y, out);
            }
        }
        Expr::Pow(b, e) => {
            collect_2d_sqrt_halfplanes(b, x, y, out);
            collect_2d_sqrt_halfplanes(e, x, y, out);
        }
        _ => {}
    }
}

fn extract_2d_linear(poly: &MultiPoly, x: &SymbolId, y: &SymbolId) -> Option<(Rat, Rat, Rat)> {
    let (mut a, mut b, mut c) = (Rat::zero(), Rat::zero(), Rat::zero());
    for (mono, coeff) in poly.terms() {
        let (mut dx, mut dy) = (0u32, 0u32);
        for (sym, deg) in mono {
            if sym == x {
                dx = *deg;
            } else if sym == y {
                dy = *deg;
            } else {
                return None;
            }
        }
        match (dx, dy) {
            (1, 0) => a = coeff.clone(),
            (0, 1) => b = coeff.clone(),
            (0, 0) => c = coeff.clone(),
            _ => return None,
        }
    }
    (!a.is_zero() || !b.is_zero()).then_some((a, b, c))
}

fn feasible_vertices(hps: &[(Rat, Rat, Rat)]) -> Option<Vec<(Rat, Rat)>> {
    let mut verts = Vec::new();
    for i in 0..hps.len() {
        for j in (i + 1)..hps.len() {
            let (a1, b1, c1) = &hps[i];
            let (a2, b2, c2) = &hps[j];
            let det = a1
                .checked_mul(b2)
                .ok()?
                .checked_sub(&a2.checked_mul(b1).ok()?)
                .ok()?;
            if det.is_zero() {
                continue;
            }
            let vx = b1
                .checked_mul(c2)
                .ok()?
                .checked_sub(&b2.checked_mul(c1).ok()?)
                .ok()?
                .checked_div(&det)
                .ok()?;
            let vy = c1
                .checked_mul(a2)
                .ok()?
                .checked_sub(&c2.checked_mul(a1).ok()?)
                .ok()?
                .checked_div(&det)
                .ok()?;
            if hps.iter().all(|(a, b, c)| eval_hp(a, b, c, &vx, &vy)) {
                verts.push((vx, vy));
            }
        }
    }
    Some(verts)
}

pub(super) fn bounded_polygon_box(hps: &[(Rat, Rat, Rat)]) -> Option<(i64, i64, i64, i64)> {
    let verts = feasible_vertices(hps)?;
    if verts.is_empty() || !polygon_is_bounded(hps) {
        return None;
    }
    let (mut min_x, mut max_x) = (verts[0].0.clone(), verts[0].0.clone());
    let (mut min_y, mut max_y) = (verts[0].1.clone(), verts[0].1.clone());
    for (vx, vy) in &verts[1..] {
        if vx < &min_x {
            min_x = vx.clone();
        }
        if vx > &max_x {
            max_x = vx.clone();
        }
        if vy < &min_y {
            min_y = vy.clone();
        }
        if vy > &max_y {
            max_y = vy.clone();
        }
    }
    Some((
        ceil_rat_i64(&min_x)?,
        floor_rat_i64(&max_x)?,
        ceil_rat_i64(&min_y)?,
        floor_rat_i64(&max_y)?,
    ))
}

fn eval_hp(a: &Rat, b: &Rat, c: &Rat, x: &Rat, y: &Rat) -> bool {
    a.checked_mul(x)
        .and_then(|ax| b.checked_mul(y).and_then(|by| ax.checked_add(&by)))
        .and_then(|s| s.checked_add(c))
        .is_ok_and(|v| !v.is_negative())
}

fn polygon_is_bounded(hps: &[(Rat, Rat, Rat)]) -> bool {
    let mut has_edge = false;
    for (a, b, _) in hps {
        for (dx, dy) in [(b.neg_val(), a.clone()), (b.clone(), a.neg_val())] {
            if hps
                .iter()
                .all(|(ai, bi, _)| eval_hp(ai, bi, &Rat::zero(), &dx, &dy))
            {
                return false;
            }
        }
        has_edge = true;
    }
    has_edge
}
