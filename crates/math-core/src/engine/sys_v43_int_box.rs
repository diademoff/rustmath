//! Bounded 2-variable integer-system box derivation (positive-definite
//! quadratic ellipses/disks and linear-quadratic elimination) for v4.3.0.
#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use crate::ast::{Domain, Expr, RelOp, Solution, SymbolId, Unsupported};
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;

use super::constrained::{IntSetKind, IntSpec};
use super::eval::{expr_from_rat, tuple_satisfies_all};
use super::guards::{collect_intrinsic_guards, real_vars_of};
use super::helpers::{Tuple, build_tuple_solution, diff_expr};
use super::side_ineq::{ceil_expr, floor_expr};
use super::sym_sos::quad2_coeffs;

const MAX_BOX_POINTS: i64 = 4_096;

/// Route C2: Bounded 2-variable integer polynomial/inequality systems.
pub(super) fn solve_multivar_bounded_int(
    input: &Expr,
    rels: &[Expr],
    specs: &[IntSpec],
) -> Result<Option<Solution>, Unsupported> {
    if specs.len() != 2
        || specs.iter().any(|s| {
            !s.scale.is_one() || !s.shift.is_zero() || matches!(s.kind, IntSetKind::List(_))
        })
    {
        return Ok(None);
    }
    let all_vars = real_vars_of(rels);
    if all_vars.len() != 2 {
        return Ok(None);
    }
    let mut domain = Domain::real();
    rels.iter()
        .for_each(|r| collect_intrinsic_guards(r, &mut domain));
    let (x, y) = (&specs[0].var, &specs[1].var);
    if let Some((xl, xh, yl, yh)) = derive_2d_int_box(rels, specs, x, y) {
        let count = (xh - xl + 1).max(0).saturating_mul((yh - yl + 1).max(0));
        if count <= MAX_BOX_POINTS {
            let out = enumerate_2d_box(rels, (x, xl, xh), (y, yl, yh), &domain);
            let args = vec![Expr::int(xl), Expr::int(xh), Expr::int(yl), Expr::int(yh)];
            return Ok(Some(build_tuple_solution(
                input,
                all_vars,
                out,
                domain,
                "sys_v43_int_box",
                args,
                None,
            )));
        }
    }
    super::int_div::solve_2d_bilinear_divisors(input, rels, specs, &all_vars, &domain)
}

fn enumerate_2d_box(
    rels: &[Expr],
    xb: (&SymbolId, i64, i64),
    yb: (&SymbolId, i64, i64),
    domain: &Domain,
) -> Vec<Tuple> {
    let mut out = Vec::new();
    for xi in xb.1..=xb.2 {
        for yi in yb.1..=yb.2 {
            let t = BTreeMap::from([(xb.0.clone(), Expr::int(xi)), (yb.0.clone(), Expr::int(yi))]);
            if tuple_satisfies_all(rels, &t, domain) {
                out.push(t);
            }
        }
    }
    out
}

fn derive_2d_int_box(
    rels: &[Expr],
    specs: &[IntSpec],
    x: &SymbolId,
    y: &SymbolId,
) -> Option<(i64, i64, i64, i64)> {
    for rel in rels {
        if let Some(b) = pd_quad_2d_box(rel, x, y) {
            return Some(clamp_box_to_specs(b, specs, x, y));
        }
    }
    lin_quad_2d_box(rels, specs, x, y)
}

fn clamp_box_to_specs(
    (mut xl, xh, mut yl, yh): (i64, i64, i64, i64),
    specs: &[IntSpec],
    x: &SymbolId,
    y: &SymbolId,
) -> (i64, i64, i64, i64) {
    for s in specs {
        let min_v = match s.kind {
            IntSetKind::NatN => Some(1),
            IntSetKind::NonNegZ0 => Some(0),
            _ => None,
        };
        if let Some(m) = min_v {
            if &s.var == x {
                xl = xl.max(m);
            } else if &s.var == y {
                yl = yl.max(m);
            }
        }
    }
    (xl, xh, yl, yh)
}

fn pd_quad_2d_box(rel: &Expr, x: &SymbolId, y: &SymbolId) -> Option<(i64, i64, i64, i64)> {
    let poly = orient_le_zero_quad(rel, x, y)?;
    let (a, b, c, d, e, _f) = quad2_coeffs(&poly, x, y)?;
    if !a.is_positive() || !c.is_positive() {
        return None;
    }
    let four = Rat::from_i64(4);
    let det = four
        .checked_mul(&a)
        .ok()?
        .checked_mul(&c)
        .ok()?
        .checked_sub(&b.checked_mul(&b).ok()?)
        .ok()?;
    if !det.is_positive() {
        return None;
    }
    let (x0, y0) = quad2_center(&a, &b, &c, &d, &e, &det)?;
    let vals = BTreeMap::from([(x.clone(), x0.clone()), (y.clone(), y0.clone())]);
    let slack = poly.eval(&vals).ok()?.neg_val();
    if slack.is_negative() {
        return Some((1, 0, 1, 0));
    }
    let rx2 = slack
        .checked_mul(&four)
        .ok()?
        .checked_mul(&c)
        .ok()?
        .checked_div(&det)
        .ok()?;
    let ry2 = slack
        .checked_mul(&four)
        .ok()?
        .checked_mul(&a)
        .ok()?
        .checked_div(&det)
        .ok()?;
    let (rx, ry) = (isqrt_ceil_rat(&rx2)?, isqrt_ceil_rat(&ry2)?);
    Some((
        floor_expr(&expr_from_rat(&x0), true)?.checked_sub(rx)?,
        ceil_expr(&expr_from_rat(&x0), true)?.checked_add(rx)?,
        floor_expr(&expr_from_rat(&y0), true)?.checked_sub(ry)?,
        ceil_expr(&expr_from_rat(&y0), true)?.checked_add(ry)?,
    ))
}

fn orient_le_zero_quad(rel: &Expr, x: &SymbolId, y: &SymbolId) -> Option<MultiPoly> {
    let Expr::Rel(op, l, r) = rel else {
        return None;
    };
    let raw = MultiPoly::from_expr(&diff_expr(l, r)).ok()??;
    match op {
        RelOp::Lt | RelOp::Le => Some(raw),
        RelOp::Gt | RelOp::Ge => raw.checked_neg().ok(),
        RelOp::Eq => {
            let (a, _, _, _, _, _) = quad2_coeffs(&raw, x, y)?;
            if a.is_negative() {
                raw.checked_neg().ok()
            } else {
                Some(raw)
            }
        }
        RelOp::Neq => None,
    }
}

fn quad2_center(a: &Rat, b: &Rat, c: &Rat, d: &Rat, e: &Rat, det: &Rat) -> Option<(Rat, Rat)> {
    let two = Rat::from_i64(2);
    let x0 = b
        .checked_mul(e)
        .ok()?
        .checked_sub(&two.checked_mul(c).ok()?.checked_mul(d).ok()?)
        .ok()?
        .checked_div(det)
        .ok()?;
    let y0 = b
        .checked_mul(d)
        .ok()?
        .checked_sub(&two.checked_mul(a).ok()?.checked_mul(e).ok()?)
        .ok()?
        .checked_div(det)
        .ok()?;
    Some((x0, y0))
}

fn isqrt_ceil_rat(r: &Rat) -> Option<i64> {
    if r.is_negative() {
        return None;
    }
    let k = ceil_expr(&expr_from_rat(r), true)?;
    if k > 10_000 {
        return None;
    }
    let mut s = 0i64;
    while s * s < k {
        s += 1;
    }
    Some(s)
}

fn lin_quad_2d_box(
    rels: &[Expr],
    specs: &[IntSpec],
    x: &SymbolId,
    y: &SymbolId,
) -> Option<(i64, i64, i64, i64)> {
    let (y_lbs, y_ubs) = collect_y_bounds(rels, y);
    let (xl, xh) = derive_x_interval_from_y_bounds(&y_lbs, &y_ubs, x)?;
    if xh < xl || xh - xl > 128 {
        return None;
    }
    let (y_lo, y_hi) = sweep_y_bounds(xl, xh, &y_lbs, &y_ubs, x)?;
    Some(clamp_box_to_specs((xl, xh, y_lo, y_hi), specs, x, y))
}

fn collect_y_bounds(rels: &[Expr], y: &SymbolId) -> (Vec<MultiPoly>, Vec<MultiPoly>) {
    let (mut lbs, mut ubs) = (Vec::new(), Vec::new());
    for rel in rels {
        let Expr::Rel(op, l, r) = rel else { continue };
        let Ok(Some(poly)) = MultiPoly::from_expr(&diff_expr(l, r)) else {
            continue;
        };
        let coeffs = poly.coeffs_in(y);
        if coeffs.keys().any(|&d| d > 1) {
            continue;
        }
        let Some(cy) = coeffs.get(&1).and_then(MultiPoly::as_constant) else {
            continue;
        };
        let Ok(scale) = cy.checked_recip().map(|r| r.neg_val()) else {
            continue;
        };
        let c0 = coeffs.get(&0).cloned().unwrap_or_else(MultiPoly::zero);
        let Ok(rhs) = c0.checked_scale(&scale) else {
            continue;
        };
        let is_lb = matches!(
            (op, cy.is_positive()),
            (RelOp::Ge | RelOp::Gt, true) | (RelOp::Le | RelOp::Lt, false)
        );
        if is_lb {
            lbs.push(rhs);
        } else {
            ubs.push(rhs);
        }
    }
    (lbs, ubs)
}

fn derive_x_interval_from_y_bounds(
    lbs: &[MultiPoly],
    ubs: &[MultiPoly],
    x: &SymbolId,
) -> Option<(i64, i64)> {
    let (mut x_lo, mut x_hi): (Option<i64>, Option<i64>) = (None, None);
    for lb in lbs {
        for ub in ubs {
            let diff = lb.checked_sub(ub).ok()?;
            if let Some((a, b)) = univar_quad_le_zero_bounds(&diff, x) {
                x_lo = Some(x_lo.map_or(a, |p| p.max(a)));
                x_hi = Some(x_hi.map_or(b, |p| p.min(b)));
            }
        }
    }
    Some((x_lo?, x_hi?))
}

fn sweep_y_bounds(
    xl: i64,
    xh: i64,
    lbs: &[MultiPoly],
    ubs: &[MultiPoly],
    x: &SymbolId,
) -> Option<(i64, i64)> {
    let (mut y_lo, mut y_hi) = (i64::MAX, i64::MIN);
    for xi in xl..=xh {
        let m = BTreeMap::from([(x.clone(), Rat::from_i64(xi))]);
        let (mut cur_lo, mut cur_hi) = (i64::MIN, i64::MAX);
        for lb in lbs {
            cur_lo = cur_lo.max(ceil_expr(&expr_from_rat(&lb.eval(&m).ok()?), true)?);
        }
        for ub in ubs {
            cur_hi = cur_hi.min(floor_expr(&expr_from_rat(&ub.eval(&m).ok()?), true)?);
        }
        if cur_lo <= cur_hi {
            y_lo = y_lo.min(cur_lo);
            y_hi = y_hi.max(cur_hi);
        }
    }
    Some(if y_lo > y_hi { (1, 0) } else { (y_lo, y_hi) })
}

fn univar_quad_le_zero_bounds(poly: &MultiPoly, x: &SymbolId) -> Option<(i64, i64)> {
    let coeffs = poly.coeffs_in(x);
    if coeffs.keys().any(|&d| d > 2) {
        return None;
    }
    let a = coeffs.get(&2)?.as_constant()?.clone();
    if !a.is_positive() {
        return None;
    }
    let b = coeffs
        .get(&1)
        .and_then(MultiPoly::as_constant)
        .cloned()
        .unwrap_or_else(Rat::zero);
    let c = coeffs
        .get(&0)
        .and_then(MultiPoly::as_constant)
        .cloned()
        .unwrap_or_else(Rat::zero);
    let four = Rat::from_i64(4);
    let disc = b
        .checked_mul(&b)
        .ok()?
        .checked_sub(&four.checked_mul(&a).ok()?.checked_mul(&c).ok()?)
        .ok()?;
    if disc.is_negative() {
        return Some((1, 0));
    }
    let center = b
        .neg_val()
        .checked_div(&a.checked_mul(&Rat::from_i64(2)).ok()?)
        .ok()?;
    let rad2 = disc
        .checked_div(&four.checked_mul(&a).ok()?.checked_mul(&a).ok()?)
        .ok()?;
    let rad = isqrt_ceil_rat(&rad2)?;
    Some((
        floor_expr(&expr_from_rat(&center), true)?.checked_sub(rad)?,
        ceil_expr(&expr_from_rat(&center), true)?.checked_add(rad)?,
    ))
}
