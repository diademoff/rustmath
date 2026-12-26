//! Independent TCB verifier for 2-variable bounded integer systems (PD quadratic
//! ellipse/disk box and linear-quadratic elimination box), dispatching bilinear
//! divisor enumeration to `sys_v43_int_div_verify`.
#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use crate::ast::{Expr, RelOp, SymbolId};
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;

use super::super::obligations::VerificationContext;
use super::eval_v::{diff_expr, rat_expr, real_vars_tcb, tuple_valid};
use super::int_spec_v::{IntSetKindTcb, IntSpecTcb, ceil_expr_tcb, floor_expr_tcb};
use super::match_v::verify_expected_tuples;
use super::sos_v::{quad2_center_tcb, quad2_coeffs_tcb};

const MAX_BOX_POINTS_TCB: i64 = 4_096;

/// Independently certifies 2-variable integer solutions via bounded box or exact divisor search.
pub(super) fn verify_2d_int_box(
    ctx: &VerificationContext<'_>,
    rels: &[Expr],
    specs: &[IntSpecTcb],
) -> bool {
    if specs.len() != 2
        || specs.iter().any(|s| {
            !s.scale.is_one() || !s.shift.is_zero() || matches!(s.kind, IntSetKindTcb::List(_))
        })
    {
        return false;
    }
    let vars = real_vars_tcb(rels);
    if vars.len() != 2 || ctx.target_vars != vars.as_slice() {
        return false;
    }
    let (x, y) = (&specs[0].var, &specs[1].var);
    if x == y || !vars.contains(x) || !vars.contains(y) {
        return false;
    }
    if let Some((xl, xh, yl, yh)) = derive_2d_box_tcb(rels, specs, x, y) {
        let count = (xh - xl + 1).max(0).saturating_mul((yh - yl + 1).max(0));
        if count <= MAX_BOX_POINTS_TCB {
            let mut expected = Vec::new();
            for xi in xl..=xh {
                for yi in yl..=yh {
                    let t =
                        BTreeMap::from([(x.clone(), Expr::int(xi)), (y.clone(), Expr::int(yi))]);
                    if tuple_valid(ctx.original_problem, rels, &t) {
                        expected.push(t);
                    }
                }
            }
            return verify_expected_tuples(ctx, &vars, expected);
        }
    }
    if let Some(expected) =
        super::int_div_v::bilinear_divisors_tcb(ctx.original_problem, rels, specs, &vars)
    {
        return verify_expected_tuples(ctx, &vars, expected);
    }
    false
}

fn derive_2d_box_tcb(
    rels: &[Expr],
    specs: &[IntSpecTcb],
    x: &SymbolId,
    y: &SymbolId,
) -> Option<(i64, i64, i64, i64)> {
    for rel in rels {
        if let Some(b) = pd_quad_box_tcb(rel, x, y) {
            return Some(clamp_box_tcb(b, specs, x, y));
        }
    }
    lin_quad_box_tcb(rels, specs, x, y)
}

fn clamp_box_tcb(
    (mut xl, xh, mut yl, yh): (i64, i64, i64, i64),
    specs: &[IntSpecTcb],
    x: &SymbolId,
    y: &SymbolId,
) -> (i64, i64, i64, i64) {
    for s in specs {
        let min_v = match s.kind {
            IntSetKindTcb::NatN => Some(1),
            IntSetKindTcb::NonNegZ0 => Some(0),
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

fn pd_quad_box_tcb(rel: &Expr, x: &SymbolId, y: &SymbolId) -> Option<(i64, i64, i64, i64)> {
    let poly = orient_le_zero_tcb(rel, x, y)?;
    let (a, b, c, d, e, _) = quad2_coeffs_tcb(&poly, x, y)?;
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
    let (x0, y0) = quad2_center_tcb(&a, &b, &c, &d, &e, &det)?;
    let slack = poly
        .eval(&BTreeMap::from([
            (x.clone(), x0.clone()),
            (y.clone(), y0.clone()),
        ]))
        .ok()?
        .neg_val();
    if slack.is_negative() {
        return Some((1, 0, 1, 0));
    }
    let rx = isqrt_ceil_tcb(
        &slack
            .checked_mul(&four)
            .ok()?
            .checked_mul(&c)
            .ok()?
            .checked_div(&det)
            .ok()?,
    )?;
    let ry = isqrt_ceil_tcb(
        &slack
            .checked_mul(&four)
            .ok()?
            .checked_mul(&a)
            .ok()?
            .checked_div(&det)
            .ok()?,
    )?;
    Some((
        floor_expr_tcb(&rat_expr(&x0), true)?.checked_sub(rx)?,
        ceil_expr_tcb(&rat_expr(&x0), true)?.checked_add(rx)?,
        floor_expr_tcb(&rat_expr(&y0), true)?.checked_sub(ry)?,
        ceil_expr_tcb(&rat_expr(&y0), true)?.checked_add(ry)?,
    ))
}

fn orient_le_zero_tcb(rel: &Expr, x: &SymbolId, y: &SymbolId) -> Option<MultiPoly> {
    let Expr::Rel(op, l, r) = rel else {
        return None;
    };
    let raw = MultiPoly::from_expr(&diff_expr(l, r)).ok()??;
    match op {
        RelOp::Lt | RelOp::Le => Some(raw),
        RelOp::Gt | RelOp::Ge => raw.checked_neg().ok(),
        RelOp::Eq => {
            let (a, _, _, _, _, _) = quad2_coeffs_tcb(&raw, x, y)?;
            if a.is_negative() {
                raw.checked_neg().ok()
            } else {
                Some(raw)
            }
        }
        RelOp::Neq => None,
    }
}

fn isqrt_ceil_tcb(r: &Rat) -> Option<i64> {
    if r.is_negative() {
        return None;
    }
    let k = ceil_expr_tcb(&rat_expr(r), true)?;
    if k > 10_000 {
        return None;
    }
    let mut s = 0i64;
    while s * s < k {
        s += 1;
    }
    Some(s)
}

fn lin_quad_box_tcb(
    rels: &[Expr],
    specs: &[IntSpecTcb],
    x: &SymbolId,
    y: &SymbolId,
) -> Option<(i64, i64, i64, i64)> {
    let (lbs, ubs) = collect_y_bounds_tcb(rels, y);
    let (mut xl, mut xh): (Option<i64>, Option<i64>) = (None, None);
    for lb in &lbs {
        for ub in &ubs {
            if let Some((a, b)) = univar_quad_bounds_tcb(&lb.checked_sub(ub).ok()?, x) {
                xl = Some(xl.map_or(a, |p| p.max(a)));
                xh = Some(xh.map_or(b, |p| p.min(b)));
            }
        }
    }
    let (xl, xh) = (xl?, xh?);
    if xh < xl || xh - xl > 128 {
        return None;
    }
    let (y_lo, y_hi) = sweep_y_tcb(xl, xh, &lbs, &ubs, x)?;
    Some(clamp_box_tcb((xl, xh, y_lo, y_hi), specs, x, y))
}

fn collect_y_bounds_tcb(rels: &[Expr], y: &SymbolId) -> (Vec<MultiPoly>, Vec<MultiPoly>) {
    let (mut lbs, mut ubs) = (Vec::new(), Vec::new());
    for rel in rels {
        let Expr::Rel(op, l, r) = rel else { continue };
        let Ok(Some(poly)) = MultiPoly::from_expr(&diff_expr(l, r)) else {
            continue;
        };
        let cs = poly.coeffs_in(y);
        if cs.keys().any(|&d| d > 1) {
            continue;
        }
        let Some(cy) = cs.get(&1).and_then(MultiPoly::as_constant) else {
            continue;
        };
        let Ok(scale) = cy.checked_recip().map(|r| r.neg_val()) else {
            continue;
        };
        let c0 = cs.get(&0).cloned().unwrap_or_else(MultiPoly::zero);
        let Ok(rhs) = c0.checked_scale(&scale) else {
            continue;
        };
        let is_lb = matches!(
            (op, cy.is_positive()),
            (RelOp::Ge | RelOp::Gt, true) | (RelOp::Le | RelOp::Lt, false)
        );
        if is_lb {
            lbs.push(rhs)
        } else {
            ubs.push(rhs)
        };
    }
    (lbs, ubs)
}

fn sweep_y_tcb(
    xl: i64,
    xh: i64,
    lbs: &[MultiPoly],
    ubs: &[MultiPoly],
    x: &SymbolId,
) -> Option<(i64, i64)> {
    let (mut y_lo, mut y_hi) = (i64::MAX, i64::MIN);
    for xi in xl..=xh {
        let m = BTreeMap::from([(x.clone(), Rat::from_i64(xi))]);
        let (mut clo, mut chi) = (i64::MIN, i64::MAX);
        for lb in lbs {
            clo = clo.max(ceil_expr_tcb(&rat_expr(&lb.eval(&m).ok()?), true)?);
        }
        for ub in ubs {
            chi = chi.min(floor_expr_tcb(&rat_expr(&ub.eval(&m).ok()?), true)?);
        }
        if clo <= chi {
            y_lo = y_lo.min(clo);
            y_hi = y_hi.max(chi);
        }
    }
    Some(if y_lo > y_hi { (1, 0) } else { (y_lo, y_hi) })
}

fn univar_quad_bounds_tcb(poly: &MultiPoly, x: &SymbolId) -> Option<(i64, i64)> {
    let cs = poly.coeffs_in(x);
    if cs.keys().any(|&d| d > 2) {
        return None;
    }
    let a = cs.get(&2)?.as_constant()?.clone();
    if !a.is_positive() {
        return None;
    }
    let b = cs
        .get(&1)
        .and_then(MultiPoly::as_constant)
        .cloned()
        .unwrap_or_else(Rat::zero);
    let c = cs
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
    let rad = isqrt_ceil_tcb(
        &disc
            .checked_div(&four.checked_mul(&a).ok()?.checked_mul(&a).ok()?)
            .ok()?,
    )?;
    Some((
        floor_expr_tcb(&rat_expr(&center), true)?.checked_sub(rad)?,
        ceil_expr_tcb(&rat_expr(&center), true)?.checked_add(rad)?,
    ))
}
