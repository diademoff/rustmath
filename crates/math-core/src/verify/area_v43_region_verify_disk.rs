//! Independent TCB verifier for circular disk, half-plane, disk-pair lens,
//! and disk-line-product planar regions.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{Expr, MathConst, RelOp, SymbolId};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;

use super::super::numeric_eval::rat_expr;
use super::surd::{circular_segment_area_verified, const_rat, diff_expr};

#[path = "area_v43_region_verify_disk_lines.rs"]
mod lines;

#[derive(Clone)]
pub(super) struct Disk {
    pub(super) cx: Rat,
    pub(super) cy: Rat,
    pub(super) r2: Rat,
}

#[derive(Clone)]
pub(super) struct AffineLine {
    pub(super) a: QuadSurd,
    pub(super) b: QuadSurd,
    pub(super) c: QuadSurd,
}

/// Independently recomputes exact area for disk-based planar regions.
pub(super) fn recompute_disk_region(
    rels: &[Expr],
    x_var: &SymbolId,
    y_var: &SymbolId,
) -> Option<Expr> {
    if rels.len() == 1 {
        if let Some(area) = verify_disk_pair_product(&rels[0], x_var, y_var) {
            return Some(area);
        }
        if let Some(d) = parse_and_certify_disk_rel(&rels[0], x_var, y_var) {
            return Some(disk_area(&d));
        }
        return None;
    }
    if rels.len() != 2 {
        return None;
    }
    if let Some(area) = verify_disk_and_halfplane(rels, x_var, y_var) {
        return Some(area);
    }
    lines::verify_disk_and_line_product(rels, x_var, y_var)
}

pub(super) fn disk_area(d: &Disk) -> Expr {
    Expr::mul(vec![rat_expr(&d.r2), Expr::Const(MathConst::Pi)])
}

/// Parses a disk inequality `P(x, y) <= 0` and certifies `P == s*((x-cx)^2 + (y-cy)^2 - r^2)`.
pub(super) fn parse_and_certify_disk_rel(
    rel: &Expr,
    x_var: &SymbolId,
    y_var: &SymbolId,
) -> Option<Disk> {
    let Expr::Rel(op, lhs, rhs) = rel else {
        return None;
    };
    let le_expr = match op {
        RelOp::Le | RelOp::Lt => diff_expr(lhs, rhs),
        RelOp::Ge | RelOp::Gt => diff_expr(rhs, lhs),
        _ => return None,
    };
    let poly = MultiPoly::from_expr(&le_expr).ok().flatten()?;
    certify_disk_poly(&poly, x_var, y_var, true)
}

fn extract_quad_coeffs(poly: &MultiPoly, x_var: &SymbolId, y_var: &SymbolId) -> Option<[Rat; 6]> {
    let mut c = [
        Rat::zero(),
        Rat::zero(),
        Rat::zero(),
        Rat::zero(),
        Rat::zero(),
        Rat::zero(),
    ];
    for (mono, coeff) in poly.terms() {
        let (mut dx, mut dy) = (0u32, 0u32);
        for (sym, deg) in mono {
            if sym == x_var {
                dx = *deg;
            } else if sym == y_var {
                dy = *deg;
            } else {
                return None;
            }
        }
        let idx = match (dx, dy) {
            (2, 0) => 0,
            (0, 2) => 1,
            (1, 1) => 2,
            (1, 0) => 3,
            (0, 1) => 4,
            (0, 0) => 5,
            _ => return None,
        };
        c[idx] = coeff.clone();
    }
    Some(c)
}

/// Certifies `poly == scale * ((x - cx)^2 + (y - cy)^2 - r2)` as an exact `MultiPoly` identity.
fn certify_disk_poly(
    poly: &MultiPoly,
    x_var: &SymbolId,
    y_var: &SymbolId,
    require_pos: bool,
) -> Option<Disk> {
    let [a_xx, a_yy, a_xy, a_x, a_y, a_0] = extract_quad_coeffs(poly, x_var, y_var)?;
    if a_xx.is_zero() || a_xx != a_yy || !a_xy.is_zero() {
        return None;
    }
    if require_pos && !a_xx.is_positive() {
        return None;
    }
    let two_a = a_xx.checked_mul(&Rat::from_i64(2)).ok()?;
    let cx = a_x.neg_val().checked_div(&two_a).ok()?;
    let cy = a_y.neg_val().checked_div(&two_a).ok()?;
    let c0 = a_0.checked_div(&a_xx).ok()?;
    let r2 = cx
        .checked_mul(&cx)
        .ok()?
        .checked_add(&cy.checked_mul(&cy).ok()?)
        .ok()?
        .checked_sub(&c0)
        .ok()?;
    if !r2.is_positive() {
        return None;
    }
    let dx_p = MultiPoly::var(x_var.clone())
        .checked_sub(&MultiPoly::constant(cx.clone()))
        .ok()?;
    let dy_p = MultiPoly::var(y_var.clone())
        .checked_sub(&MultiPoly::constant(cy.clone()))
        .ok()?;
    let rebuilt = dx_p
        .checked_mul(&dx_p)
        .ok()?
        .checked_add(&dy_p.checked_mul(&dy_p).ok()?)
        .ok()?
        .checked_sub(&MultiPoly::constant(r2.clone()))
        .ok()?
        .checked_mul(&MultiPoly::constant(a_xx))
        .ok()?;
    if !poly.checked_sub(&rebuilt).ok()?.is_zero() {
        return None;
    }
    Some(Disk { cx, cy, r2 })
}

fn verify_disk_and_halfplane(rels: &[Expr], x_var: &SymbolId, y_var: &SymbolId) -> Option<Expr> {
    let (disk, other) = if let Some(d) = parse_and_certify_disk_rel(&rels[0], x_var, y_var) {
        (d, &rels[1])
    } else {
        let d = parse_and_certify_disk_rel(&rels[1], x_var, y_var)?;
        (d, &rels[0])
    };
    let Expr::Rel(op, lhs, rhs) = other else {
        return None;
    };
    let ge_expr = match op {
        RelOp::Ge | RelOp::Gt => diff_expr(lhs, rhs),
        RelOp::Le | RelOp::Lt => diff_expr(rhs, lhs),
        _ => return None,
    };
    let line = lines::parse_affine_line(&ge_expr, x_var, y_var)?;
    let n2 = line
        .a
        .checked_mul(&line.a)
        .ok()?
        .checked_add(&line.b.checked_mul(&line.b).ok()?)
        .ok()?;
    if !n2.b().is_zero() || !n2.a().is_positive() {
        return None;
    }
    let norm = QuadSurd::from_sqrt_rat(n2.a()).ok()?;
    let val = line
        .a
        .checked_mul(&QuadSurd::from_rat(&disk.cx))
        .ok()?
        .checked_add(&line.b.checked_mul(&QuadSurd::from_rat(&disk.cy)).ok()?)
        .ok()?
        .checked_add(&line.c)
        .ok()?;
    let d_signed = QuadSurd::from_rat(&Rat::zero())
        .checked_sub(&val.checked_div(&norm).ok()?)
        .ok()?;
    let r = QuadSurd::from_sqrt_rat(&disk.r2).ok()?;
    let neg_r = QuadSurd::from_rat(&Rat::zero()).checked_sub(&r).ok()?;
    if d_signed.cmp_real(&r).ok()? != Ordering::Less {
        return None;
    }
    if d_signed.cmp_real(&neg_r).ok()? != Ordering::Greater {
        return Some(disk_area(&disk));
    }
    circular_segment_area_verified(&disk.r2, &d_signed)
}

fn verify_disk_pair_product(rel: &Expr, x_var: &SymbolId, y_var: &SymbolId) -> Option<Expr> {
    let Expr::Rel(op, lhs, rhs) = rel else {
        return None;
    };
    if !matches!(op, RelOp::Le | RelOp::Lt | RelOp::Ge | RelOp::Gt) {
        return None;
    }
    let (prod, want_le) = if const_rat(rhs).is_some_and(|r| r.is_zero()) {
        (lhs.as_ref(), matches!(op, RelOp::Le | RelOp::Lt))
    } else if const_rat(lhs).is_some_and(|r| r.is_zero()) {
        (rhs.as_ref(), matches!(op, RelOp::Ge | RelOp::Gt))
    } else {
        return None;
    };
    let (f1, f2, sign_neg) = split_two_factors(prod)?;
    let p1 = MultiPoly::from_expr(f1).ok().flatten()?;
    let p2 = MultiPoly::from_expr(f2).ok().flatten()?;
    let d1 = certify_disk_poly(&p1, x_var, y_var, false)?;
    let d2 = certify_disk_poly(&p2, x_var, y_var, false)?;
    let lead1 = p1_lead_sign(&p1, x_var)?;
    let lead2 = p1_lead_sign(&p2, x_var)?;
    let effective_le = want_le ^ sign_neg ^ (lead1 < 0) ^ (lead2 < 0);
    if !effective_le {
        return None;
    }
    let lens = disk_lens_area_verified(&d1, &d2)?;
    Some(Expr::add(vec![
        disk_area(&d1),
        disk_area(&d2),
        Expr::mul(vec![Expr::int(-2), lens]),
    ]))
}

fn p1_lead_sign(poly: &MultiPoly, x_var: &SymbolId) -> Option<i8> {
    for (mono, coeff) in poly.terms() {
        if mono.len() == 1 && mono.get(x_var) == Some(&2) {
            return Some(if coeff.is_positive() { 1 } else { -1 });
        }
    }
    None
}

pub(super) fn split_two_factors(expr: &Expr) -> Option<(&Expr, &Expr, bool)> {
    let Expr::Mul(items) = expr else {
        return None;
    };
    let mut neg = false;
    let mut factors = Vec::new();
    for item in items {
        if let Some(r) = const_rat(item) {
            if r.is_zero() {
                return None;
            }
            if r.is_negative() {
                neg = !neg;
            }
        } else {
            factors.push(item);
        }
    }
    if factors.len() == 2 {
        Some((factors[0], factors[1], neg))
    } else {
        None
    }
}

fn disk_lens_area_verified(d1: &Disk, d2: &Disk) -> Option<Expr> {
    let dx = d2.cx.checked_sub(&d1.cx).ok()?;
    let dy = d2.cy.checked_sub(&d1.cy).ok()?;
    let dist2 = dx
        .checked_mul(&dx)
        .ok()?
        .checked_add(&dy.checked_mul(&dy).ok()?)
        .ok()?;
    if dist2.is_zero() {
        return Some(if d1.r2 <= d2.r2 {
            disk_area(d1)
        } else {
            disk_area(d2)
        });
    }
    let dist = QuadSurd::from_sqrt_rat(&dist2).ok()?;
    let r1 = QuadSurd::from_sqrt_rat(&d1.r2).ok()?;
    let r2 = QuadSurd::from_sqrt_rat(&d2.r2).ok()?;
    if dist.cmp_real(&r1.checked_add(&r2).ok()?).ok()? != Ordering::Less {
        return Some(Expr::int(0));
    }
    let diff_r = if d1.r2 >= d2.r2 {
        r1.checked_sub(&r2).ok()?
    } else {
        r2.checked_sub(&r1).ok()?
    };
    if dist.cmp_real(&diff_r).ok()? != Ordering::Greater {
        return Some(if d1.r2 <= d2.r2 {
            disk_area(d1)
        } else {
            disk_area(d2)
        });
    }
    let two_d = dist
        .checked_mul(&QuadSurd::from_rat(&Rat::from_i64(2)))
        .ok()?;
    let x1 = QuadSurd::from_rat(&dist2.checked_add(&d1.r2).ok()?.checked_sub(&d2.r2).ok()?)
        .checked_div(&two_d)
        .ok()?;
    let x2 = dist.checked_sub(&x1).ok()?;
    let seg1 = circular_segment_area_verified(&d1.r2, &x1)?;
    let seg2 = circular_segment_area_verified(&d2.r2, &x2)?;
    Some(Expr::add(vec![seg1, seg2]))
}
