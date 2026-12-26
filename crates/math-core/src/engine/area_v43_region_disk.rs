//! Exact disk + half-plane, disk-pair lens, and centered abs-wedge planar region area.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{Expr, FuncKind, MathConst, RelOp, SymbolId, Unsupported};
use crate::canon::canon;
use crate::canon::eval::rat_to_expr;
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;

#[path = "area_v43_region_disk_lines.rs"]
mod lines;

use lines::{
    AffineLine, parse_affine_line, parse_halfplane_ge, split_mul_factors, try_disk_line_product,
};

use super::surd::{
    acos_exact, circular_segment_area, const_rat, diff_expr, neg_surd, sqrt_surd_nonneg,
};

#[derive(Clone)]
pub(super) struct Disk {
    pub(super) cx: Rat,
    pub(super) cy: Rat,
    pub(super) r2: Rat,
}

/// Attempts all disk-based planar region area routes.
pub(super) fn try_solve_disk_region(
    rels: &[Expr],
    x: &SymbolId,
    y: &SymbolId,
) -> Result<Option<(Expr, Vec<Expr>)>, Unsupported> {
    if rels.len() == 1
        && let Some(res) = try_disk_pair_product(&rels[0], x, y)?
    {
        return Ok(Some(res));
    }
    if rels.len() == 2 {
        if let Some(res) = try_disk_halfplane(rels, x, y)? {
            return Ok(Some(res));
        }
        if let Some(res) = try_disk_line_product(rels, x, y)? {
            return Ok(Some(res));
        }
        if let Some(res) = try_disk_abs_wedge(rels, x, y)? {
            return Ok(Some(res));
        }
    }
    Ok(None)
}

pub(super) fn parse_disk_le(rel: &Expr, x: &SymbolId, y: &SymbolId) -> Option<Disk> {
    let Expr::Rel(op, lhs, rhs) = rel else {
        return None;
    };
    let le_expr = match op {
        RelOp::Le | RelOp::Lt => diff_expr(lhs, rhs),
        RelOp::Ge | RelOp::Gt => diff_expr(rhs, lhs),
        _ => return None,
    };
    parse_disk_poly(&MultiPoly::from_expr(&le_expr).ok()??, x, y)
}

fn parse_disk_poly(poly: &MultiPoly, x: &SymbolId, y: &SymbolId) -> Option<Disk> {
    let (mut ax2, mut ay2, mut ax, mut ay, mut c0) = (
        Rat::zero(),
        Rat::zero(),
        Rat::zero(),
        Rat::zero(),
        Rat::zero(),
    );
    for (mono, coeff) in poly.terms() {
        let ex = mono.get(x).copied().unwrap_or(0);
        let ey = mono.get(y).copied().unwrap_or(0);
        if !mono.keys().all(|s| s == x || s == y) {
            return None;
        }
        match (ex, ey) {
            (2, 0) => ax2 = ax2.checked_add(coeff).ok()?,
            (0, 2) => ay2 = ay2.checked_add(coeff).ok()?,
            (1, 0) => ax = ax.checked_add(coeff).ok()?,
            (0, 1) => ay = ay.checked_add(coeff).ok()?,
            (0, 0) => c0 = c0.checked_add(coeff).ok()?,
            _ => return None,
        }
    }
    if !ax2.is_positive() || ax2 != ay2 {
        return None;
    }
    let two_a = ax2.checked_mul(&Rat::from_i64(2)).ok()?;
    let cx = ax.neg_val().checked_div(&two_a).ok()?;
    let cy = ay.neg_val().checked_div(&two_a).ok()?;
    let r2 = cx
        .checked_mul(&cx)
        .ok()?
        .checked_add(&cy.checked_mul(&cy).ok()?)
        .ok()?
        .checked_sub(&c0.checked_div(&ax2).ok()?)
        .ok()?;
    r2.is_positive().then_some(Disk { cx, cy, r2 })
}

fn try_disk_halfplane(
    rels: &[Expr],
    x: &SymbolId,
    y: &SymbolId,
) -> Result<Option<(Expr, Vec<Expr>)>, Unsupported> {
    let (disk, line_rel) = if let Some(d) = parse_disk_le(&rels[0], x, y) {
        (d, &rels[1])
    } else if let Some(d) = parse_disk_le(&rels[1], x, y) {
        (d, &rels[0])
    } else {
        return Ok(None);
    };
    let Some(line) = parse_halfplane_ge(line_rel, x, y) else {
        return Ok(None);
    };
    let Some(area_raw) = disk_halfplane_area(&disk, &line) else {
        return Ok(None);
    };
    Ok(Some((canon(&area_raw)?, vec![area_raw])))
}

fn disk_halfplane_area(disk: &Disk, line: &AffineLine) -> Option<Expr> {
    let norm2 = line
        .a
        .checked_mul(&line.a)
        .ok()?
        .checked_add(&line.b.checked_mul(&line.b).ok()?)
        .ok()?;
    let norm = sqrt_surd_nonneg(&norm2)?;
    if norm.is_zero() {
        return None;
    }
    let val = line
        .a
        .checked_mul(&QuadSurd::from_rat(&disk.cx))
        .ok()?
        .checked_add(&line.b.checked_mul(&QuadSurd::from_rat(&disk.cy)).ok()?)
        .ok()?
        .checked_add(&line.c)
        .ok()?;
    let s = val.checked_div(&norm).ok()?;
    let r = QuadSurd::from_sqrt_rat(&disk.r2).ok()?;
    if s.cmp_real(&r).ok()? != Ordering::Less {
        return Some(Expr::mul(vec![
            rat_to_expr(&disk.r2),
            Expr::constant(MathConst::Pi),
        ]));
    }
    if s.cmp_real(&neg_surd(&r)?).ok()? != Ordering::Greater {
        return Some(Expr::int(0));
    }
    circular_segment_area(&disk.r2, &neg_surd(&s)?)
}

fn try_disk_pair_product(
    rel: &Expr,
    x: &SymbolId,
    y: &SymbolId,
) -> Result<Option<(Expr, Vec<Expr>)>, Unsupported> {
    let Expr::Rel(op, lhs, rhs) = rel else {
        return Ok(None);
    };
    if !matches!(op, RelOp::Le | RelOp::Lt | RelOp::Ge | RelOp::Gt) {
        return Ok(None);
    }
    let (prod_expr, want_le) = if const_rat(rhs).is_some_and(|r| r.is_zero()) {
        (lhs.as_ref(), matches!(op, RelOp::Le | RelOp::Lt))
    } else if const_rat(lhs).is_some_and(|r| r.is_zero()) {
        (rhs.as_ref(), matches!(op, RelOp::Ge | RelOp::Gt))
    } else {
        return Ok(None);
    };
    let Some((sign, factors)) = split_mul_factors(prod_expr) else {
        return Ok(None);
    };
    let [f0, f1] = factors.as_slice() else {
        return Ok(None);
    };
    let (Some((d1, s1)), Some((d2, s2))) =
        (parse_signed_disk(f0, x, y), parse_signed_disk(f1, x, y))
    else {
        return Ok(None);
    };
    if ((sign < 0) ^ (s1 < 0) ^ (s2 < 0)) == want_le {
        return Ok(None);
    }
    let Some(area_raw) = disk_sym_diff_area(&d1, &d2) else {
        return Ok(None);
    };
    Ok(Some((canon(&area_raw)?, vec![area_raw])))
}

fn parse_signed_disk(expr: &Expr, x: &SymbolId, y: &SymbolId) -> Option<(Disk, i8)> {
    let poly = MultiPoly::from_expr(expr).ok()??;
    if let Some(d) = parse_disk_poly(&poly, x, y) {
        return Some((d, 1));
    }
    parse_disk_poly(&poly.checked_neg().ok()?, x, y).map(|d| (d, -1))
}

fn disk_sym_diff_area(d1: &Disk, d2: &Disk) -> Option<Expr> {
    let dx = d1.cx.checked_sub(&d2.cx).ok()?;
    let dy = d1.cy.checked_sub(&d2.cy).ok()?;
    let dist2 = dx
        .checked_mul(&dx)
        .ok()?
        .checked_add(&dy.checked_mul(&dy).ok()?)
        .ok()?;
    let lens = disk_lens_area(d1, d2, &dist2)?;
    let sum_r2 = d1.r2.checked_add(&d2.r2).ok()?;
    let disks = Expr::mul(vec![rat_to_expr(&sum_r2), Expr::constant(MathConst::Pi)]);
    Some(diff_expr(&disks, &Expr::mul(vec![Expr::int(2), lens])))
}

fn disk_lens_area(d1: &Disk, d2: &Disk, dist2: &Rat) -> Option<Expr> {
    let min_r2 = if d1.r2 <= d2.r2 { &d1.r2 } else { &d2.r2 };
    if dist2.is_zero() {
        return Some(Expr::mul(vec![
            rat_to_expr(min_r2),
            Expr::constant(MathConst::Pi),
        ]));
    }
    let r1 = QuadSurd::from_sqrt_rat(&d1.r2).ok()?;
    let r2 = QuadSurd::from_sqrt_rat(&d2.r2).ok()?;
    let dist = QuadSurd::from_sqrt_rat(dist2).ok()?;
    if let Ok(sr) = r1.checked_add(&r2)
        && dist.cmp_real(&sr).ok()? != Ordering::Less
    {
        return Some(Expr::int(0));
    }
    let dr = if d1.r2 >= d2.r2 {
        r1.checked_sub(&r2).ok()
    } else {
        r2.checked_sub(&r1).ok()
    };
    if let Some(dr) = dr
        && dist.cmp_real(&dr).ok()? != Ordering::Greater
    {
        return Some(Expr::mul(vec![
            rat_to_expr(min_r2),
            Expr::constant(MathConst::Pi),
        ]));
    }
    let two_d = dist
        .checked_mul(&QuadSurd::from_rat(&Rat::from_i64(2)))
        .ok()?;
    let n1 = dist2.checked_add(&d1.r2).ok()?.checked_sub(&d2.r2).ok()?;
    let n2 = dist2.checked_add(&d2.r2).ok()?.checked_sub(&d1.r2).ok()?;
    let s1 = circular_segment_area(&d1.r2, &QuadSurd::from_rat(&n1).checked_div(&two_d).ok()?)?;
    let s2 = circular_segment_area(&d2.r2, &QuadSurd::from_rat(&n2).checked_div(&two_d).ok()?)?;
    Some(Expr::add(vec![s1, s2]))
}

fn try_disk_abs_wedge(
    rels: &[Expr],
    x: &SymbolId,
    y: &SymbolId,
) -> Result<Option<(Expr, Vec<Expr>)>, Unsupported> {
    let (disk, eq_rel) = if let Some(d) = parse_disk_le(&rels[0], x, y) {
        (d, &rels[1])
    } else if let Some(d) = parse_disk_le(&rels[1], x, y) {
        (d, &rels[0])
    } else {
        return Ok(None);
    };
    let Expr::Rel(RelOp::Eq, lhs, rhs) = eq_rel else {
        return Ok(None);
    };
    let Some((u_line, v_line)) =
        match_nested_abs_diff(lhs, rhs, x, y).or_else(|| match_nested_abs_diff(rhs, lhs, x, y))
    else {
        return Ok(None);
    };
    let Some(area_raw) = centered_abs_wedge_area(&disk, &u_line, &v_line) else {
        return Ok(None);
    };
    Ok(Some((canon(&area_raw)?, vec![area_raw])))
}

fn match_nested_abs_diff(
    abs_side: &Expr,
    rhs_side: &Expr,
    x: &SymbolId,
    y: &SymbolId,
) -> Option<(AffineLine, AffineLine)> {
    let Expr::Func(FuncKind::Abs, outer) = abs_side else {
        return None;
    };
    let [Expr::Add(terms)] = outer.as_slice() else {
        return None;
    };
    let mut flat = Vec::new();
    flatten_add_ref(terms, &mut flat);
    let [t0, t1] = flat.as_slice() else {
        return None;
    };
    let ((s0, e0), (s1, e1)) = (parse_signed_abs(t0)?, parse_signed_abs(t1)?);
    if s0 + s1 != 0 {
        return None;
    }
    let (u_e, v_e) = if s0 > 0 { (e0, e1) } else { (e1, e0) };
    let (u, v, r) = (
        parse_affine_line(u_e, x, y)?,
        parse_affine_line(v_e, x, y)?,
        parse_affine_line(rhs_side, x, y)?,
    );
    if line_sub_eq(&u, &v, &r) {
        Some((u, v))
    } else if line_sub_eq(&v, &u, &r) {
        Some((v, u))
    } else {
        None
    }
}

fn centered_abs_wedge_area(disk: &Disk, u: &AffineLine, v: &AffineLine) -> Option<Expr> {
    if !line_at_center(u, disk)?.is_zero() || !line_at_center(v, disk)?.is_zero() {
        return None;
    }
    let det =
        u.a.checked_mul(&v.b)
            .ok()?
            .checked_sub(&v.a.checked_mul(&u.b).ok()?)
            .ok()?;
    if det.is_zero() {
        return None;
    }
    let pos = det.sign_real().ok()? == Ordering::Greater;
    let (rvx, rvy) = if pos {
        (v.b.clone(), neg_surd(&v.a)?)
    } else {
        (neg_surd(&v.b)?, v.a.clone())
    };
    let (rux, ruy) = if pos {
        (neg_surd(&u.b)?, u.a.clone())
    } else {
        (u.b.clone(), neg_surd(&u.a)?)
    };
    let dot = rvx
        .checked_mul(&rux)
        .ok()?
        .checked_add(&rvy.checked_mul(&ruy).ok()?)
        .ok()?;
    let nv2 = rvx
        .checked_mul(&rvx)
        .ok()?
        .checked_add(&rvy.checked_mul(&rvy).ok()?)
        .ok()?;
    let nu2 = rux
        .checked_mul(&rux)
        .ok()?
        .checked_add(&ruy.checked_mul(&ruy).ok()?)
        .ok()?;
    let denom = sqrt_surd_nonneg(&nv2.checked_mul(&nu2).ok()?)?;
    let theta = acos_exact(&dot.checked_div(&denom).ok()?)?;
    let half_r2 = disk.r2.checked_div(&Rat::from_i64(2)).ok()?;
    Some(Expr::mul(vec![rat_to_expr(&half_r2), theta]))
}

fn line_at_center(l: &AffineLine, disk: &Disk) -> Option<QuadSurd> {
    l.a.checked_mul(&QuadSurd::from_rat(&disk.cx))
        .ok()?
        .checked_add(&l.b.checked_mul(&QuadSurd::from_rat(&disk.cy)).ok()?)
        .ok()?
        .checked_add(&l.c)
        .ok()
}

fn line_sub_eq(u: &AffineLine, v: &AffineLine, r: &AffineLine) -> bool {
    u.a.checked_sub(&v.a).ok().as_ref() == Some(&r.a)
        && u.b.checked_sub(&v.b).ok().as_ref() == Some(&r.b)
        && u.c.checked_sub(&v.c).ok().as_ref() == Some(&r.c)
}

fn flatten_add_ref<'a>(items: &'a [Expr], out: &mut Vec<&'a Expr>) {
    for item in items {
        match item {
            Expr::Add(inner) => flatten_add_ref(inner, out),
            other => out.push(other),
        }
    }
}

fn parse_signed_abs(expr: &Expr) -> Option<(i8, &Expr)> {
    if let Expr::Func(FuncKind::Abs, a) = expr {
        return (a.len() == 1).then_some((1, &a[0]));
    }
    let (sign, factors) = split_mul_factors(expr)?;
    let [Expr::Func(FuncKind::Abs, a)] = factors.as_slice() else {
        return None;
    };
    (a.len() == 1).then_some((sign, &a[0]))
}
