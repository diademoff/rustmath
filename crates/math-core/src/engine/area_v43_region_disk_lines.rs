//! Disk intersected with a product of two affine lines via exact vertical strips.
#![forbid(unsafe_code)]

use core::cmp::Ordering;
use std::collections::BTreeMap;

use crate::ast::{Expr, FuncKind, RelOp, SymbolId, Unsupported};
use crate::canon::canon;
use crate::canon::eval::rat_to_expr;
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::verify::compare_verify::prove_real_ordering;

use super::super::strip::linear_surd_integral;
use super::super::surd::{
    const_rat, const_surd, diff_expr, neg_expr, neg_surd, quad_roots_surd, rational_between,
    semicircle_integral, sort_dedup_surds,
};
use super::{Disk, parse_disk_le};

#[derive(Clone)]
pub(super) struct AffineLine {
    pub(super) a: QuadSurd,
    pub(super) b: QuadSurd,
    pub(super) c: QuadSurd,
}

#[derive(Clone)]
#[allow(clippy::large_enum_variant)]
enum YBound {
    UpperSemi,
    LowerSemi,
    Line(QuadSurd, QuadSurd),
}

pub(super) fn try_disk_line_product(
    rels: &[Expr],
    x: &SymbolId,
    y: &SymbolId,
) -> Result<Option<(Expr, Vec<Expr>)>, Unsupported> {
    let Some((disk, l1, l2, eff_ge)) = parse_disk_and_line_pair(rels, x, y) else {
        return Ok(None);
    };
    let branches = if eff_ge {
        [(1i8, 1i8), (-1, -1)]
    } else {
        [(1, -1), (-1, 1)]
    };
    let mut parts = Vec::new();
    for (s1, s2) in branches {
        let (Some(h1), Some(h2)) = (scale_line(&l1, s1), scale_line(&l2, s2)) else {
            return Ok(None);
        };
        if let Some(a) = disk_two_halfplanes_area(&disk, &h1, &h2)? {
            parts.push(a);
        }
    }
    if parts.is_empty() {
        return Ok(None);
    }
    let sum = if parts.len() == 1 {
        parts[0].clone()
    } else {
        Expr::add(parts.clone())
    };
    Ok(Some((canon(&sum)?, parts)))
}

fn parse_disk_and_line_pair(
    rels: &[Expr],
    x: &SymbolId,
    y: &SymbolId,
) -> Option<(Disk, AffineLine, AffineLine, bool)> {
    let (disk, prod_rel) = if let Some(d) = parse_disk_le(&rels[0], x, y) {
        (d, &rels[1])
    } else {
        let d = parse_disk_le(&rels[1], x, y)?;
        (d, &rels[0])
    };
    let Expr::Rel(op, lhs, rhs) = prod_rel else {
        return None;
    };
    if !matches!(op, RelOp::Ge | RelOp::Gt | RelOp::Le | RelOp::Lt) {
        return None;
    }
    let (prod_expr, want_ge) = if const_rat(rhs).is_some_and(|r| r.is_zero()) {
        (lhs.as_ref(), matches!(op, RelOp::Ge | RelOp::Gt))
    } else if const_rat(lhs).is_some_and(|r| r.is_zero()) {
        (rhs.as_ref(), matches!(op, RelOp::Le | RelOp::Lt))
    } else {
        return None;
    };
    let (sign, factors) = split_mul_factors(prod_expr)?;
    let [f0, f1] = factors.as_slice() else {
        return None;
    };
    let (l1, l2) = (parse_affine_line(f0, x, y)?, parse_affine_line(f1, x, y)?);
    Some((disk, l1, l2, if sign < 0 { !want_ge } else { want_ge }))
}

fn disk_two_halfplanes_area(
    disk: &Disk,
    h1: &AffineLine,
    h2: &AffineLine,
) -> Result<Option<Expr>, Unsupported> {
    let Some(clipped) = collect_disk_breakpoints(disk, h1, h2) else {
        return Ok(None);
    };
    let mut pieces = Vec::new();
    for pair in clipped.windows(2) {
        if let Some(v) = integrate_disk_cell(disk, h1, h2, &pair[0], &pair[1]) {
            pieces.push(canon(&v)?);
        }
    }
    if pieces.is_empty() {
        return Ok(None);
    }
    Ok(Some(if pieces.len() == 1 {
        pieces.remove(0)
    } else {
        Expr::add(pieces)
    }))
}

fn collect_disk_breakpoints(
    disk: &Disk,
    h1: &AffineLine,
    h2: &AffineLine,
) -> Option<Vec<QuadSurd>> {
    let r = QuadSurd::from_sqrt_rat(&disk.r2).ok()?;
    let cx = QuadSurd::from_rat(&disk.cx);
    let (mut x_lo, mut x_hi) = (cx.checked_sub(&r).ok()?, cx.checked_add(&r).ok()?);
    let mut pts = vec![x_lo.clone(), x_hi.clone()];
    for line in [h1, h2] {
        if line.b.is_zero() {
            let vx = neg_surd(&line.c)?.checked_div(&line.a).ok()?;
            if line.a.sign_real().ok()? == Ordering::Greater {
                if vx.cmp_real(&x_lo).ok()? == Ordering::Greater {
                    x_lo = vx.clone();
                }
            } else if vx.cmp_real(&x_hi).ok()? == Ordering::Less {
                x_hi = vx.clone();
            }
            pts.push(vx);
        } else {
            pts.extend(line_circle_x_roots(disk, line).unwrap_or_default());
        }
    }
    if let Some(ix) = line_line_x(h1, h2) {
        pts.push(ix);
    }
    if x_lo.cmp_real(&x_hi).ok()? != Ordering::Less {
        return None;
    }
    let sorted = sort_dedup_surds(pts)?;
    Some(
        sorted
            .into_iter()
            .filter(|p| {
                p.cmp_real(&x_lo).ok() != Some(Ordering::Less)
                    && p.cmp_real(&x_hi).ok() != Some(Ordering::Greater)
            })
            .collect(),
    )
}

fn integrate_disk_cell(
    disk: &Disk,
    h1: &AffineLine,
    h2: &AffineLine,
    lo: &QuadSurd,
    hi: &QuadSurd,
) -> Option<Expr> {
    let mid = rational_between(lo, hi)?;
    let mid_s = QuadSurd::from_rat(&mid);
    let mut lowers = vec![YBound::LowerSemi];
    let mut uppers = vec![YBound::UpperSemi];
    for h in [h1, h2] {
        if h.b.is_zero() {
            let v = h.a.checked_mul(&mid_s).ok()?.checked_add(&h.c).ok()?;
            if v.sign_real().ok()? == Ordering::Less {
                return None;
            }
            continue;
        }
        let m = neg_surd(&h.a)?.checked_div(&h.b).ok()?;
        let c = neg_surd(&h.c)?.checked_div(&h.b).ok()?;
        if h.b.sign_real().ok()? == Ordering::Greater {
            lowers.push(YBound::Line(m, c));
        } else {
            uppers.push(YBound::Line(m, c));
        }
    }
    let (lo_b, lo_v) = pick_ybound(disk, &lowers, &mid, false)?;
    let (hi_b, hi_v) = pick_ybound(disk, &uppers, &mid, true)?;
    if prove_real_ordering(&hi_v, &lo_v, 0) != Some(Ordering::Greater) {
        return None;
    }
    Some(diff_expr(
        &integrate_ybound(disk, &hi_b, lo, hi)?,
        &integrate_ybound(disk, &lo_b, lo, hi)?,
    ))
}

fn eval_ybound(disk: &Disk, b: &YBound, x: &Rat) -> Option<Expr> {
    match b {
        YBound::UpperSemi | YBound::LowerSemi => {
            let dx = x.checked_sub(&disk.cx).ok()?;
            let rad = disk.r2.checked_sub(&dx.checked_mul(&dx).ok()?).ok()?;
            if rad.is_negative() {
                return None;
            }
            let s = Expr::func(FuncKind::Sqrt, vec![rat_to_expr(&rad)]);
            let signed = if matches!(b, YBound::UpperSemi) {
                s
            } else {
                neg_expr(&s)
            };
            Some(Expr::add(vec![rat_to_expr(&disk.cy), signed]))
        }
        YBound::Line(m, c) => Some(
            m.checked_mul(&QuadSurd::from_rat(x))
                .ok()?
                .checked_add(c)
                .ok()?
                .to_expr(),
        ),
    }
}

fn pick_ybound(disk: &Disk, bs: &[YBound], x: &Rat, want_min: bool) -> Option<(YBound, Expr)> {
    let mut best = bs[0].clone();
    let mut best_v = eval_ybound(disk, &best, x)?;
    for cand in &bs[1..] {
        let v = eval_ybound(disk, cand, x)?;
        let ord = prove_real_ordering(&v, &best_v, 0)?;
        let better = if want_min {
            ord == Ordering::Less
        } else {
            ord == Ordering::Greater
        };
        if better {
            best = cand.clone();
            best_v = v;
        }
    }
    Some((best, best_v))
}

fn integrate_ybound(disk: &Disk, b: &YBound, lo: &QuadSurd, hi: &QuadSurd) -> Option<Expr> {
    match b {
        YBound::UpperSemi | YBound::LowerSemi => {
            let cy_int = linear_surd_integral(
                &QuadSurd::from_rat(&Rat::zero()),
                &QuadSurd::from_rat(&disk.cy),
                lo,
                hi,
            )?;
            let semi = semicircle_integral(&disk.r2, &disk.cx, lo, hi)?;
            let signed = if matches!(b, YBound::UpperSemi) {
                semi
            } else {
                neg_expr(&semi)
            };
            Some(Expr::add(vec![cy_int, signed]))
        }
        YBound::Line(m, c) => linear_surd_integral(m, c, lo, hi),
    }
}

fn line_circle_x_roots(disk: &Disk, line: &AffineLine) -> Option<Vec<QuadSurd>> {
    let m = neg_surd(&line.a)?.checked_div(&line.b).ok()?;
    let k = neg_surd(&line.c)?
        .checked_div(&line.b)
        .ok()?
        .checked_sub(&QuadSurd::from_rat(&disk.cy))
        .ok()?;
    let one = QuadSurd::from_rat(&Rat::one());
    let two = QuadSurd::from_rat(&Rat::from_i64(2));
    let cx = QuadSurd::from_rat(&disk.cx);
    let qa = one.checked_add(&m.checked_mul(&m).ok()?).ok()?;
    let qb = two
        .checked_mul(&m.checked_mul(&k).ok()?.checked_sub(&cx).ok()?)
        .ok()?;
    let qc = cx
        .checked_mul(&cx)
        .ok()?
        .checked_add(&k.checked_mul(&k).ok()?)
        .ok()?
        .checked_sub(&QuadSurd::from_rat(&disk.r2))
        .ok()?;
    quad_roots_surd(&qa, &qb, &qc)
}

fn line_line_x(l1: &AffineLine, l2: &AffineLine) -> Option<QuadSurd> {
    let det =
        l1.a.checked_mul(&l2.b)
            .ok()?
            .checked_sub(&l2.a.checked_mul(&l1.b).ok()?)
            .ok()?;
    if det.is_zero() {
        return None;
    }
    let num =
        l1.b.checked_mul(&l2.c)
            .ok()?
            .checked_sub(&l2.b.checked_mul(&l1.c).ok()?)
            .ok()?;
    num.checked_div(&det).ok()
}

pub(super) fn parse_halfplane_ge(rel: &Expr, x: &SymbolId, y: &SymbolId) -> Option<AffineLine> {
    let Expr::Rel(op, lhs, rhs) = rel else {
        return None;
    };
    let ge_expr = match op {
        RelOp::Ge | RelOp::Gt => diff_expr(lhs, rhs),
        RelOp::Le | RelOp::Lt => diff_expr(rhs, lhs),
        _ => return None,
    };
    parse_affine_line(&ge_expr, x, y)
}

pub(super) fn parse_affine_line(expr: &Expr, x: &SymbolId, y: &SymbolId) -> Option<AffineLine> {
    let mut coeffs: BTreeMap<Option<SymbolId>, QuadSurd> = BTreeMap::new();
    collect_affine_surd(expr, x, y, &QuadSurd::from_rat(&Rat::one()), &mut coeffs)?;
    let zero = QuadSurd::from_rat(&Rat::zero());
    let a = coeffs
        .get(&Some(x.clone()))
        .cloned()
        .unwrap_or(zero.clone());
    let b = coeffs
        .get(&Some(y.clone()))
        .cloned()
        .unwrap_or(zero.clone());
    let c = coeffs.get(&None).cloned().unwrap_or(zero);
    (!a.is_zero() || !b.is_zero()).then_some(AffineLine { a, b, c })
}

fn collect_affine_surd(
    expr: &Expr,
    x: &SymbolId,
    y: &SymbolId,
    scale: &QuadSurd,
    out: &mut BTreeMap<Option<SymbolId>, QuadSurd>,
) -> Option<()> {
    if let Some(s) = const_surd(expr) {
        let cur = out
            .get(&None)
            .cloned()
            .unwrap_or_else(|| QuadSurd::from_rat(&Rat::zero()));
        out.insert(None, cur.checked_add(&s.checked_mul(scale).ok()?).ok()?);
        return Some(());
    }
    match expr {
        Expr::Symbol(s) if s == x || s == y => {
            let key = Some(s.clone());
            let cur = out
                .get(&key)
                .cloned()
                .unwrap_or_else(|| QuadSurd::from_rat(&Rat::zero()));
            out.insert(key, cur.checked_add(scale).ok()?);
            Some(())
        }
        Expr::Add(items) => {
            for item in items {
                collect_affine_surd(item, x, y, scale, out)?;
            }
            Some(())
        }
        Expr::Mul(items) => {
            let (mut factor, mut sym_expr) = (scale.clone(), None);
            for item in items {
                if let Some(s) = const_surd(item) {
                    factor = factor.checked_mul(&s).ok()?;
                } else if sym_expr.is_none() {
                    sym_expr = Some(item);
                } else {
                    return None;
                }
            }
            collect_affine_surd(sym_expr?, x, y, &factor, out)
        }
        _ => None,
    }
}

fn scale_line(l: &AffineLine, sign: i8) -> Option<AffineLine> {
    if sign > 0 {
        return Some(l.clone());
    }
    Some(AffineLine {
        a: neg_surd(&l.a)?,
        b: neg_surd(&l.b)?,
        c: neg_surd(&l.c)?,
    })
}

pub(super) fn split_mul_factors(expr: &Expr) -> Option<(i8, Vec<&Expr>)> {
    let mut flat = Vec::new();
    flatten_mul_ref(expr, &mut flat);
    let (mut sign, mut factors) = (1i8, Vec::new());
    for item in flat {
        if let Some(r) = const_rat(item) {
            if r.is_zero() {
                return None;
            }
            if r.is_negative() {
                sign = -sign;
            }
        } else {
            factors.push(item);
        }
    }
    Some((sign, factors))
}

fn flatten_mul_ref<'a>(expr: &'a Expr, out: &mut Vec<&'a Expr>) {
    match expr {
        Expr::Mul(items) => items.iter().for_each(|i| flatten_mul_ref(i, out)),
        other => out.push(other),
    }
}
