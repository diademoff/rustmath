//! Independent TCB verifier for disk + product of two affine lines regions.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{Expr, RelOp, SymbolId};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;

use super::super::super::exact_eval::constant_expr_value;
use super::super::super::interval_roots::sorted_critical;
use super::super::strip::linear_surd_integral_verified;
use super::super::surd::{const_rat, neg_expr, rational_between, semicircle_integral_verified};
use super::{AffineLine, Disk, parse_and_certify_disk_rel, split_two_factors};

#[derive(Clone)]
#[allow(clippy::large_enum_variant)]
enum YCurve {
    UpperArc,
    LowerArc,
    Line(QuadSurd, QuadSurd),
}

pub(super) fn verify_disk_and_line_product(
    rels: &[Expr],
    x_var: &SymbolId,
    y_var: &SymbolId,
) -> Option<Expr> {
    let (disk, other) = if let Some(d) = parse_and_certify_disk_rel(&rels[0], x_var, y_var) {
        (d, &rels[1])
    } else {
        let d = parse_and_certify_disk_rel(&rels[1], x_var, y_var)?;
        (d, &rels[0])
    };
    let Expr::Rel(op, lhs, rhs) = other else {
        return None;
    };
    let (prod, want_ge) = if const_rat(rhs).is_some_and(|r| r.is_zero()) {
        (lhs.as_ref(), matches!(op, RelOp::Ge | RelOp::Gt))
    } else if const_rat(lhs).is_some_and(|r| r.is_zero()) {
        (rhs.as_ref(), matches!(op, RelOp::Le | RelOp::Lt))
    } else {
        return None;
    };
    if !matches!(op, RelOp::Ge | RelOp::Gt | RelOp::Le | RelOp::Lt) {
        return None;
    }
    let (f1, f2, neg) = split_two_factors(prod)?;
    let l1 = parse_affine_line(f1, x_var, y_var)?;
    let l2 = parse_affine_line(f2, x_var, y_var)?;
    let want_pos = want_ge ^ neg;
    integrate_disk_line_product(&disk, &l1, &l2, want_pos)
}

pub(super) fn parse_affine_line(
    expr: &Expr,
    x_var: &SymbolId,
    y_var: &SymbolId,
) -> Option<AffineLine> {
    let zero = QuadSurd::from_rat(&Rat::zero());
    let (mut a, mut b, mut c) = (zero.clone(), zero.clone(), zero);
    accumulate_affine(
        expr,
        &QuadSurd::from_rat(&Rat::one()),
        x_var,
        y_var,
        &mut a,
        &mut b,
        &mut c,
    )?;
    if a.is_zero() && b.is_zero() {
        return None;
    }
    Some(AffineLine { a, b, c })
}

fn accumulate_affine(
    expr: &Expr,
    scale: &QuadSurd,
    x_var: &SymbolId,
    y_var: &SymbolId,
    a: &mut QuadSurd,
    b: &mut QuadSurd,
    c: &mut QuadSurd,
) -> Option<()> {
    match expr {
        Expr::Symbol(s) if s == x_var => {
            *a = a.checked_add(scale).ok()?;
            Some(())
        }
        Expr::Symbol(s) if s == y_var => {
            *b = b.checked_add(scale).ok()?;
            Some(())
        }
        Expr::Add(items) => {
            for item in items {
                accumulate_affine(item, scale, x_var, y_var, a, b, c)?;
            }
            Some(())
        }
        Expr::Mul(items) => {
            let mut factor = scale.clone();
            let mut var_item = None;
            for item in items {
                if let Some(v) = constant_expr_value(item) {
                    factor = factor.checked_mul(&v).ok()?;
                } else if var_item.is_none() {
                    var_item = Some(item);
                } else {
                    return None;
                }
            }
            match var_item {
                None => {
                    *c = c.checked_add(&factor).ok()?;
                    Some(())
                }
                Some(v) => accumulate_affine(v, &factor, x_var, y_var, a, b, c),
            }
        }
        other => {
            let v = constant_expr_value(other)?;
            *c = c.checked_add(&scale.checked_mul(&v).ok()?).ok()?;
            Some(())
        }
    }
}

fn integrate_disk_line_product(
    disk: &Disk,
    l1: &AffineLine,
    l2: &AffineLine,
    want_pos: bool,
) -> Option<Expr> {
    let r = QuadSurd::from_sqrt_rat(&disk.r2).ok()?;
    let cx = QuadSurd::from_rat(&disk.cx);
    let x_lo = cx.checked_sub(&r).ok()?;
    let x_hi = cx.checked_add(&r).ok()?;
    let mut xs = vec![x_lo.clone(), x_hi.clone()];
    for line in [l1, l2] {
        xs.extend(intersect_line_circle(line, disk)?);
    }
    if let Some(ix) = intersect_two_lines_x(l1, l2) {
        xs.push(ix);
    }
    let xs = sorted_critical(xs)?;
    let xs: Vec<QuadSurd> = xs
        .into_iter()
        .filter(|pt| {
            pt.cmp_real(&x_lo).ok() != Some(Ordering::Less)
                && pt.cmp_real(&x_hi).ok() != Some(Ordering::Greater)
        })
        .collect();
    let mut pieces = Vec::new();
    for pair in xs.windows(2) {
        integrate_disk_strip_verified(disk, l1, l2, want_pos, &pair[0], &pair[1], &mut pieces)?;
    }
    match pieces.len() {
        0 => None,
        1 => Some(pieces.remove(0)),
        _ => Some(Expr::add(pieces)),
    }
}

fn integrate_disk_strip_verified(
    disk: &Disk,
    l1: &AffineLine,
    l2: &AffineLine,
    want_pos: bool,
    lo: &QuadSurd,
    hi: &QuadSurd,
    out: &mut Vec<Expr>,
) -> Option<()> {
    let mid_x = QuadSurd::from_rat(&rational_between(lo, hi)?);
    let (y_bot, y_top) = disk_y_bounds(disk, &mid_x)?;
    let mut cuts = vec![
        (y_bot.clone(), YCurve::LowerArc),
        (y_top.clone(), YCurve::UpperArc),
    ];
    for line in [l1, l2] {
        if !line.b.is_zero() {
            let m = QuadSurd::from_rat(&Rat::zero())
                .checked_sub(&line.a.checked_div(&line.b).ok()?)
                .ok()?;
            let c = QuadSurd::from_rat(&Rat::zero())
                .checked_sub(&line.c.checked_div(&line.b).ok()?)
                .ok()?;
            let y_val = m.checked_mul(&mid_x).ok()?.checked_add(&c).ok()?;
            if y_val.cmp_real(&y_bot).ok()? == Ordering::Greater
                && y_val.cmp_real(&y_top).ok()? == Ordering::Less
            {
                cuts.push((y_val, YCurve::Line(m, c)));
            }
        }
    }
    sort_y_cuts(&mut cuts)?;
    for pair in cuts.windows(2) {
        let mid_y = QuadSurd::from_rat(&rational_between(&pair[0].0, &pair[1].0)?);
        let prod = eval_line(l1, &mid_x, &mid_y)?
            .checked_mul(&eval_line(l2, &mid_x, &mid_y)?)
            .ok()?;
        let sign = prod.sign_real().ok()?;
        let keep = if want_pos {
            sign == Ordering::Greater
        } else {
            sign == Ordering::Less
        };
        if keep {
            let hi_int = integrate_y_curve_verified(disk, &pair[1].1, lo, hi)?;
            let lo_int = integrate_y_curve_verified(disk, &pair[0].1, lo, hi)?;
            out.push(Expr::add(vec![hi_int, neg_expr(&lo_int)]));
        }
    }
    Some(())
}

fn integrate_y_curve_verified(
    disk: &Disk,
    curve: &YCurve,
    lo: &QuadSurd,
    hi: &QuadSurd,
) -> Option<Expr> {
    let dx = hi.checked_sub(lo).ok()?;
    let cy_term = QuadSurd::from_rat(&disk.cy)
        .checked_mul(&dx)
        .ok()?
        .to_expr();
    match curve {
        YCurve::UpperArc => Some(Expr::add(vec![
            cy_term,
            semicircle_integral_verified(&disk.r2, &disk.cx, lo, hi)?,
        ])),
        YCurve::LowerArc => Some(Expr::add(vec![
            cy_term,
            neg_expr(&semicircle_integral_verified(&disk.r2, &disk.cx, lo, hi)?),
        ])),
        YCurve::Line(m, c) => linear_surd_integral_verified(m, c, lo, hi),
    }
}

fn disk_y_bounds(disk: &Disk, x: &QuadSurd) -> Option<(QuadSurd, QuadSurd)> {
    let dx = x.checked_sub(&QuadSurd::from_rat(&disk.cx)).ok()?;
    let rad = QuadSurd::from_rat(&disk.r2)
        .checked_sub(&dx.checked_mul(&dx).ok()?)
        .ok()?;
    if !rad.b().is_zero() || rad.a().is_negative() {
        return None;
    }
    let root = QuadSurd::from_sqrt_rat(rad.a()).ok()?;
    let cy = QuadSurd::from_rat(&disk.cy);
    Some((cy.checked_sub(&root).ok()?, cy.checked_add(&root).ok()?))
}

fn eval_line(line: &AffineLine, x: &QuadSurd, y: &QuadSurd) -> Option<QuadSurd> {
    line.a
        .checked_mul(x)
        .ok()?
        .checked_add(&line.b.checked_mul(y).ok()?)
        .ok()?
        .checked_add(&line.c)
        .ok()
}

fn sort_y_cuts(cuts: &mut [(QuadSurd, YCurve)]) -> Option<()> {
    for i in 1..cuts.len() {
        let mut j = i;
        while j > 0 && cuts[j - 1].0.cmp_real(&cuts[j].0).ok()? == Ordering::Greater {
            cuts.swap(j - 1, j);
            j -= 1;
        }
    }
    Some(())
}

fn intersect_line_circle(line: &AffineLine, disk: &Disk) -> Option<Vec<QuadSurd>> {
    if line.b.is_zero() {
        let x0 = QuadSurd::from_rat(&Rat::zero())
            .checked_sub(&line.c.checked_div(&line.a).ok()?)
            .ok()?;
        return Some(vec![x0]);
    }
    let m = QuadSurd::from_rat(&Rat::zero())
        .checked_sub(&line.a.checked_div(&line.b).ok()?)
        .ok()?;
    let c = QuadSurd::from_rat(&Rat::zero())
        .checked_sub(&line.c.checked_div(&line.b).ok()?)
        .ok()?;
    let k = c.checked_sub(&QuadSurd::from_rat(&disk.cy)).ok()?;
    let cx = QuadSurd::from_rat(&disk.cx);
    let qa = QuadSurd::from_rat(&Rat::one())
        .checked_add(&m.checked_mul(&m).ok()?)
        .ok()?;
    let two = QuadSurd::from_rat(&Rat::from_i64(2));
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

fn quad_roots_surd(a: &QuadSurd, b: &QuadSurd, c: &QuadSurd) -> Option<Vec<QuadSurd>> {
    if a.is_zero() {
        return None;
    }
    let four = QuadSurd::from_rat(&Rat::from_i64(4));
    let disc = b
        .checked_mul(b)
        .ok()?
        .checked_sub(&four.checked_mul(a).ok()?.checked_mul(c).ok()?)
        .ok()?;
    let sign = disc.sign_real().ok()?;
    if sign == Ordering::Less {
        return Some(Vec::new());
    }
    if !disc.b().is_zero() {
        return None;
    }
    let two_a = a.checked_mul(&QuadSurd::from_rat(&Rat::from_i64(2))).ok()?;
    let neg_b = QuadSurd::from_rat(&Rat::zero()).checked_sub(b).ok()?;
    if sign == Ordering::Equal {
        return Some(vec![neg_b.checked_div(&two_a).ok()?]);
    }
    let sd = QuadSurd::from_sqrt_rat(disc.a()).ok()?;
    Some(vec![
        neg_b.checked_sub(&sd).ok()?.checked_div(&two_a).ok()?,
        neg_b.checked_add(&sd).ok()?.checked_div(&two_a).ok()?,
    ])
}

fn intersect_two_lines_x(l1: &AffineLine, l2: &AffineLine) -> Option<QuadSurd> {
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
