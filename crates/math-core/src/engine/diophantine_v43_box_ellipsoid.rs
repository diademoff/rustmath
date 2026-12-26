//! Positive-definite quadratic ellipsoid (`L D L^T`) and 1-int + 1-real ellipse Diophantine solvers.
#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use crate::ast::{Expr, RelOp, SymbolId};
use crate::num::{Int, Rat};
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;

use super::super::parse::{
    DiophProblem, IntKind, assignment_satisfies, ceil_rat_i64, diff_expr, floor_rat_i64,
    floor_sqrt_i64, rat_map_to_expr_map,
};
use super::{MAX_ENUM_POINTS, enumerate_box_with_derived};

/// Bounds any 2D or 3D positive-definite quadratic equation/inequality via exact `L D L^T`.
pub(super) fn try_ellipsoid_box(prob: &DiophProblem) -> Option<Vec<BTreeMap<SymbolId, Expr>>> {
    if !prob.all_integer() || !(2..=3).contains(&prob.vars.len()) {
        return None;
    }
    let mut best_box: Option<Vec<(SymbolId, i64, i64)>> = None;
    for rel in &prob.rels {
        let Some(boxes) = ellipsoid_bounds_from_rel(rel, &prob.vars, prob) else {
            continue;
        };
        if let Some(prev) = &mut best_box {
            for (slot, (_, lo, hi)) in prev.iter_mut().zip(boxes.iter()) {
                slot.1 = slot.1.max(*lo);
                slot.2 = slot.2.min(*hi);
            }
        } else {
            best_box = Some(boxes);
        }
    }
    let boxes = best_box?;
    let mut total = 1i64;
    for (_, lo, hi) in &boxes {
        if lo > hi {
            return Some(Vec::new());
        }
        total = total.checked_mul(hi - lo + 1)?;
        if total > MAX_ENUM_POINTS {
            return None;
        }
    }
    let mut cur = BTreeMap::new();
    let mut out = Vec::new();
    enumerate_box_with_derived(prob, &boxes, 0, &[], &mut cur, &mut out);
    Some(out)
}

/// Solves `{eq linear in y, ellipse bound on (x, y), x in Z, y in R}`.
pub(super) fn try_1int_1real_ellipse(prob: &DiophProblem) -> Option<Vec<BTreeMap<SymbolId, Expr>>> {
    if prob.vars.len() != 2 {
        return None;
    }
    let (x_var, y_var) = split_int_real_pair(prob)?;
    let boxes = prob
        .rels
        .iter()
        .find_map(|rel| ellipsoid_bounds_from_rel(rel, &prob.vars, prob))?;
    let (_, x_lo, x_hi) = boxes.iter().find(|(s, _, _)| s == x_var)?.clone();
    if x_lo > x_hi || x_hi - x_lo > MAX_ENUM_POINTS {
        return None;
    }
    let eq_poly = prob.rels.iter().find_map(|r| match r {
        Expr::Rel(RelOp::Eq, l, rhs) => MultiPoly::from_expr(&diff_expr(l, rhs)).ok().flatten(),
        _ => None,
    })?;
    let mut out = Vec::new();
    for xv in x_lo..=x_hi {
        let sub = eq_poly
            .substitute_var(x_var, &MultiPoly::constant(Rat::from_i64(xv)))
            .ok()?;
        if sub.is_zero() {
            return None;
        }
        let uni = UniPoly::from_expr(&sub.to_expr(), y_var).ok().flatten()?;
        match uni.degree() {
            Some(0) => continue,
            Some(1) => {
                let yv = uni.coeff(0).neg_val().checked_div(&uni.coeff(1)).ok()?;
                let mut m = BTreeMap::new();
                m.insert(x_var.clone(), Rat::from_i64(xv));
                m.insert(y_var.clone(), yv);
                if assignment_satisfies(prob, &m) {
                    out.push(rat_map_to_expr_map(&m));
                }
            }
            _ => return None,
        }
    }
    Some(out)
}

fn split_int_real_pair(prob: &DiophProblem) -> Option<(&SymbolId, &SymbolId)> {
    let k0 = prob.var_kind(&prob.vars[0]);
    let k1 = prob.var_kind(&prob.vars[1]);
    if k0 != IntKind::Real && k1 == IntKind::Real {
        Some((&prob.vars[0], &prob.vars[1]))
    } else if k1 != IntKind::Real && k0 == IntKind::Real {
        Some((&prob.vars[1], &prob.vars[0]))
    } else {
        None
    }
}

pub(super) fn ellipsoid_bounds_from_rel(
    rel: &Expr,
    vars: &[SymbolId],
    prob: &DiophProblem,
) -> Option<Vec<(SymbolId, i64, i64)>> {
    let Expr::Rel(op, lhs, rhs) = rel else {
        return None;
    };
    let (raw, can_negate) = match op {
        RelOp::Eq => (diff_expr(lhs, rhs), true),
        RelOp::Le | RelOp::Lt => (diff_expr(lhs, rhs), false),
        RelOp::Ge | RelOp::Gt => (diff_expr(rhs, lhs), false),
        RelOp::Neq => return None,
    };
    let poly = MultiPoly::from_expr(&raw).ok().flatten()?;
    if let Some(boxes) = extract_pd_quad_box(&poly, vars, prob) {
        return Some(boxes);
    }
    if can_negate {
        return extract_pd_quad_box(&poly.checked_neg().ok()?, vars, prob);
    }
    None
}

fn extract_pd_quad_box(
    poly: &MultiPoly,
    vars: &[SymbolId],
    prob: &DiophProblem,
) -> Option<Vec<(SymbolId, i64, i64)>> {
    let d = vars.len();
    let (a, l, c0) = extract_quad_matrix(poly, vars)?;
    let (a_inv, center, radius) = cholesky_center_inv(&a, &l, &c0, d)?;
    if radius.is_negative() {
        return Some(vars.iter().map(|v| (v.clone(), 1, 0)).collect());
    }
    let mut out = Vec::with_capacity(d);
    for i in 0..d {
        let span2 = radius.checked_mul(&a_inv[i][i]).ok()?;
        let rad_int = ceil_sqrt_rat(&span2)?;
        let mut lo = floor_rat_i64(&center[i])?.checked_sub(rad_int)?;
        let hi = ceil_rat_i64(&center[i])?.checked_add(rad_int)?;
        if let Some(min_v) = prob.var_kind(&vars[i]).min_int() {
            lo = lo.max(min_v);
        }
        out.push((vars[i].clone(), lo, hi));
    }
    Some(out)
}

fn extract_quad_matrix(
    poly: &MultiPoly,
    vars: &[SymbolId],
) -> Option<(Vec<Vec<Rat>>, Vec<Rat>, Rat)> {
    let d = vars.len();
    let mut a = vec![vec![Rat::zero(); d]; d];
    let mut l = vec![Rat::zero(); d];
    let mut c0 = Rat::zero();
    let half = Rat::new(Int::one(), Int::from_i64(2)).ok()?;
    for (mono, coeff) in poly.terms() {
        let deg: u32 = mono.values().copied().sum();
        if deg > 2 {
            return None;
        }
        if deg == 0 {
            c0 = coeff.clone();
            continue;
        }
        let mut idxs = Vec::new();
        for (sym, exp) in mono {
            let pos = vars.iter().position(|v| v == sym)?;
            for _ in 0..*exp {
                idxs.push(pos);
            }
        }
        match idxs.as_slice() {
            [i] => l[*i] = coeff.clone(),
            [i, j] if i == j => a[*i][*i] = coeff.clone(),
            [i, j] => {
                let h = coeff.checked_mul(&half).ok()?;
                a[*i][*j] = h.clone();
                a[*j][*i] = h;
            }
            _ => return None,
        }
    }
    Some((a, l, c0))
}

fn ldlt_decompose(a: &[Vec<Rat>], d: usize) -> Option<(Vec<Vec<Rat>>, Vec<Rat>)> {
    let mut low = vec![vec![Rat::zero(); d]; d];
    let mut diag = vec![Rat::zero(); d];
    for i in 0..d {
        low[i][i] = Rat::one();
        for j in 0..i {
            let mut sum = a[i][j].clone();
            for k in 0..j {
                let t = low[i][k]
                    .checked_mul(&low[j][k])
                    .ok()?
                    .checked_mul(&diag[k])
                    .ok()?;
                sum = sum.checked_sub(&t).ok()?;
            }
            low[i][j] = sum.checked_div(&diag[j]).ok()?;
        }
        let mut s = a[i][i].clone();
        for k in 0..i {
            let t = low[i][k]
                .checked_mul(&low[i][k])
                .ok()?
                .checked_mul(&diag[k])
                .ok()?;
            s = s.checked_sub(&t).ok()?;
        }
        if !s.is_positive() {
            return None;
        }
        diag[i] = s;
    }
    Some((low, diag))
}

fn cholesky_center_inv(
    a: &[Vec<Rat>],
    l_vec: &[Rat],
    c0: &Rat,
    d: usize,
) -> Option<(Vec<Vec<Rat>>, Vec<Rat>, Rat)> {
    let (low, diag) = ldlt_decompose(a, d)?;
    let a_inv = invert_from_ldlt(&low, &diag, d)?;
    let two = Rat::from_i64(2);
    let mut center = vec![Rat::zero(); d];
    for i in 0..d {
        let mut s = Rat::zero();
        for j in 0..d {
            s = s
                .checked_add(&a_inv[i][j].checked_mul(&l_vec[j]).ok()?)
                .ok()?;
        }
        center[i] = s.neg_val().checked_div(&two).ok()?;
    }
    let mut quad_c = Rat::zero();
    for i in 0..d {
        let t = l_vec[i]
            .checked_mul(&center[i])
            .ok()?
            .checked_div(&two)
            .ok()?;
        quad_c = quad_c.checked_sub(&t).ok()?;
    }
    Some((a_inv, center, quad_c.checked_sub(c0).ok()?))
}

fn invert_from_ldlt(low: &[Vec<Rat>], diag: &[Rat], d: usize) -> Option<Vec<Vec<Rat>>> {
    let mut inv = vec![vec![Rat::zero(); d]; d];
    for col in 0..d {
        let mut y = vec![Rat::zero(); d];
        for i in 0..d {
            let mut s = if i == col { Rat::one() } else { Rat::zero() };
            for j in 0..i {
                s = s.checked_sub(&low[i][j].checked_mul(&y[j]).ok()?).ok()?;
            }
            y[i] = s;
        }
        let mut z = vec![Rat::zero(); d];
        for i in 0..d {
            z[i] = y[i].checked_div(&diag[i]).ok()?;
        }
        let mut x = vec![Rat::zero(); d];
        for i in (0..d).rev() {
            let mut s = z[i].clone();
            for j in (i + 1)..d {
                s = s.checked_sub(&low[j][i].checked_mul(&x[j]).ok()?).ok()?;
            }
            x[i] = s;
        }
        for (row, xi) in inv.iter_mut().zip(x.iter()) {
            row[col] = xi.clone();
        }
    }
    Some(inv)
}

pub(in super::super) fn ceil_sqrt_rat(r: &Rat) -> Option<i64> {
    if r.is_negative() {
        return None;
    }
    let fl = floor_rat_i64(r)?;
    let base = floor_sqrt_i64(fl)?;
    let sq = Rat::from_i64(base).checked_mul(&Rat::from_i64(base)).ok()?;
    if sq >= *r {
        Some(base)
    } else {
        base.checked_add(1)
    }
}
