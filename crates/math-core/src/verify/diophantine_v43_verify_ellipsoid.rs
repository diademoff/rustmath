//! Independent TCB verifier for positive-definite quadratic ellipsoids (`L D L^T`
//! with explicit `MultiPoly` sum-of-squares identity proof) and 1-int + 1-real ellipses.
#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use crate::ast::{Expr, RelOp, SymbolId};
use crate::num::{Int, Rat};
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;

use super::box_v::{MAX_VERIFY_POINTS, enumerate_box_with_derived};
use super::parse::{
    DiophProblem, IntKind, assignment_satisfies, ceil_rat_i64, diff_expr, floor_rat_i64,
    floor_sqrt_i64,
};

/// Certifies positive-definite quadratic ellipsoid box via explicit `MultiPoly` SoS identity.
pub(super) fn verify_ellipsoid_box(prob: &DiophProblem) -> Option<Vec<BTreeMap<SymbolId, Rat>>> {
    if !prob.all_integer() || !(2..=3).contains(&prob.vars.len()) {
        return None;
    }
    let mut best_box: Option<Vec<(SymbolId, i64, i64)>> = None;
    for rel in &prob.rels {
        let Some(boxes) = certified_ellipsoid_bounds(rel, &prob.vars, prob) else {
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
        if total > MAX_VERIFY_POINTS {
            return None;
        }
    }
    let mut cur = BTreeMap::new();
    let mut out = Vec::new();
    enumerate_box_with_derived(prob, &boxes, 0, &[], &mut cur, &mut out);
    Some(out)
}

/// Independently verifies `{eq linear in y, certified ellipse bound, x in Z, y in R}`.
pub(super) fn verify_1int_1real_ellipse(
    prob: &DiophProblem,
) -> Option<Vec<BTreeMap<SymbolId, Rat>>> {
    if prob.vars.len() != 2 {
        return None;
    }
    let (x_var, y_var) = split_int_real_pair(prob)?;
    let boxes = prob
        .rels
        .iter()
        .find_map(|rel| certified_ellipsoid_bounds(rel, &prob.vars, prob))?;
    let (_, x_lo, x_hi) = boxes.iter().find(|(s, _, _)| s == x_var)?.clone();
    if x_lo > x_hi || x_hi - x_lo > MAX_VERIFY_POINTS {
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
                    out.push(m);
                }
            }
            _ => return None,
        }
    }
    Some(out)
}

fn split_int_real_pair(prob: &DiophProblem) -> Option<(&SymbolId, &SymbolId)> {
    let (k0, k1) = (prob.var_kind(&prob.vars[0]), prob.var_kind(&prob.vars[1]));
    if k0 != IntKind::Real && k1 == IntKind::Real {
        Some((&prob.vars[0], &prob.vars[1]))
    } else if k1 != IntKind::Real && k0 == IntKind::Real {
        Some((&prob.vars[1], &prob.vars[0]))
    } else {
        None
    }
}

fn certified_ellipsoid_bounds(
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
    if let Some(boxes) = certify_pd_quad_box(&poly, vars, prob) {
        return Some(boxes);
    }
    if can_negate {
        return certify_pd_quad_box(&poly.checked_neg().ok()?, vars, prob);
    }
    None
}

fn certify_pd_quad_box(
    poly: &MultiPoly,
    vars: &[SymbolId],
    prob: &DiophProblem,
) -> Option<Vec<(SymbolId, i64, i64)>> {
    let d = vars.len();
    let (a, l, c0) = extract_quad_matrix(poly, vars)?;
    let (low, diag) = ldlt_decompose(&a, d)?;
    let a_inv = invert_from_ldlt(&low, &diag, d)?;
    let (center, radius) = compute_center_radius(&a_inv, &l, &c0, d)?;
    if !verify_sos_identity(poly, vars, &low, &diag, &center, &radius)? {
        return None;
    }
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

/// Explicitly checks `poly == sum_i diag[i] * (sum_{j>=i} low[j][i]*(v_j - c_j))^2 - radius`.
fn verify_sos_identity(
    poly: &MultiPoly,
    vars: &[SymbolId],
    low: &[Vec<Rat>],
    diag: &[Rat],
    center: &[Rat],
    radius: &Rat,
) -> Option<bool> {
    let d = vars.len();
    let mut rebuilt = MultiPoly::constant(radius.neg_val());
    for i in 0..d {
        let mut lin = MultiPoly::zero();
        for j in i..d {
            let shifted = MultiPoly::var(vars[j].clone())
                .checked_sub(&MultiPoly::constant(center[j].clone()))
                .ok()?;
            let scaled = shifted.checked_scale(&low[j][i]).ok()?;
            lin = lin.checked_add(&scaled).ok()?;
        }
        let sq = lin.checked_mul(&lin).ok()?.checked_scale(&diag[i]).ok()?;
        rebuilt = rebuilt.checked_add(&sq).ok()?;
    }
    Some(poly.checked_sub(&rebuilt).ok()?.is_zero())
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

fn compute_center_radius(
    a_inv: &[Vec<Rat>],
    l_vec: &[Rat],
    c0: &Rat,
    d: usize,
) -> Option<(Vec<Rat>, Rat)> {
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
    Some((center, quad_c.checked_sub(c0).ok()?))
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

pub(super) fn ceil_sqrt_rat(r: &Rat) -> Option<i64> {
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
