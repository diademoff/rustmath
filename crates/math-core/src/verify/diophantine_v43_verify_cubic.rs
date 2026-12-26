//! Independent TCB verifier for cubic squeeze Diophantine equations
//! `y^3 = x^3 + c*x^2 + d*x + e` over `N`/`Z0`.
#![forbid(unsafe_code)]

use core::cmp::Ordering;
use std::collections::BTreeMap;

use crate::ast::{Expr, RelOp, SymbolId};
use crate::num::{Int, Rat};
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;

use super::parse::{DiophProblem, IntKind, assignment_satisfies, diff_expr};

pub(super) fn verify_cubic_squeeze(prob: &DiophProblem) -> Option<Vec<BTreeMap<SymbolId, Rat>>> {
    if prob.vars.len() != 2 || prob.rels.len() != 1 {
        return None;
    }
    let Expr::Rel(RelOp::Eq, lhs, rhs) = &prob.rels[0] else {
        return None;
    };
    let poly = MultiPoly::from_expr(&diff_expr(lhs, rhs)).ok().flatten()?;
    let (v0, v1) = (&prob.vars[0], &prob.vars[1]);
    verify_cubic_oriented(prob, &poly, v0, v1)
        .or_else(|| verify_cubic_oriented(prob, &poly, v1, v0))
}

fn verify_cubic_oriented(
    prob: &DiophProblem,
    poly: &MultiPoly,
    x: &SymbolId,
    y: &SymbolId,
) -> Option<Vec<BTreeMap<SymbolId, Rat>>> {
    let x_min = prob.var_kind(x).min_int()?;
    if prob.var_kind(y) == IntKind::Real {
        return None;
    }
    let (c, d, e) = extract_cubic_diff(poly, x, y)?;
    let (k_lo, k_hi) = if c % 3 == 0 {
        let k = c / 3;
        (k - 1, k + 1)
    } else {
        let k = c.div_euclid(3);
        (k, k + 1)
    };
    let x_bound = squeeze_threshold(c, d, e, k_lo, k_hi)?;
    let mut out = Vec::new();
    for xv in x_min..=x_bound {
        if let Some(yv) = exact_int_cbrt(cubic_val(xv, c, d, e)?) {
            push_if_valid(prob, x, y, xv, yv, &mut out);
        }
    }
    for k in (k_lo + 1)..k_hi {
        let a2 = 3 * k - c;
        let a1 = 3 * k * k - d;
        let a0 = k * k * k - e;
        for xv in int_quad_roots(a2, a1, a0) {
            if xv > x_bound {
                push_if_valid(prob, x, y, xv, xv + k, &mut out);
            }
        }
    }
    Some(out)
}

fn push_if_valid(
    prob: &DiophProblem,
    x: &SymbolId,
    y: &SymbolId,
    xv: i64,
    yv: i64,
    out: &mut Vec<BTreeMap<SymbolId, Rat>>,
) {
    let mut m = BTreeMap::new();
    m.insert(x.clone(), Rat::from_i64(xv));
    m.insert(y.clone(), Rat::from_i64(yv));
    if assignment_satisfies(prob, &m) {
        out.push(m);
    }
}

fn extract_cubic_diff(poly: &MultiPoly, x: &SymbolId, y: &SymbolId) -> Option<(i64, i64, i64)> {
    let mut cy3 = Rat::zero();
    let mut cx: [Rat; 4] = core::array::from_fn(|_| Rat::zero());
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
            (0, 3) => cy3 = coeff.clone(),
            (d, 0) if d <= 3 => cx[d as usize] = coeff.clone(),
            _ => return None,
        }
    }
    if cy3.is_zero() {
        return None;
    }
    let scale = cy3.neg_val().checked_recip().ok()?;
    if cx[3].checked_mul(&scale).ok()? != Rat::one() {
        return None;
    }
    let c2 = cx[2].checked_mul(&scale).ok()?;
    let c1 = cx[1].checked_mul(&scale).ok()?;
    let c0 = cx[0].checked_mul(&scale).ok()?;
    if !c2.is_integer() || !c1.is_integer() || !c0.is_integer() {
        return None;
    }
    Some((
        c2.numer().to_i64()?,
        c1.numer().to_i64()?,
        c0.numer().to_i64()?,
    ))
}

fn squeeze_threshold(c: i64, d: i64, e: i64, k_lo: i64, k_hi: i64) -> Option<i64> {
    let lo_a = c.checked_sub(3 * k_lo)?;
    let lo_b = d.checked_sub(3 * k_lo * k_lo)?;
    let lo_c = e.checked_sub(k_lo * k_lo * k_lo)?;
    let hi_a = (3 * k_hi).checked_sub(c)?;
    let hi_b = (3 * k_hi * k_hi).checked_sub(d)?;
    let hi_c = (k_hi * k_hi * k_hi).checked_sub(e)?;
    if lo_a <= 0 || hi_a <= 0 {
        return None;
    }
    let t1 = quad_strictly_pos_above(lo_a, lo_b, lo_c)?;
    let t2 = quad_strictly_pos_above(hi_a, hi_b, hi_c)?;
    let bound = t1.max(t2).max(0);
    (bound <= 10_000).then_some(bound)
}

fn quad_strictly_pos_above(a: i64, b: i64, c: i64) -> Option<i64> {
    let mut x = 0i64;
    while x <= 10_000 {
        let xp = i128::from(x + 1);
        let val = i128::from(a) * xp * xp + i128::from(b) * xp + i128::from(c);
        let deriv = 2 * i128::from(a) * xp + i128::from(b);
        if val > 0 && deriv >= 0 {
            return Some(x);
        }
        x += 1;
    }
    None
}

fn cubic_val(x: i64, c: i64, d: i64, e: i64) -> Option<i128> {
    let xi = i128::from(x);
    xi.checked_mul(xi)?
        .checked_mul(xi)?
        .checked_add(i128::from(c).checked_mul(xi)?.checked_mul(xi)?)?
        .checked_add(i128::from(d).checked_mul(xi)?)?
        .checked_add(i128::from(e))
}

fn exact_int_cbrt(v: i128) -> Option<i64> {
    let neg = v < 0;
    let av = v.unsigned_abs();
    let mut lo = 0u128;
    let mut hi = 2_097_152u128.min(av + 1);
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        let c = mid.saturating_mul(mid).saturating_mul(mid);
        match c.cmp(&av) {
            Ordering::Equal => {
                let r = i64::try_from(mid).ok()?;
                return Some(if neg { -r } else { r });
            }
            Ordering::Less => lo = mid + 1,
            Ordering::Greater => hi = mid,
        }
    }
    None
}

fn int_quad_roots(a: i64, b: i64, c: i64) -> Vec<i64> {
    if a == 0 {
        if b != 0 && (-c) % b == 0 {
            return vec![(-c) / b];
        }
        return Vec::new();
    }
    let disc = i128::from(b) * i128::from(b) - 4 * i128::from(a) * i128::from(c);
    if disc < 0 {
        return Vec::new();
    }
    let Ok(di) = i64::try_from(disc) else {
        return Vec::new();
    };
    let Some(sq) = Int::from_i64(di)
        .checked_exact_sqrt()
        .ok()
        .flatten()
        .and_then(|v| v.to_i64())
    else {
        return Vec::new();
    };
    let mut roots = Vec::new();
    for num in [-b - sq, -b + sq] {
        if num % (2 * a) == 0 {
            roots.push(num / (2 * a));
        }
    }
    roots.sort();
    roots.dedup();
    roots
}

/// Computes exact `S(x)` with `S(x)^2 == poly(x)` over `Q[x]`, if it exists.
pub(super) fn exact_poly_sqrt(poly: &UniPoly) -> Option<UniPoly> {
    if poly.is_zero() {
        return Some(UniPoly::zero());
    }
    let deg = poly.degree()?;
    if deg % 2 != 0 {
        return None;
    }
    let m = deg / 2;
    let lead_s = poly.coeff(deg).checked_exact_sqrt().ok().flatten()?;
    let two_lead = lead_s.checked_mul(&Rat::from_i64(2)).ok()?;
    let mut s = vec![Rat::zero(); m + 1];
    s[m] = lead_s;
    for step in 1..=m {
        let k = m - step;
        let target_deg = m + k;
        let mut sum = poly.coeff(target_deg);
        for i in (k + 1)..m {
            let j = target_deg - i;
            if j <= m {
                sum = sum.checked_sub(&s[i].checked_mul(&s[j]).ok()?).ok()?;
            }
        }
        s[k] = sum.checked_div(&two_lead).ok()?;
    }
    let cand = UniPoly::from_coeffs(s).ok()?;
    (cand.checked_mul(&cand).ok()? == *poly).then_some(cand)
}
