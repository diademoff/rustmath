//! Independent TCB verifier for bilinear/Euclidean-remainder, hyperbolic
//! `(K-U)(K+U)=N`, and perfect-square-discriminant `D(x)=S(x)^2` Diophantine equations.
#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use crate::ast::{Expr, RelOp, SymbolId};
use crate::num::{Int, Rat};
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;

use super::super::{interval_roots, sturm};
use super::cubic::exact_poly_sqrt;
use super::parse::{DiophProblem, assignment_satisfies, diff_expr, positive_divisors};

pub(super) fn verify_bilinear_or_factor(
    prob: &DiophProblem,
) -> Option<Vec<BTreeMap<SymbolId, Rat>>> {
    if prob.vars.len() != 2 || !prob.all_integer() {
        return None;
    }
    let (x, y) = (&prob.vars[0], &prob.vars[1]);
    for rel in &prob.rels {
        let Expr::Rel(RelOp::Eq, lhs, rhs) = rel else {
            continue;
        };
        let Some(poly) = MultiPoly::from_expr(&diff_expr(lhs, rhs)).ok().flatten() else {
            continue;
        };
        if let Some(res) = verify_linear_in_one_var(prob, &poly, x, y)
            .or_else(|| verify_linear_in_one_var(prob, &poly, y, x))
        {
            return Some(res);
        }
        if let Some(res) = verify_hyperbolic_quadratic(prob, &poly, x, y) {
            return Some(res);
        }
        if let Some(res) = verify_perfect_square_disc(prob, &poly, x, y)
            .or_else(|| verify_perfect_square_disc(prob, &poly, y, x))
        {
            return Some(res);
        }
    }
    None
}

fn verify_linear_in_one_var(
    prob: &DiophProblem,
    poly: &MultiPoly,
    x: &SymbolId,
    y: &SymbolId,
) -> Option<Vec<BTreeMap<SymbolId, Rat>>> {
    let coeffs = split_in_y(poly, x, y)?;
    if coeffs.len() != 2 {
        return None;
    }
    verify_linear_branch(prob, &coeffs[1], &coeffs[0].checked_neg().ok()?, x, y)
}

fn verify_linear_branch(
    prob: &DiophProblem,
    d_poly: &UniPoly,
    n_poly: &UniPoly,
    x: &SymbolId,
    y: &SymbolId,
) -> Option<Vec<BTreeMap<SymbolId, Rat>>> {
    let (a1, a0, rem_i64) = certified_linear_remainder(d_poly, n_poly)?;
    let divs = positive_divisors(rem_i64)?;
    let mut out = Vec::new();
    for d_pos in divs {
        for d in [d_pos, -d_pos] {
            let Some(num_x) = d.checked_sub(a0) else {
                continue;
            };
            if num_x % a1 != 0 {
                continue;
            }
            let rx = Rat::from_i64(num_x / a1);
            let denom = d_poly.eval_rat(&rx).ok()?;
            if denom.is_zero() {
                continue;
            }
            let yv = n_poly.eval_rat(&rx).ok()?.checked_div(&denom).ok()?;
            if !yv.is_integer() {
                continue;
            }
            let mut m = BTreeMap::new();
            m.insert(x.clone(), rx);
            m.insert(y.clone(), yv);
            if assignment_satisfies(prob, &m) {
                out.push(m);
            }
        }
    }
    Some(out)
}

/// Explicitly certifies `mult * n_int(x) == d_int(x) * Q(x) + R` in `UniPoly`.
fn certified_linear_remainder(d_poly: &UniPoly, n_poly: &UniPoly) -> Option<(i64, i64, i64)> {
    if d_poly.degree() != Some(1) {
        return None;
    }
    let scale = lcm_denoms(d_poly).checked_mul(&lcm_denoms(n_poly)).ok()?;
    let scale_rat = Rat::from_int(scale);
    let d_int = d_poly.checked_scale(&scale_rat).ok()?;
    let n_int = n_poly.checked_scale(&scale_rat).ok()?;
    let a1 = d_int.coeff(1).numer().to_i64()?;
    let a0 = d_int.coeff(0).numer().to_i64()?;
    if a1 == 0 {
        return None;
    }
    let deg_n = u32::try_from(n_int.degree().unwrap_or(0)).ok()?;
    let mult = Rat::from_int(Int::from_i64(a1).checked_pow(deg_n).ok()?);
    let scaled_n = n_int.checked_scale(&mult).ok()?;
    let (quot, rem) = scaled_n.checked_div_rem(&d_int).ok()?;
    let rebuilt = d_int.checked_mul(&quot).ok()?.checked_add(&rem).ok()?;
    if rebuilt != scaled_n || rem.degree() != Some(0) {
        return None;
    }
    let r0 = rem.coeff(0);
    if r0.is_zero() || !r0.is_integer() {
        return None;
    }
    Some((a1, a0, r0.numer().to_i64()?))
}

/// Explicitly certifies `4*A*Delta*Q(x,y) == (K-U)*(K+U) - N` in `MultiPoly` before enumerating divisors.
fn verify_hyperbolic_quadratic(
    prob: &DiophProblem,
    poly: &MultiPoly,
    x: &SymbolId,
    y: &SymbolId,
) -> Option<Vec<BTreeMap<SymbolId, Rat>>> {
    let (c6, scaled_poly) = extract_int_quad_6(poly, x, y)?;
    let (delta, s, shift, n_val) = hyperbolic_params(c6)?;
    if !certify_hyperbolic_identity(&scaled_poly, x, y, c6, delta, s, shift, n_val)? {
        return None;
    }
    let divs = positive_divisors(i64::try_from(n_val).ok()?)?;
    let mut out = Vec::new();
    for d1_pos in divs {
        for d1 in [i128::from(d1_pos), -i128::from(d1_pos)] {
            if let Some((xi, yi)) = decode_hyperbolic_pair(c6, delta, s, shift, d1, n_val / d1) {
                let mut m = BTreeMap::new();
                m.insert(x.clone(), Rat::from_i64(xi));
                m.insert(y.clone(), Rat::from_i64(yi));
                if assignment_satisfies(prob, &m) {
                    out.push(m);
                }
            }
        }
    }
    Some(out)
}

#[allow(clippy::too_many_arguments)]
fn certify_hyperbolic_identity(
    scaled_poly: &MultiPoly,
    x: &SymbolId,
    y: &SymbolId,
    [a, b, _, d, _, _]: [i64; 6],
    delta: i128,
    s: i128,
    shift: i128,
    n_val: i128,
) -> Option<bool> {
    let px = MultiPoly::var(x.clone());
    let py = MultiPoly::var(y.clone());
    let k_poly = px
        .checked_scale(&Rat::from_i64(i64::try_from(2 * i128::from(a) * s).ok()?))
        .ok()?
        .checked_add(
            &py.checked_scale(&Rat::from_i64(i64::try_from(i128::from(b) * s).ok()?))
                .ok()?,
        )
        .ok()?
        .checked_add(&MultiPoly::constant(Rat::from_i64(
            i64::try_from(i128::from(d) * s).ok()?,
        )))
        .ok()?;
    let u_poly = py
        .checked_scale(&Rat::from_i64(i64::try_from(delta).ok()?))
        .ok()?
        .checked_add(&MultiPoly::constant(Rat::from_i64(
            i64::try_from(shift).ok()?,
        )))
        .ok()?;
    let prod = k_poly
        .checked_sub(&u_poly)
        .ok()?
        .checked_mul(&k_poly.checked_add(&u_poly).ok()?)
        .ok()?
        .checked_sub(&MultiPoly::constant(Rat::from_i64(
            i64::try_from(n_val).ok()?,
        )))
        .ok()?;
    let lhs = scaled_poly
        .checked_scale(&Rat::from_i64(
            i64::try_from(4 * i128::from(a) * delta).ok()?,
        ))
        .ok()?;
    Some(lhs.checked_sub(&prod).ok()?.is_zero())
}

fn hyperbolic_params([a, b, c, d, e, f]: [i64; 6]) -> Option<(i128, i128, i128, i128)> {
    if a == 0 {
        return None;
    }
    let delta = i128::from(b) * i128::from(b) - 4 * i128::from(a) * i128::from(c);
    if delta <= 0 {
        return None;
    }
    let s_int = Int::from_i64(i64::try_from(delta).ok()?)
        .checked_exact_sqrt()
        .ok()
        .flatten()?;
    let s = i128::from(s_int.to_i64()?);
    let shift = i128::from(b) * i128::from(d) - 2 * i128::from(a) * i128::from(e);
    let rhs_quad = i128::from(d) * i128::from(d) - 4 * i128::from(a) * i128::from(f);
    let n_val = delta * rhs_quad - shift * shift;
    (n_val != 0).then_some((delta, s, shift, n_val))
}

fn decode_hyperbolic_pair(
    [a, b, _, d, _, _]: [i64; 6],
    delta: i128,
    s: i128,
    shift: i128,
    d1: i128,
    d2: i128,
) -> Option<(i64, i64)> {
    if (d1 + d2) % 2 != 0 || (d2 - d1) % 2 != 0 {
        return None;
    }
    let (k_val, u_val) = ((d1 + d2) / 2, (d2 - d1) / 2);
    if (u_val - shift) % delta != 0 || k_val % s != 0 {
        return None;
    }
    let yv = (u_val - shift) / delta;
    let num_x = k_val / s - i128::from(b) * yv - i128::from(d);
    let two_a = 2 * i128::from(a);
    if num_x % two_a != 0 {
        return None;
    }
    Some((i64::try_from(num_x / two_a).ok()?, i64::try_from(yv).ok()?))
}

/// Independently verifies `A(x)y^2 + B(x)y + C(x) = 0` via `S(x)^2 == B^2 - 4AC` and Sturm roots of `A`.
fn verify_perfect_square_disc(
    prob: &DiophProblem,
    poly: &MultiPoly,
    x: &SymbolId,
    y: &SymbolId,
) -> Option<Vec<BTreeMap<SymbolId, Rat>>> {
    let coeffs = split_in_y(poly, x, y)?;
    if coeffs.len() != 3 {
        return None;
    }
    let (c_p, b_p, a_p) = (&coeffs[0], &coeffs[1], &coeffs[2]);
    let disc = b_p
        .checked_mul(b_p)
        .ok()?
        .checked_sub(
            &a_p.checked_mul(c_p)
                .ok()?
                .checked_scale(&Rat::from_i64(4))
                .ok()?,
        )
        .ok()?;
    let s_p = exact_poly_sqrt(&disc)?;
    let two_a = a_p.checked_scale(&Rat::from_i64(2)).ok()?;
    let neg_b = b_p.checked_neg().ok()?;
    let mut out = Vec::new();
    for num in [neg_b.checked_add(&s_p).ok()?, neg_b.checked_sub(&s_p).ok()?] {
        let g = two_a.checked_gcd(&num).ok()?;
        let (d_red, _) = two_a.checked_div_rem(&g).ok()?;
        let (n_red, _) = num.checked_div_rem(&g).ok()?;
        out.extend(verify_linear_branch(prob, &d_red, &n_red, x, y)?);
    }
    out.extend(verify_degenerate_lead_roots(prob, a_p, b_p, c_p, x, y)?);
    Some(out)
}

fn verify_degenerate_lead_roots(
    prob: &DiophProblem,
    a_p: &UniPoly,
    b_p: &UniPoly,
    c_p: &UniPoly,
    x: &SymbolId,
    y: &SymbolId,
) -> Option<Vec<BTreeMap<SymbolId, Rat>>> {
    let a_roots = interval_roots::sorted_critical(interval_roots::roots_of(a_p)?)?;
    if sturm::real_root_count(a_p).ok()? != a_roots.len() {
        return None;
    }
    let mut out = Vec::new();
    for r in a_roots {
        if !r.b().is_zero() || !r.a().is_integer() {
            continue;
        }
        let bv = b_p.eval_rat(r.a()).ok()?;
        let cv = c_p.eval_rat(r.a()).ok()?;
        if bv.is_zero() {
            return None;
        }
        let yv = cv.neg_val().checked_div(&bv).ok()?;
        if yv.is_integer() {
            let mut m = BTreeMap::new();
            m.insert(x.clone(), r.a().clone());
            m.insert(y.clone(), yv);
            if assignment_satisfies(prob, &m) {
                out.push(m);
            }
        }
    }
    Some(out)
}

fn split_in_y(poly: &MultiPoly, x: &SymbolId, y: &SymbolId) -> Option<Vec<UniPoly>> {
    let mut max_y = 0usize;
    for mono in poly.terms().keys() {
        for (sym, deg) in mono {
            if sym == y {
                max_y = max_y.max(usize::try_from(*deg).ok()?);
            } else if sym != x {
                return None;
            }
        }
    }
    if max_y == 0 || max_y > 2 {
        return None;
    }
    let mut cols: Vec<BTreeMap<usize, Rat>> = vec![BTreeMap::new(); max_y + 1];
    for (mono, coeff) in poly.terms() {
        let dx = usize::try_from(mono.get(x).copied().unwrap_or(0)).ok()?;
        let dy = usize::try_from(mono.get(y).copied().unwrap_or(0)).ok()?;
        let slot = cols[dy].entry(dx).or_insert_with(Rat::zero);
        *slot = slot.checked_add(coeff).ok()?;
    }
    let mut out = Vec::with_capacity(max_y + 1);
    for col in cols {
        let deg_x = col.keys().next_back().copied().unwrap_or(0);
        let mut coeffs = vec![Rat::zero(); deg_x + 1];
        for (d, c) in col {
            coeffs[d] = c;
        }
        out.push(UniPoly::from_coeffs(coeffs).ok()?);
    }
    Some(out)
}

fn lcm_denoms(poly: &UniPoly) -> Int {
    let mut acc = Int::one();
    let Some(deg) = poly.degree() else {
        return acc;
    };
    for k in 0..=deg {
        let d = poly.coeff(k).denom();
        let g = acc.gcd(&d);
        if let Ok(q) = d.checked_div_euclid(&g)
            && let Ok(p) = acc.checked_mul(&q)
        {
            acc = p;
        }
    }
    acc
}

fn extract_int_quad_6(
    poly: &MultiPoly,
    x: &SymbolId,
    y: &SymbolId,
) -> Option<([i64; 6], MultiPoly)> {
    let mut den = Int::one();
    for coeff in poly.terms().values() {
        let d = coeff.denom();
        let g = den.gcd(&d);
        den = den.checked_mul(&d.checked_div_euclid(&g).ok()?).ok()?;
    }
    let scaled = poly.checked_scale(&Rat::from_int(den)).ok()?;
    let mut c = [0i64; 6];
    for (mono, coeff) in scaled.terms() {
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
        let idx = match (dx, dy) {
            (2, 0) => 0,
            (1, 1) => 1,
            (0, 2) => 2,
            (1, 0) => 3,
            (0, 1) => 4,
            (0, 0) => 5,
            _ => return None,
        };
        c[idx] = coeff.numer().to_i64()?;
    }
    Some((c, scaled))
}
