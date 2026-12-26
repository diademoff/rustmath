//! Bilinear, linear-in-one-variable Euclidean remainder, hyperbolic factorable,
//! and perfect-square-discriminant binary Diophantine solvers.
#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use crate::ast::{Expr, RelOp, SymbolId, Unsupported};
use crate::num::{Int, Rat};
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;

use super::parse::{
    DiophProblem, assignment_satisfies, diff_expr, positive_divisors, rat_map_to_expr_map,
};

/// Solves 2-variable integer polynomial Diophantine equations via Euclidean remainder,
/// hyperbolic factorization `K^2 - U^2 = N`, or perfect-square discriminant `D(x) = S(x)^2`.
pub(super) fn try_solve_bilinear_or_factor(
    prob: &DiophProblem,
) -> Result<Option<Vec<BTreeMap<SymbolId, Expr>>>, Unsupported> {
    if prob.vars.len() != 2 || !prob.all_integer() {
        return Ok(None);
    }
    let (x, y) = (&prob.vars[0], &prob.vars[1]);
    for rel in &prob.rels {
        let Expr::Rel(RelOp::Eq, lhs, rhs) = rel else {
            continue;
        };
        let Some(poly) = MultiPoly::from_expr(&diff_expr(lhs, rhs))? else {
            continue;
        };
        if let Some(res) = solve_linear_in_one_var(prob, &poly, x, y)
            .or_else(|| solve_linear_in_one_var(prob, &poly, y, x))
        {
            return Ok(Some(res));
        }
        if let Some(res) = solve_hyperbolic_quadratic(prob, &poly, x, y) {
            return Ok(Some(res));
        }
        if let Some(res) = solve_perfect_square_disc(prob, &poly, x, y)
            .or_else(|| solve_perfect_square_disc(prob, &poly, y, x))
        {
            return Ok(Some(res));
        }
    }
    Ok(None)
}

/// Solves `d(x) * y + n(x) = 0` when `deg(d) == 1` by Euclidean remainder divisors.
fn solve_linear_in_one_var(
    prob: &DiophProblem,
    poly: &MultiPoly,
    x: &SymbolId,
    y: &SymbolId,
) -> Option<Vec<BTreeMap<SymbolId, Expr>>> {
    let coeffs = split_in_y(poly, x, y)?;
    if coeffs.len() != 2 {
        return None;
    }
    let d_poly = &coeffs[1];
    let n_poly = coeffs[0].checked_neg().ok()?;
    solve_linear_branch(prob, d_poly, &n_poly, x, y)
}

pub(super) fn solve_linear_branch(
    prob: &DiophProblem,
    d_poly: &UniPoly,
    n_poly: &UniPoly,
    x: &SymbolId,
    y: &SymbolId,
) -> Option<Vec<BTreeMap<SymbolId, Expr>>> {
    let (a1, a0, rem_i64) = linear_branch_remainder(d_poly, n_poly)?;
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
                out.push(rat_map_to_expr_map(&m));
            }
        }
    }
    Some(out)
}

fn linear_branch_remainder(d_poly: &UniPoly, n_poly: &UniPoly) -> Option<(i64, i64, i64)> {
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
    let x0 = Rat::new(Int::from_i64(-a0), Int::from_i64(a1)).ok()?;
    let rem_rat = n_int.eval_rat(&x0).ok()?;
    if rem_rat.is_zero() {
        return None;
    }
    let deg_n = u32::try_from(n_int.degree().unwrap_or(0)).ok()?;
    let mult = Rat::from_int(Int::from_i64(a1).checked_pow(deg_n).ok()?);
    let rem_scaled = rem_rat.checked_mul(&mult).ok()?;
    rem_scaled
        .is_integer()
        .then(|| Some((a1, a0, rem_scaled.numer().to_i64()?)))?
}

/// Solves hyperbolic factorable binary quadratic `A x^2 + B x y + C y^2 + D x + E y + F = 0`
/// where `Delta = B^2 - 4AC = s^2 > 0` via `(K - U)(K + U) = N`.
fn solve_hyperbolic_quadratic(
    prob: &DiophProblem,
    poly: &MultiPoly,
    x: &SymbolId,
    y: &SymbolId,
) -> Option<Vec<BTreeMap<SymbolId, Expr>>> {
    let c6 = extract_int_quad_6(poly, x, y)?;
    let (delta, s, shift, n_val) = hyperbolic_params(c6)?;
    let divs = positive_divisors(i64::try_from(n_val).ok()?)?;
    let mut out = Vec::new();
    for d1_pos in divs {
        for d1 in [i128::from(d1_pos), -i128::from(d1_pos)] {
            if let Some((xi, yi)) = decode_hyperbolic_pair(c6, delta, s, shift, d1, n_val / d1) {
                let mut m = BTreeMap::new();
                m.insert(x.clone(), Rat::from_i64(xi));
                m.insert(y.clone(), Rat::from_i64(yi));
                if assignment_satisfies(prob, &m) {
                    out.push(rat_map_to_expr_map(&m));
                }
            }
        }
    }
    Some(out)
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

/// Solves `A(x) y^2 + B(x) y + C(x) = 0` when `D(x) = B(x)^2 - 4 A(x) C(x) = S(x)^2`.
fn solve_perfect_square_disc(
    prob: &DiophProblem,
    poly: &MultiPoly,
    x: &SymbolId,
    y: &SymbolId,
) -> Option<Vec<BTreeMap<SymbolId, Expr>>> {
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
        out.extend(solve_linear_branch(prob, &d_red, &n_red, x, y)?);
    }
    // Also check any integer roots of `A(x) == 0` where the equation degenerates to linear in `y`.
    if let Ok(roots) = crate::poly::factor::rational_roots(a_p) {
        for (r, _) in roots {
            if !r.is_integer() {
                continue;
            }
            let bv = b_p.eval_rat(&r).ok()?;
            let cv = c_p.eval_rat(&r).ok()?;
            if bv.is_zero() {
                continue;
            }
            let yv = cv.neg_val().checked_div(&bv).ok()?;
            if yv.is_integer() {
                let mut m = BTreeMap::new();
                m.insert(x.clone(), r);
                m.insert(y.clone(), yv);
                if assignment_satisfies(prob, &m) {
                    out.push(rat_map_to_expr_map(&m));
                }
            }
        }
    }
    Some(out)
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
    let sq = cand.checked_mul(&cand).ok()?;
    (sq == *poly).then_some(cand)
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

fn extract_int_quad_6(poly: &MultiPoly, x: &SymbolId, y: &SymbolId) -> Option<[i64; 6]> {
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
    Some(c)
}
