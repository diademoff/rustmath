//! Independent Sturm-based sign, bound, and root-count primitives for `opt_v43_verify`.
//!
//! Strictly self-contained TCB module (independent of solver, canonicalizer, and factorizer).

#![forbid(unsafe_code)]

use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use super::super::{exact_eval, interval_roots, sturm};
use super::parse::OptBounds;

/// Computes `c_sign * prod_{k odd} P_k` where `p = c * prod P_k^k` is the square-free
/// decomposition of `p`. Preserves sign everywhere and eliminates all even-multiplicity roots.
pub(super) fn odd_squarefree_part(p: &UniPoly) -> Option<UniPoly> {
    if p.is_zero() {
        return Some(UniPoly::zero());
    }
    let lead_sign = if p.leading_coeff()?.is_negative() {
        Rat::from_i64(-1)
    } else {
        Rat::one()
    };
    let mut rem = p.monic().ok()?;
    let mut odd_prod = UniPoly::one();
    let mut mult = 1u32;
    let mut prev_sf: Option<UniPoly> = None;
    for _ in 0..=12 {
        if rem.degree().is_none_or(|d| d == 0) {
            break;
        }
        let deriv = rem.derivative().ok()?;
        let g = rem.checked_gcd(&deriv).ok()?;
        let (sf, r) = rem.checked_div_rem(&g).ok()?;
        if !r.is_zero() {
            return None;
        }
        if let Some(prev) = prev_sf {
            let (exact_mult, r2) = prev.checked_div_rem(&sf).ok()?;
            if !r2.is_zero() {
                return None;
            }
            if mult % 2 == 1 {
                odd_prod = odd_prod.checked_mul(&exact_mult).ok()?;
            }
            mult += 1;
        }
        prev_sf = Some(sf);
        rem = g;
    }
    if let Some(last) = prev_sf
        && mult % 2 == 1
    {
        odd_prod = odd_prod.checked_mul(&last).ok()?;
    }
    odd_prod.checked_scale(&lead_sign).ok()
}

fn negate_var(p: &UniPoly) -> Option<UniPoly> {
    let coeffs: Vec<Rat> = p
        .coeffs()
        .iter()
        .enumerate()
        .map(|(i, c)| if i % 2 == 1 { c.neg_val() } else { c.clone() })
        .collect();
    UniPoly::from_coeffs(coeffs).ok()
}

/// Counts distinct real roots of `p` strictly inside `(lo, hi)`.
pub(super) fn root_count_open(p: &UniPoly, lo: Option<&Rat>, hi: Option<&Rat>) -> Option<usize> {
    match (lo, hi) {
        (Some(a), Some(b)) => sturm::real_root_count_in(p, a, b).ok(),
        (Some(a), None) => sturm::real_root_count_above(p, a).ok(),
        (None, Some(b)) => sturm::real_root_count_above(&negate_var(p)?, &b.neg_val()).ok(),
        (None, None) => sturm::real_root_count(p).ok(),
    }
}

/// Picks a rational point strictly inside `(lo, hi)`.
pub(super) fn sample_in_open(lo: Option<&Rat>, hi: Option<&Rat>) -> Option<Rat> {
    let two = Rat::from_i64(2);
    match (lo, hi) {
        (Some(a), Some(b)) => (a < b)
            .then(|| a.checked_add(b).ok()?.checked_div(&two).ok())
            .flatten(),
        (Some(a), None) => a.checked_add(&Rat::one()).ok(),
        (None, Some(b)) => b.checked_sub(&Rat::one()).ok(),
        (None, None) => Some(Rat::zero()),
    }
}

/// Proves `p(x) >= 0` for all `x` in the closure of `(lo, hi)`.
pub(super) fn poly_nonneg_on(p: &UniPoly, lo: Option<&Rat>, hi: Option<&Rat>) -> bool {
    if p.is_zero() {
        return true;
    }
    let Some(odd) = odd_squarefree_part(p) else {
        return false;
    };
    if root_count_open(&odd, lo, hi) != Some(0) {
        return false;
    }
    let Some(s) = sample_in_open(lo, hi) else {
        return false;
    };
    odd.eval_rat(&s).is_ok_and(|v| v.is_positive())
}

/// Proves `p(x) > 0` for all `x` strictly in `(lo, hi)`.
pub(super) fn poly_strictly_pos_open(p: &UniPoly, lo: Option<&Rat>, hi: Option<&Rat>) -> bool {
    if p.is_zero() || root_count_open(p, lo, hi) != Some(0) {
        return false;
    }
    let Some(s) = sample_in_open(lo, hi) else {
        return false;
    };
    p.eval_rat(&s).is_ok_and(|v| v.is_positive())
}

/// Reduces `(numer, denom)` by dividing out their polynomial GCD.
pub(super) fn reduce_frac(numer: &UniPoly, denom: &UniPoly) -> Option<(UniPoly, UniPoly)> {
    if denom.is_zero() {
        return None;
    }
    let g = numer.checked_gcd(denom).ok()?;
    let (n, r1) = numer.checked_div_rem(&g).ok()?;
    let (d, r2) = denom.checked_div_rem(&g).ok()?;
    (r1.is_zero() && r2.is_zero() && !d.is_zero()).then_some((n, d))
}

/// Proves `numer/denom >= val` (if `is_min`) or `<= val` (if `!is_min`) on `(lo, hi)` excluding poles.
pub(super) fn rational_bound_surd_on(
    numer: &UniPoly,
    denom: &UniPoly,
    val: &QuadSurd,
    is_min: bool,
    lo: Option<&Rat>,
    hi: Option<&Rat>,
) -> bool {
    let Some((n, d)) = reduce_frac(numer, denom) else {
        return false;
    };
    let Some(d_odd) = odd_squarefree_part(&d) else {
        return false;
    };
    if root_count_open(&d_odd, lo, hi) != Some(0) {
        return false;
    }
    let Some(s) = sample_in_open(lo, hi) else {
        return false;
    };
    let Ok(ds) = d_odd.eval_rat(&s) else {
        return false;
    };
    if ds.is_zero() {
        return false;
    }
    let (n_eff, d_eff) = if ds.is_negative() {
        let (Ok(nn), Ok(dd)) = (n.checked_neg(), d.checked_neg()) else {
            return false;
        };
        (nn, dd)
    } else {
        (n, d)
    };
    let Ok(scaled_a) = d_eff.checked_scale(val.a()) else {
        return false;
    };
    let Ok(r_poly) = (if is_min {
        n_eff.checked_sub(&scaled_a)
    } else {
        scaled_a.checked_sub(&n_eff)
    }) else {
        return false;
    };
    if val.b().is_zero() {
        return poly_nonneg_on(&r_poly, lo, hi);
    }
    let b_eff = if is_min {
        val.b().clone()
    } else {
        val.b().neg_val()
    };
    surd_ineq_poly(&r_poly, &d_eff, &b_eff, val.d(), lo, hi)
}

fn surd_ineq_poly(
    r: &UniPoly,
    q: &UniPoly,
    b: &Rat,
    rad: &crate::num::Int,
    lo: Option<&Rat>,
    hi: Option<&Rat>,
) -> bool {
    let Ok(b2d) = b
        .checked_mul(b)
        .and_then(|v| v.checked_mul(&Rat::from_int(rad.clone())))
    else {
        return false;
    };
    let (Ok(r2), Ok(q2)) = (r.checked_mul(r), q.checked_mul(q)) else {
        return false;
    };
    let Ok(rhs_sq) = q2.checked_scale(&b2d) else {
        return false;
    };
    if b.is_positive() {
        let Ok(diff) = r2.checked_sub(&rhs_sq) else {
            return false;
        };
        poly_nonneg_on(r, lo, hi) && poly_nonneg_on(&diff, lo, hi)
    } else {
        let Ok(diff) = rhs_sq.checked_sub(&r2) else {
            return false;
        };
        if poly_nonneg_on(r, lo, hi) || poly_nonneg_on(&diff, lo, hi) {
            return true;
        }
        check_split_surd_ineq(r, &diff, lo, hi)
    }
}

fn check_split_surd_ineq(r: &UniPoly, diff: &UniPoly, lo: Option<&Rat>, hi: Option<&Rat>) -> bool {
    let Some(roots) = interval_roots::roots_of(r) else {
        return false;
    };
    if sturm::real_root_count(r).ok() != Some(roots.len()) {
        return false;
    }
    let mut pts: Vec<Rat> = Vec::new();
    for rt in roots {
        if !rt.b().is_zero() {
            return false;
        }
        let x = rt.a().clone();
        if lo.is_none_or(|a| &x > a) && hi.is_none_or(|b| &x < b) {
            pts.push(x);
        }
    }
    pts.sort();
    pts.dedup();
    let pieces = build_piece_intervals(&lo.cloned(), &hi.cloned(), &pts);
    pieces.iter().all(|(p_lo, p_hi)| {
        poly_nonneg_on(r, p_lo.as_ref(), p_hi.as_ref())
            || poly_nonneg_on(diff, p_lo.as_ref(), p_hi.as_ref())
    })
}

/// Counts distinct real solutions of `numer/denom == val` inside `bounds` (excluding poles).
pub(super) fn rational_eq_count(
    numer: &UniPoly,
    denom: &UniPoly,
    val: &QuadSurd,
    bounds: &OptBounds,
) -> Option<usize> {
    if !val.b().is_zero() {
        return None;
    }
    let (lo, hi) = rational_bounds(bounds)?;
    let diff = numer
        .checked_sub(&denom.checked_scale(val.a()).ok()?)
        .ok()?;
    let (mut p_red, _) = reduce_frac(&diff, denom)?;
    if p_red.is_zero() {
        return None;
    }
    for _ in 0..=8 {
        let g = p_red.checked_gcd(denom).ok()?;
        if g.degree().is_none_or(|d| d == 0) {
            break;
        }
        let (q, r) = p_red.checked_div_rem(&g).ok()?;
        if !r.is_zero() {
            return None;
        }
        p_red = q;
    }
    let mut count = root_count_open(&p_red, lo.as_ref(), hi.as_ref())?;
    if let Some((e, true)) = &bounds.lo
        && let Some(r) = exact_eval::constant_rational(e)
        && p_red.eval_rat(&r).is_ok_and(|v| v.is_zero())
        && denom.eval_rat(&r).is_ok_and(|v| !v.is_zero())
    {
        count += 1;
    }
    if let Some((e, true)) = &bounds.hi
        && let Some(r) = exact_eval::constant_rational(e)
        && lo.as_ref() != Some(&r)
        && p_red.eval_rat(&r).is_ok_and(|v| v.is_zero())
        && denom.eval_rat(&r).is_ok_and(|v| !v.is_zero())
    {
        count += 1;
    }
    Some(count)
}

/// Extracts exact rational bounds `(lo, hi)` from `OptBounds`.
pub(super) fn rational_bounds(bounds: &OptBounds) -> Option<(Option<Rat>, Option<Rat>)> {
    let lo = match &bounds.lo {
        Some((e, _)) => Some(exact_eval::constant_rational(e)?),
        None => None,
    };
    let hi = match &bounds.hi {
        Some((e, _)) => Some(exact_eval::constant_rational(e)?),
        None => None,
    };
    if let (Some(a), Some(b)) = (&lo, &hi)
        && a >= b
    {
        return None;
    }
    Some((lo, hi))
}

/// Splits `(lo, hi)` at sorted interior breakpoints into contiguous subintervals.
pub(super) fn build_piece_intervals(
    lo: &Option<Rat>,
    hi: &Option<Rat>,
    breaks: &[Rat],
) -> Vec<(Option<Rat>, Option<Rat>)> {
    let mut out = Vec::with_capacity(breaks.len() + 1);
    let mut cur = lo.clone();
    for b in breaks {
        out.push((cur, Some(b.clone())));
        cur = Some(b.clone());
    }
    out.push((cur, hi.clone()));
    out
}
