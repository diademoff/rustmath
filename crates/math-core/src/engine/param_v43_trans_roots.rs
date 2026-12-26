//! Exact Sturm-certified real root isolation, surd cell sampling, and polynomial square root.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::canon::surd::QuadSurd;
use crate::num::{Int, Rat};
use crate::poly::unipoly::UniPoly;
use crate::verify::sturm_real_root_count;

/// Finds all distinct real roots of `poly` as exact `QuadSurd`s, certified complete via Sturm.
pub(super) fn certified_poly_roots(poly: &UniPoly) -> Option<Vec<QuadSurd>> {
    if poly.is_zero() {
        return Some(Vec::new());
    }
    let deg = poly.degree()?;
    if deg == 0 {
        return Some(Vec::new());
    }
    let expected = sturm_real_root_count(poly).ok()?;
    let mut rem = poly.clone();
    let mut roots = Vec::new();
    while rem.degree().is_some_and(|d| d > 2) {
        let Some(r) = find_rational_root(&rem) else {
            break;
        };
        roots.push(QuadSurd::from_rat(&r));
        let lin = UniPoly::from_coeffs(vec![r.neg_val(), Rat::one()]).ok()?;
        while rem.degree().is_some_and(|d| d > 0) && rem.eval_rat(&r).ok()?.is_zero() {
            rem = rem.checked_div_rem(&lin).ok()?.0;
        }
    }
    match rem.degree() {
        None | Some(0) => {}
        Some(1) => {
            let r = rem.coeff(0).neg_val().checked_div(&rem.coeff(1)).ok()?;
            roots.push(QuadSurd::from_rat(&r));
        }
        Some(2) => roots.extend(quad_roots(&rem)?),
        Some(_) => {}
    }
    let sorted = sort_dedup_surds(roots)?;
    (sorted.len() == expected).then_some(sorted)
}

/// Collects sorted deduplicated rational roots of all polynomials; fails if any root is irrational.
pub(super) fn collect_rat_roots(polys: &[&UniPoly]) -> Option<Vec<Rat>> {
    let mut crit = Vec::new();
    for p in polys {
        for r in certified_poly_roots(p)? {
            if !r.b().is_zero() {
                return None;
            }
            crit.push(r.a().clone());
        }
    }
    crit.sort();
    crit.dedup();
    Some(crit)
}

fn quad_roots(poly: &UniPoly) -> Option<Vec<QuadSurd>> {
    let (a, b, c) = (poly.coeff(2), poly.coeff(1), poly.coeff(0));
    let four_ac = Rat::from_i64(4)
        .checked_mul(&a)
        .ok()?
        .checked_mul(&c)
        .ok()?;
    let disc = b.checked_mul(&b).ok()?.checked_sub(&four_ac).ok()?;
    if disc.is_negative() {
        return Some(Vec::new());
    }
    let two_a = a.checked_mul(&Rat::from_i64(2)).ok()?;
    let mid = b.neg_val().checked_div(&two_a).ok()?;
    if disc.is_zero() {
        return Some(vec![QuadSurd::from_rat(&mid)]);
    }
    let root_d = QuadSurd::from_sqrt_rat(&disc).ok()?;
    let half_d = root_d.checked_div(&QuadSurd::from_rat(&two_a)).ok()?;
    let mid_s = QuadSurd::from_rat(&mid);
    Some(vec![
        mid_s.checked_sub(&half_d).ok()?,
        mid_s.checked_add(&half_d).ok()?,
    ])
}

fn find_rational_root(poly: &UniPoly) -> Option<Rat> {
    let (_, ints) = poly.primitive_int_coeffs().ok()?;
    let first = ints.first()?.to_i64()?;
    let last = ints.last()?.to_i64()?;
    if first == 0 {
        return Some(Rat::zero());
    }
    let num_divs = small_divisors(first.unsigned_abs())?;
    let den_divs = small_divisors(last.unsigned_abs())?;
    for p in &num_divs {
        for q in &den_divs {
            for sign in [1_i64, -1] {
                let r = Rat::new(Int::from_i64(sign * (*p as i64)), Int::from_u64(*q)).ok()?;
                if poly.eval_rat(&r).ok()?.is_zero() {
                    return Some(r);
                }
            }
        }
    }
    None
}

fn small_divisors(n: u64) -> Option<Vec<u64>> {
    if n == 0 || n > 100_000 {
        return None;
    }
    let mut out = Vec::new();
    let mut d = 1_u64;
    while d.saturating_mul(d) <= n {
        if n.is_multiple_of(d) {
            out.push(d);
            if d != n / d {
                out.push(n / d);
            }
        }
        d += 1;
    }
    out.sort_unstable();
    Some(out)
}

/// Sorts and deduplicates exact `QuadSurd` values in ascending real order.
pub(super) fn sort_dedup_surds(mut vals: Vec<QuadSurd>) -> Option<Vec<QuadSurd>> {
    for i in 1..vals.len() {
        let mut j = i;
        while j > 0 && vals[j - 1].cmp_real(&vals[j]).ok()? == Ordering::Greater {
            vals.swap(j - 1, j);
            j -= 1;
        }
    }
    let mut out: Vec<QuadSurd> = Vec::with_capacity(vals.len());
    for v in vals {
        if out
            .last()
            .is_none_or(|prev| prev.cmp_real(&v).ok() != Some(Ordering::Equal))
        {
            out.push(v);
        }
    }
    Some(out)
}

/// Computes one exact rational sample strictly inside every open cell induced by sorted `crit`.
pub(super) fn cell_samples_surd(crit: &[QuadSurd]) -> Option<Vec<QuadSurd>> {
    if crit.is_empty() {
        return Some(vec![QuadSurd::from_rat(&Rat::zero())]);
    }
    let mut out = Vec::with_capacity(crit.len() + 1);
    out.push(QuadSurd::from_rat(&rat_below(&crit[0])?));
    for pair in crit.windows(2) {
        out.push(QuadSurd::from_rat(&rat_between(&pair[0], &pair[1])?));
    }
    out.push(QuadSurd::from_rat(&rat_above(crit.last()?)?));
    Some(out)
}

fn rat_below(v: &QuadSurd) -> Option<Rat> {
    let mut k = Rat::from_i64(-1);
    let step = Rat::from_i64(2);
    for _ in 0..40 {
        if QuadSurd::from_rat(&k).cmp_real(v).ok()? == Ordering::Less {
            return Some(k);
        }
        k = k.checked_mul(&step).ok()?;
    }
    None
}

fn rat_above(v: &QuadSurd) -> Option<Rat> {
    let mut k = Rat::one();
    let step = Rat::from_i64(2);
    for _ in 0..40 {
        if QuadSurd::from_rat(&k).cmp_real(v).ok()? == Ordering::Greater {
            return Some(k);
        }
        k = k.checked_mul(&step).ok()?;
    }
    None
}

fn rat_between(a: &QuadSurd, b: &QuadSurd) -> Option<Rat> {
    let two = Rat::from_i64(2);
    if a.b().is_zero() && b.b().is_zero() {
        return a.a().checked_add(b.a()).ok()?.checked_div(&two).ok();
    }
    let mut lo = rat_below(a)?;
    let mut hi = rat_above(b)?;
    for _ in 0..80 {
        let mid = lo.checked_add(&hi).ok()?.checked_div(&two).ok()?;
        let ms = QuadSurd::from_rat(&mid);
        match (ms.cmp_real(a).ok()?, ms.cmp_real(b).ok()?) {
            (Ordering::Greater, Ordering::Less) => return Some(mid),
            (Ordering::Less | Ordering::Equal, _) => lo = mid,
            (_, Ordering::Greater | Ordering::Equal) => hi = mid,
        }
    }
    None
}

/// Checks if `poly` is a perfect square `q^2` in `Q[param]`, returning exact `q` when so.
pub(super) fn exact_poly_sqrt(poly: &UniPoly) -> Option<UniPoly> {
    if poly.is_zero() {
        return Some(UniPoly::zero());
    }
    let deg = poly.degree()?;
    if deg % 2 != 0 {
        return None;
    }
    let lead_rt = poly.leading_coeff()?.checked_exact_sqrt().ok()??;
    if deg == 0 {
        return Some(UniPoly::constant(lead_rt));
    }
    let half = deg / 2;
    let two_lead = lead_rt.checked_mul(&Rat::from_i64(2)).ok()?;
    let mut q = vec![Rat::zero(); half + 1];
    q[half] = lead_rt;
    for k in (0..half).rev() {
        let mut sum = Rat::zero();
        for j in (k + 1)..=half {
            let other = k + half - j;
            if other < half && other > k {
                sum = sum.checked_add(&q[j].checked_mul(&q[other]).ok()?).ok()?;
            }
        }
        let target = poly.coeff(k + half).checked_sub(&sum).ok()?;
        q[k] = target.checked_div(&two_lead).ok()?;
    }
    let cand = UniPoly::from_coeffs(q).ok()?;
    (cand.checked_mul(&cand).ok()? == *poly).then_some(cand)
}
