//! Univariate polynomial arithmetic and exact `RadNum` root extraction over `Q(sqrt(d))`.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use super::ir::RadNum;
use super::num::{certified_poly_roots, cmp_rad};

/// Exact real roots of polynomial `cs` (low-to-high over `Q(sqrt(d))`) as `RadNum`s.
pub(super) fn poly_rad_roots(cs: &[QuadSurd]) -> Option<Vec<RadNum>> {
    let mut end = cs.len();
    while end > 0 && cs[end - 1].is_zero() {
        end -= 1;
    }
    let cs = &cs[..end];
    if cs.len() <= 1 {
        return Some(Vec::new());
    }
    if cs[0].is_zero() {
        let mut out = poly_rad_roots(&cs[1..])?;
        out.push(RadNum::from_rat(&Rat::zero()));
        return Some(out);
    }
    match cs.len() - 1 {
        1 => {
            let root = QuadSurd::from_rat(&Rat::zero())
                .checked_sub(&cs[0])
                .ok()?
                .checked_div(&cs[1])
                .ok()?;
            Some(vec![RadNum::from_surd(root)])
        }
        2 => quad_rad_roots(&cs[2], &cs[1], &cs[0]),
        4 if cs[1].is_zero() && cs[3].is_zero() => biquad_rad_roots(&cs[4], &cs[2], &cs[0]),
        3 | 4 if cs.iter().all(|c| c.b().is_zero()) => {
            let uni = UniPoly::from_coeffs(cs.iter().map(|c| c.a().clone()).collect()).ok()?;
            let roots = certified_poly_roots(&uni)?;
            Some(roots.into_iter().map(RadNum::from_surd).collect())
        }
        _ => None,
    }
}

fn quad_rad_roots(a: &QuadSurd, b: &QuadSurd, c: &QuadSurd) -> Option<Vec<RadNum>> {
    let four = QuadSurd::from_rat(&Rat::from_i64(4));
    let disc = b
        .checked_mul(b)
        .ok()?
        .checked_sub(&four.checked_mul(a).ok()?.checked_mul(c).ok()?)
        .ok()?;
    let ds = disc.sign_real().ok()?;
    if ds == Ordering::Less {
        return Some(Vec::new());
    }
    let two_a = QuadSurd::from_rat(&Rat::from_i64(2)).checked_mul(a).ok()?;
    let neg_b = QuadSurd::from_rat(&Rat::zero()).checked_sub(b).ok()?;
    let base = neg_b.checked_div(&two_a).ok()?;
    if ds == Ordering::Equal {
        return Some(vec![RadNum::from_surd(base)]);
    }
    let step = QuadSurd::from_rat(&Rat::one()).checked_div(&two_a).ok()?;
    let neg_step = QuadSurd::from_rat(&Rat::zero()).checked_sub(&step).ok()?;
    Some(vec![
        RadNum::new(base.clone(), neg_step, disc.clone())?,
        RadNum::new(base, step, disc)?,
    ])
}

fn biquad_rad_roots(a: &QuadSurd, b: &QuadSurd, c: &QuadSurd) -> Option<Vec<RadNum>> {
    let us = quad_rad_roots(a, b, c)?;
    let zero = QuadSurd::from_rat(&Rat::zero());
    let one = QuadSurd::from_rat(&Rat::one());
    let neg_one = QuadSurd::from_rat(&Rat::from_i64(-1));
    let mut out = Vec::new();
    for u in us {
        let su = cmp_rad(&u, &RadNum::from_rat(&Rat::zero()))?;
        if su == Ordering::Less {
            continue;
        }
        if su == Ordering::Equal {
            out.push(RadNum::from_rat(&Rat::zero()));
            continue;
        }
        let u_s = u.as_surd()?;
        out.push(RadNum::new(zero.clone(), neg_one.clone(), u_s.clone())?);
        out.push(RadNum::new(zero.clone(), one.clone(), u_s.clone())?);
    }
    Some(out)
}

pub(super) fn is_poly_one(p: &[QuadSurd]) -> bool {
    p.len() == 1 && p[0] == QuadSurd::from_rat(&Rat::one())
}

fn poly_trim(mut p: Vec<QuadSurd>) -> Vec<QuadSurd> {
    while p.last().is_some_and(QuadSurd::is_zero) {
        p.pop();
    }
    p
}

pub(super) fn poly_add(a: &[QuadSurd], b: &[QuadSurd]) -> Option<Vec<QuadSurd>> {
    let n = a.len().max(b.len());
    let z = QuadSurd::from_rat(&Rat::zero());
    let mut out = Vec::with_capacity(n);
    for i in 0..n {
        out.push(
            a.get(i)
                .unwrap_or(&z)
                .checked_add(b.get(i).unwrap_or(&z))
                .ok()?,
        );
    }
    Some(poly_trim(out))
}

pub(super) fn poly_sub(a: &[QuadSurd], b: &[QuadSurd]) -> Option<Vec<QuadSurd>> {
    let n = a.len().max(b.len());
    let z = QuadSurd::from_rat(&Rat::zero());
    let mut out = Vec::with_capacity(n);
    for i in 0..n {
        out.push(
            a.get(i)
                .unwrap_or(&z)
                .checked_sub(b.get(i).unwrap_or(&z))
                .ok()?,
        );
    }
    Some(poly_trim(out))
}

pub(super) fn poly_scale(a: &[QuadSurd], k: &Rat) -> Option<Vec<QuadSurd>> {
    let ks = QuadSurd::from_rat(k);
    let mut out = Vec::with_capacity(a.len());
    for c in a {
        out.push(c.checked_mul(&ks).ok()?);
    }
    Some(poly_trim(out))
}

pub(super) fn poly_mul(a: &[QuadSurd], b: &[QuadSurd]) -> Option<Vec<QuadSurd>> {
    if a.is_empty() || b.is_empty() {
        return Some(Vec::new());
    }
    let deg = (a.len() - 1) + (b.len() - 1);
    if deg > 6 {
        return None;
    }
    let mut out = vec![QuadSurd::from_rat(&Rat::zero()); deg + 1];
    for (i, ca) in a.iter().enumerate() {
        for (j, cb) in b.iter().enumerate() {
            let prod = ca.checked_mul(cb).ok()?;
            out[i + j] = out[i + j].checked_add(&prod).ok()?;
        }
    }
    Some(poly_trim(out))
}
