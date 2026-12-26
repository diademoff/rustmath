//! Certified root extraction, sample construction, interval assembly,
//! rational root-chart evaluation, and integer floor/ceil helpers.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{Bound, Interval, RelOp};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use super::num::{RadNum, clean_expr, cmp_rad, rel_holds, sign_poly_at_rad};
use super::setop::RealSet;

pub(super) fn certified_roots(poly: &UniPoly) -> Option<Vec<QuadSurd>> {
    if poly.degree().is_none_or(|d| d == 0) {
        return Some(Vec::new());
    }
    let expected = crate::verify::sturm_real_root_count(poly).ok()?;
    if expected == 0 {
        return Some(Vec::new());
    }
    let roots = super::super::ineq_extra::roots_of(poly).ok()?;
    let sorted = super::super::ineq_extra::sorted_roots(roots).ok()?;
    (sorted.len() == expected).then_some(sorted)
}

pub(super) fn sample_between(lo: &QuadSurd, hi: &QuadSurd) -> Option<QuadSurd> {
    let mut a = Rat::from_i64(-1);
    let mut b = Rat::from_i64(1);
    while QuadSurd::from_rat(&a).cmp_real(lo).ok()? != Ordering::Less {
        a = a.checked_mul(&Rat::from_i64(2)).ok()?;
    }
    while QuadSurd::from_rat(&b).cmp_real(hi).ok()? != Ordering::Greater {
        b = b.checked_mul(&Rat::from_i64(2)).ok()?;
    }
    let two = Rat::from_i64(2);
    for _ in 0..96 {
        let mid = a.checked_add(&b).ok()?.checked_div(&two).ok()?;
        let cand = QuadSurd::from_rat(&mid);
        match (cand.cmp_real(lo).ok()?, cand.cmp_real(hi).ok()?) {
            (Ordering::Greater, Ordering::Less) => return Some(cand),
            (Ordering::Less | Ordering::Equal, _) => a = mid,
            (_, Ordering::Greater | Ordering::Equal) => b = mid,
        }
    }
    None
}

pub(super) fn outer_samples(crit: &[QuadSurd]) -> Option<Vec<QuadSurd>> {
    let Some(first) = crit.first() else {
        return Some(vec![QuadSurd::from_rat(&Rat::zero())]);
    };
    let last = crit.last().unwrap_or(first);
    let mut below = Rat::from_i64(-1);
    while QuadSurd::from_rat(&below).cmp_real(first).ok()? != Ordering::Less {
        below = below.checked_mul(&Rat::from_i64(2)).ok()?;
    }
    let mut out = Vec::with_capacity(crit.len() + 1);
    out.push(QuadSurd::from_rat(&below));
    for pair in crit.windows(2) {
        out.push(sample_between(&pair[0], &pair[1])?);
    }
    let mut above = Rat::from_i64(1);
    while QuadSurd::from_rat(&above).cmp_real(last).ok()? != Ordering::Greater {
        above = above.checked_mul(&Rat::from_i64(2)).ok()?;
    }
    out.push(QuadSurd::from_rat(&above));
    Some(out)
}

pub(super) fn assemble_intervals(
    crit: &[QuadSurd],
    open_holds: &[bool],
    pt_holds: &[bool],
) -> Option<Vec<Interval>> {
    if open_holds.len() != crit.len() + 1 || pt_holds.len() != crit.len() {
        return None;
    }
    let mut out = Vec::new();
    let mut cur_lo: Option<Bound> = open_holds[0].then(Bound::neg_inf);
    for (i, c) in crit.iter().enumerate() {
        let e = clean_expr(c.to_expr());
        match (cur_lo.take(), pt_holds[i], open_holds[i + 1]) {
            (Some(lo), true, true) => cur_lo = Some(lo),
            (Some(lo), true, false) => out.push(Interval::new(lo, Bound::closed(e)).ok()?),
            (Some(lo), false, true) => {
                out.push(Interval::new(lo, Bound::open(e.clone())).ok()?);
                cur_lo = Some(Bound::open(e));
            }
            (Some(lo), false, false) => out.push(Interval::new(lo, Bound::open(e)).ok()?),
            (None, true, true) => cur_lo = Some(Bound::closed(e)),
            (None, true, false) => out.push(Interval::point(e)),
            (None, false, true) => cur_lo = Some(Bound::open(e)),
            (None, false, false) => {}
        }
    }
    if let Some(lo) = cur_lo {
        out.push(Interval::new(lo, Bound::pos_inf()).ok()?);
    }
    Some(out)
}

pub(super) fn floor_rad_i64(val: &RadNum) -> Option<i64> {
    let (mut lo, mut hi) = (-1_000_001i64, 1_000_001i64);
    if cmp_rad(val, &RadNum::from_rat(&Rat::from_i64(lo)))? == Ordering::Less
        || cmp_rad(val, &RadNum::from_rat(&Rat::from_i64(hi)))? != Ordering::Less
    {
        return None;
    }
    while lo + 1 < hi {
        let mid = lo + (hi - lo) / 2;
        if cmp_rad(val, &RadNum::from_rat(&Rat::from_i64(mid)))? != Ordering::Less {
            lo = mid;
        } else {
            hi = mid;
        }
    }
    Some(lo)
}

pub(super) fn ceil_rad_i64(val: &RadNum) -> Option<i64> {
    let f = floor_rad_i64(val)?;
    if cmp_rad(val, &RadNum::from_rat(&Rat::from_i64(f)))? == Ordering::Equal {
        Some(f)
    } else {
        f.checked_add(1)
    }
}

pub(super) fn floor_rat_i64(r: &Rat) -> Option<i64> {
    r.numer().checked_div_euclid(&r.denom()).ok()?.to_i64()
}

pub(super) fn push_crit_poly(out: &mut Vec<UniPoly>, poly: UniPoly) {
    if poly.degree().is_some_and(|d| d >= 1)
        && let Ok(mon) = poly.monic()
        && !out.contains(&mon)
    {
        out.push(mon);
    }
}

pub(super) fn sort_dedup_rads(mut vals: Vec<RadNum>) -> Option<Vec<RadNum>> {
    for i in 1..vals.len() {
        let mut j = i;
        while j > 0 && cmp_rad(&vals[j - 1], &vals[j])? == Ordering::Greater {
            vals.swap(j - 1, j);
            j -= 1;
        }
    }
    let mut out: Vec<RadNum> = Vec::with_capacity(vals.len());
    for v in vals {
        if out
            .last()
            .is_none_or(|p| cmp_rad(p, &v) != Some(Ordering::Equal))
        {
            out.push(v);
        }
    }
    Some(out)
}

pub(super) fn rad_cell_samples(pts: &[RadNum]) -> Option<Vec<RadNum>> {
    if pts.is_empty() {
        return Some(vec![RadNum::from_rat(&Rat::zero())]);
    }
    let mut out = Vec::with_capacity(pts.len() + 1);
    let mut lo = Rat::from_i64(-1);
    while cmp_rad(&RadNum::from_rat(&lo), &pts[0])? != Ordering::Less {
        lo = lo.checked_mul(&Rat::from_i64(2)).ok()?;
    }
    out.push(RadNum::from_rat(&lo));
    for pair in pts.windows(2) {
        out.push(rad_between(&pair[0], &pair[1])?);
    }
    let last = pts.last()?;
    let mut hi = Rat::from_i64(1);
    while cmp_rad(&RadNum::from_rat(&hi), last)? != Ordering::Greater {
        hi = hi.checked_mul(&Rat::from_i64(2)).ok()?;
    }
    out.push(RadNum::from_rat(&hi));
    Some(out)
}

fn rad_between(lo: &RadNum, hi: &RadNum) -> Option<RadNum> {
    let (mut a, mut b) = (Rat::from_i64(-1), Rat::from_i64(1));
    while cmp_rad(&RadNum::from_rat(&a), lo)? != Ordering::Less {
        a = a.checked_mul(&Rat::from_i64(2)).ok()?;
    }
    while cmp_rad(&RadNum::from_rat(&b), hi)? != Ordering::Greater {
        b = b.checked_mul(&Rat::from_i64(2)).ok()?;
    }
    let two = Rat::from_i64(2);
    for _ in 0..96 {
        let mid = a.checked_add(&b).ok()?.checked_div(&two).ok()?;
        let c = RadNum::from_rat(&mid);
        match (cmp_rad(&c, lo)?, cmp_rad(&c, hi)?) {
            (Ordering::Greater, Ordering::Less) => return Some(c),
            (Ordering::Less | Ordering::Equal, _) => a = mid,
            (_, Ordering::Greater | Ordering::Equal) => b = mid,
        }
    }
    None
}

/// Exact real roots of a degree `<= 2` (or rational-coeff degree `<= 6`) polynomial over `QuadSurd`.
pub(super) fn surd_poly_roots(coeffs: &[QuadSurd]) -> Option<Vec<RadNum>> {
    match coeffs.len() {
        0 | 1 => Some(Vec::new()),
        2 => {
            let neg_c = QuadSurd::from_rat(&Rat::zero())
                .checked_sub(&coeffs[0])
                .ok()?;
            Some(vec![RadNum::from_surd(neg_c.checked_div(&coeffs[1]).ok()?)])
        }
        3 => quad_surd_roots(&coeffs[2], &coeffs[1], &coeffs[0]),
        _ if coeffs.iter().all(|c| c.b().is_zero()) => {
            let uni = UniPoly::from_coeffs(coeffs.iter().map(|c| c.a().clone()).collect()).ok()?;
            Some(
                certified_roots(&uni)?
                    .into_iter()
                    .map(RadNum::from_surd)
                    .collect(),
            )
        }
        _ => None,
    }
}

fn quad_surd_roots(a: &QuadSurd, b: &QuadSurd, c: &QuadSurd) -> Option<Vec<RadNum>> {
    let four_ac = QuadSurd::from_rat(&Rat::from_i64(4))
        .checked_mul(a)
        .ok()?
        .checked_mul(c)
        .ok()?;
    let disc = b.checked_mul(b).ok()?.checked_sub(&four_ac).ok()?;
    let ds = disc.sign_real().ok()?;
    if ds == Ordering::Less {
        return Some(Vec::new());
    }
    let two_a = a.checked_mul(&QuadSurd::from_rat(&Rat::from_i64(2))).ok()?;
    let neg_b = QuadSurd::from_rat(&Rat::zero()).checked_sub(b).ok()?;
    let base = neg_b.checked_div(&two_a).ok()?;
    if ds == Ordering::Equal {
        return Some(vec![RadNum::from_surd(base)]);
    }
    let inv = QuadSurd::from_rat(&Rat::one()).checked_div(&two_a).ok()?;
    let neg_inv = QuadSurd::from_rat(&Rat::zero()).checked_sub(&inv).ok()?;
    let r1 = RadNum::new(base.clone(), neg_inv, disc.clone())?;
    let r2 = RadNum::new(base, inv, disc)?;
    Some(match cmp_rad(&r1, &r2)? {
        Ordering::Less => vec![r1, r2],
        Ordering::Greater => vec![r2, r1],
        Ordering::Equal => vec![r1],
    })
}

/// Exact real solution set of `N(x) / D(x) <op> 0` (requiring `D(x) != 0`).
pub(super) fn rational_rel_set(num: &[QuadSurd], den: &[QuadSurd], op: RelOp) -> Option<RealSet> {
    if den.is_empty() {
        return Some(RealSet::empty());
    }
    let mut pts = surd_poly_roots(num)?;
    pts.extend(surd_poly_roots(den)?);
    let pts = sort_dedup_rads(pts)?;
    let samples = rad_cell_samples(&pts)?;
    let eval_pt = |pt: &RadNum| -> Option<bool> {
        let ds = sign_poly_at_rad(den, pt)?;
        if ds == Ordering::Equal {
            return Some(false);
        }
        let ns = sign_poly_at_rad(num, pt)?;
        Some(rel_holds(
            op,
            if ds == Ordering::Less {
                ns.reverse()
            } else {
                ns
            },
        ))
    };
    let pt_in = pts.iter().map(eval_pt).collect::<Option<Vec<_>>>()?;
    let open_in = samples.iter().map(eval_pt).collect::<Option<Vec<_>>>()?;
    RealSet::from_cells(&pts, &pt_in, &open_in)
}
