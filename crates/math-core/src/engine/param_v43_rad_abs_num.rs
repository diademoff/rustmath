//! Exact radical arithmetic, Sturm-certified root extraction, and rational
//! cell samplers for `param_v43_rad_abs`.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::RelOp;
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use super::ir::RadNum;

/// Exact sign of `a + b * sqrt(r)` where `a, b, r` share a `QuadSurd` field.
pub(super) fn sign_one_sqrt(a: &QuadSurd, b: &QuadSurd, r: &QuadSurd) -> Option<Ordering> {
    let rs = r.sign_real().ok()?;
    if rs == Ordering::Less {
        return None;
    }
    if b.is_zero() || rs == Ordering::Equal {
        return a.sign_real().ok();
    }
    let (sa, sb) = (a.sign_real().ok()?, b.sign_real().ok()?);
    if sa == Ordering::Equal || sa == sb {
        return Some(sb);
    }
    let a2 = a.checked_mul(a).ok()?;
    let b2r = b.checked_mul(b).ok()?.checked_mul(r).ok()?;
    let diff = a2.checked_sub(&b2r).ok()?.sign_real().ok()?;
    Some(match diff {
        Ordering::Equal => Ordering::Equal,
        Ordering::Greater => sa,
        Ordering::Less => sb,
    })
}

/// Exact sign of `y * sqrt(d1) + z * sqrt(d2)` for `d1, d2 >= 0` in one field.
fn sign_two_sqrts(y: &QuadSurd, d1: &QuadSurd, z: &QuadSurd, d2: &QuadSurd) -> Option<Ordering> {
    let (s1, s2) = (d1.sign_real().ok()?, d2.sign_real().ok()?);
    if s1 == Ordering::Less || s2 == Ordering::Less {
        return None;
    }
    let sy = if s1 == Ordering::Equal {
        Ordering::Equal
    } else {
        y.sign_real().ok()?
    };
    let sz = if s2 == Ordering::Equal {
        Ordering::Equal
    } else {
        z.sign_real().ok()?
    };
    if sy == Ordering::Equal {
        return Some(sz);
    }
    if sz == Ordering::Equal || sy == sz {
        return Some(sy);
    }
    let lhs = y.checked_mul(y).ok()?.checked_mul(d1).ok()?;
    let rhs = z.checked_mul(z).ok()?.checked_mul(d2).ok()?;
    let cmp = lhs.checked_sub(&rhs).ok()?.sign_real().ok()?;
    Some(match cmp {
        Ordering::Equal => Ordering::Equal,
        Ordering::Greater => sy,
        Ordering::Less => sz,
    })
}

/// Exact real comparison of two `RadNum` values sharing a `QuadSurd` base field.
pub(super) fn cmp_rad(lhs: &RadNum, rhs: &RadNum) -> Option<Ordering> {
    if let (Some(a), Some(b)) = (lhs.as_surd(), rhs.as_surd()) {
        return a.cmp_real(b).ok();
    }
    let x = lhs.base.checked_sub(&rhs.base).ok()?;
    let y = lhs.coeff.clone();
    let neg_one = QuadSurd::from_rat(&Rat::from_i64(-1));
    let z = rhs.coeff.checked_mul(&neg_one).ok()?;
    if z.is_zero() || rhs.rad.is_zero() {
        return sign_one_sqrt(&x, &y, &lhs.rad);
    }
    if y.is_zero() || lhs.rad.is_zero() {
        return sign_one_sqrt(&x, &z, &rhs.rad);
    }
    if lhs.rad == rhs.rad {
        return sign_one_sqrt(&x, &y.checked_add(&z).ok()?, &lhs.rad);
    }
    cmp_rad_distinct(&x, &y, &lhs.rad, &z, &rhs.rad)
}

fn cmp_rad_distinct(
    x: &QuadSurd,
    y: &QuadSurd,
    d1: &QuadSurd,
    z: &QuadSurd,
    d2: &QuadSurd,
) -> Option<Ordering> {
    let su = sign_two_sqrts(y, d1, z, d2)?;
    if su == Ordering::Equal {
        return x.sign_real().ok();
    }
    let sx = x.sign_real().ok()?;
    if sx == Ordering::Equal || sx == su {
        return Some(su);
    }
    let y2d1 = y.checked_mul(y).ok()?.checked_mul(d1).ok()?;
    let z2d2 = z.checked_mul(z).ok()?.checked_mul(d2).ok()?;
    let x2 = x.checked_mul(x).ok()?;
    let p_part = y2d1.checked_add(&z2d2).ok()?.checked_sub(&x2).ok()?;
    let two = QuadSurd::from_rat(&Rat::from_i64(2));
    let q_part = two.checked_mul(y).ok()?.checked_mul(z).ok()?;
    let r_part = d1.checked_mul(d2).ok()?;
    let cmp = sign_one_sqrt(&p_part, &q_part, &r_part)?;
    Some(match cmp {
        Ordering::Equal => Ordering::Equal,
        Ordering::Greater => su,
        Ordering::Less => sx,
    })
}

/// Evaluates polynomial `coeffs` (low-to-high) at `x: RadNum` -> `(A, B)` for `A + B*sqrt(x.rad)`.
pub(super) fn eval_poly_rad(coeffs: &[QuadSurd], x: &RadNum) -> Option<(QuadSurd, QuadSurd)> {
    let mut a = QuadSurd::from_rat(&Rat::zero());
    let mut b = QuadSurd::from_rat(&Rat::zero());
    for c in coeffs.iter().rev() {
        let bxr = b.checked_mul(&x.coeff).ok()?.checked_mul(&x.rad).ok()?;
        let na = a
            .checked_mul(&x.base)
            .ok()?
            .checked_add(&bxr)
            .ok()?
            .checked_add(c)
            .ok()?;
        let nb = a
            .checked_mul(&x.coeff)
            .ok()?
            .checked_add(&b.checked_mul(&x.base).ok()?)
            .ok()?;
        a = na;
        b = nb;
    }
    Some((a, b))
}

/// Multiplies `(a1 + b1*sqrt(r)) * (a2 + b2*sqrt(r))` in `Q(sqrt(d))[sqrt(r)]`.
pub(super) fn mul_pair(
    p: &(QuadSurd, QuadSurd),
    q: &(QuadSurd, QuadSurd),
    r: &QuadSurd,
) -> Option<(QuadSurd, QuadSurd)> {
    let aa = p.0.checked_mul(&q.0).ok()?;
    let bbr = p.1.checked_mul(&q.1).ok()?.checked_mul(r).ok()?;
    let ab = p.0.checked_mul(&q.1).ok()?;
    let ba = p.1.checked_mul(&q.0).ok()?;
    Some((aa.checked_add(&bbr).ok()?, ab.checked_add(&ba).ok()?))
}

/// Adds `(a1 + b1*sqrt(r)) + (a2 + b2*sqrt(r))`.
pub(super) fn add_pair(
    p: &(QuadSurd, QuadSurd),
    q: &(QuadSurd, QuadSurd),
) -> Option<(QuadSurd, QuadSurd)> {
    Some((p.0.checked_add(&q.0).ok()?, p.1.checked_add(&q.1).ok()?))
}

/// Subtracts `(a1 + b1*sqrt(r)) - (a2 + b2*sqrt(r))`.
pub(super) fn sub_pair(
    p: &(QuadSurd, QuadSurd),
    q: &(QuadSurd, QuadSurd),
) -> Option<(QuadSurd, QuadSurd)> {
    Some((p.0.checked_sub(&q.0).ok()?, p.1.checked_sub(&q.1).ok()?))
}

/// Exact sign of `u * sqrt(q) + v` where `u, q, v` live in `Q(sqrt(d))[sqrt(r)]`.
pub(super) fn sign_pair_one_sqrt(
    u: &(QuadSurd, QuadSurd),
    q: &(QuadSurd, QuadSurd),
    v: &(QuadSurd, QuadSurd),
    r: &QuadSurd,
) -> Option<Ordering> {
    let sq = sign_one_sqrt(&q.0, &q.1, r)?;
    if sq == Ordering::Less {
        return None;
    }
    let sv = sign_one_sqrt(&v.0, &v.1, r)?;
    let su = sign_one_sqrt(&u.0, &u.1, r)?;
    if sq == Ordering::Equal || su == Ordering::Equal {
        return Some(sv);
    }
    if sv == Ordering::Equal || su == sv {
        return Some(su);
    }
    let u2q = mul_pair(&mul_pair(u, u, r)?, q, r)?;
    let v2 = mul_pair(v, v, r)?;
    let diff = sub_pair(&u2q, &v2)?;
    let sd = sign_one_sqrt(&diff.0, &diff.1, r)?;
    Some(match sd {
        Ordering::Equal => Ordering::Equal,
        Ordering::Greater => su,
        Ordering::Less => sv,
    })
}

fn sign_pair_sum_sqrts(
    u: &(QuadSurd, QuadSurd),
    q1: &(QuadSurd, QuadSurd),
    v: &(QuadSurd, QuadSurd),
    q2: &(QuadSurd, QuadSurd),
    r: &QuadSurd,
) -> Option<Ordering> {
    let su = sign_one_sqrt(&u.0, &u.1, r)?;
    let sv = sign_one_sqrt(&v.0, &v.1, r)?;
    if su == Ordering::Equal {
        return Some(sv);
    }
    if sv == Ordering::Equal || su == sv {
        return Some(su);
    }
    let lhs = mul_pair(&mul_pair(u, u, r)?, q1, r)?;
    let rhs = mul_pair(&mul_pair(v, v, r)?, q2, r)?;
    let d = sub_pair(&lhs, &rhs)?;
    Some(match sign_one_sqrt(&d.0, &d.1, r)? {
        Ordering::Equal => Ordering::Equal,
        Ordering::Greater => su,
        Ordering::Less => sv,
    })
}

/// Exact sign of `u * sqrt(q1) + v * sqrt(q2) + w` in `Q(sqrt(d))[sqrt(r)]`.
pub(super) fn sign_pair_two_sqrt(
    u: &(QuadSurd, QuadSurd),
    q1: &(QuadSurd, QuadSurd),
    v: &(QuadSurd, QuadSurd),
    q2: &(QuadSurd, QuadSurd),
    w: &(QuadSurd, QuadSurd),
    r: &QuadSurd,
) -> Option<Ordering> {
    let sq1 = sign_one_sqrt(&q1.0, &q1.1, r)?;
    let sq2 = sign_one_sqrt(&q2.0, &q2.1, r)?;
    if sq1 == Ordering::Less || sq2 == Ordering::Less {
        return None;
    }
    if sq1 == Ordering::Equal {
        return sign_pair_one_sqrt(v, q2, w, r);
    }
    if sq2 == Ordering::Equal {
        return sign_pair_one_sqrt(u, q1, w, r);
    }
    let st = sign_pair_sum_sqrts(u, q1, v, q2, r)?;
    let sw = sign_one_sqrt(&w.0, &w.1, r)?;
    if sw == Ordering::Equal || st == Ordering::Equal || st == sw {
        return Some(if st == Ordering::Equal { sw } else { st });
    }
    let u2q1 = mul_pair(&mul_pair(u, u, r)?, q1, r)?;
    let v2q2 = mul_pair(&mul_pair(v, v, r)?, q2, r)?;
    let w2 = mul_pair(w, w, r)?;
    let rest = sub_pair(&add_pair(&u2q1, &v2q2)?, &w2)?;
    let two = (
        QuadSurd::from_rat(&Rat::from_i64(2)),
        QuadSurd::from_rat(&Rat::zero()),
    );
    let cross = mul_pair(&two, &mul_pair(u, v, r)?, r)?;
    let q12 = mul_pair(q1, q2, r)?;
    let cmp = sign_pair_one_sqrt(&cross, &q12, &rest, r)?;
    Some(match cmp {
        Ordering::Equal => Ordering::Equal,
        Ordering::Greater => st,
        Ordering::Less => sw,
    })
}

/// Checks if `op` holds for sign `ord`.
pub(super) fn rel_holds(op: RelOp, ord: Ordering) -> bool {
    match op {
        RelOp::Eq => ord == Ordering::Equal,
        RelOp::Neq => ord != Ordering::Equal,
        RelOp::Lt => ord == Ordering::Less,
        RelOp::Le => ord != Ordering::Greater,
        RelOp::Gt => ord == Ordering::Greater,
        RelOp::Ge => ord != Ordering::Less,
    }
}

/// Exact certified `QuadSurd` roots of `poly` (fails closed if any root is non-surd).
pub(super) fn certified_poly_roots(poly: &UniPoly) -> Option<Vec<QuadSurd>> {
    if poly.degree().is_none_or(|d| d == 0) {
        return Some(Vec::new());
    }
    let roots = super::super::ineq_extra::roots_of(poly).ok()?;
    let expected = crate::verify::sturm_real_root_count(poly).ok()?;
    let sorted = super::super::ineq_extra::sorted_roots(roots).ok()?;
    (sorted.len() == expected).then_some(sorted)
}

/// Exact rational strictly between `lo` and `hi` (`lo < hi`).
pub(super) fn sample_between_rat(lo: &QuadSurd, hi: &QuadSurd) -> Option<Rat> {
    let mut a = Rat::from_i64(-1);
    let mut b = Rat::from_i64(1);
    let two = Rat::from_i64(2);
    while QuadSurd::from_rat(&a).cmp_real(lo).ok()? != Ordering::Less {
        a = a.checked_mul(&two).ok()?;
    }
    while QuadSurd::from_rat(&b).cmp_real(hi).ok()? != Ordering::Greater {
        b = b.checked_mul(&two).ok()?;
    }
    for _ in 0..96 {
        let mid = a.checked_add(&b).ok()?.checked_div(&two).ok()?;
        let cand = QuadSurd::from_rat(&mid);
        match (cand.cmp_real(lo).ok()?, cand.cmp_real(hi).ok()?) {
            (Ordering::Greater, Ordering::Less) => return Some(mid),
            (Ordering::Less | Ordering::Equal, _) => a = mid,
            (_, Ordering::Greater | Ordering::Equal) => b = mid,
        }
    }
    None
}

/// Exact rational cell samples for sorted critical `QuadSurd` points `crit`.
pub(super) fn cell_samples_rat(crit: &[QuadSurd]) -> Option<Vec<Rat>> {
    let Some(first) = crit.first() else {
        return Some(vec![Rat::zero()]);
    };
    let last = crit.last().unwrap_or(first);
    let mut out = Vec::with_capacity(crit.len() + 1);
    let two = Rat::from_i64(2);
    let mut below = Rat::from_i64(-1);
    while QuadSurd::from_rat(&below).cmp_real(first).ok()? != Ordering::Less {
        below = below.checked_mul(&two).ok()?;
    }
    out.push(below);
    for pair in crit.windows(2) {
        out.push(sample_between_rat(&pair[0], &pair[1])?);
    }
    let mut above = Rat::from_i64(1);
    while QuadSurd::from_rat(&above).cmp_real(last).ok()? != Ordering::Greater {
        above = above.checked_mul(&two).ok()?;
    }
    out.push(above);
    Some(out)
}

/// Exact rational strictly between two `RadNum` values `lo < hi`.
pub(super) fn sample_between_rad(lo: &RadNum, hi: &RadNum) -> Option<RadNum> {
    let mut a = Rat::from_i64(-1);
    let mut b = Rat::from_i64(1);
    let two = Rat::from_i64(2);
    while cmp_rad(&RadNum::from_rat(&a), lo)? != Ordering::Less {
        a = a.checked_mul(&two).ok()?;
    }
    while cmp_rad(&RadNum::from_rat(&b), hi)? != Ordering::Greater {
        b = b.checked_mul(&two).ok()?;
    }
    for _ in 0..96 {
        let mid = a.checked_add(&b).ok()?.checked_div(&two).ok()?;
        let cand = RadNum::from_rat(&mid);
        match (cmp_rad(&cand, lo)?, cmp_rad(&cand, hi)?) {
            (Ordering::Greater, Ordering::Less) => return Some(cand),
            (Ordering::Less | Ordering::Equal, _) => a = mid,
            (_, Ordering::Greater | Ordering::Equal) => b = mid,
        }
    }
    None
}

/// Exact rational cell samples for sorted `RadNum` points.
pub(super) fn rad_cell_samples(pts: &[RadNum]) -> Option<Vec<RadNum>> {
    let Some(first) = pts.first() else {
        return Some(vec![RadNum::from_rat(&Rat::zero())]);
    };
    let last = pts.last().unwrap_or(first);
    let mut out = Vec::with_capacity(pts.len() + 1);
    let two = Rat::from_i64(2);
    let mut below = Rat::from_i64(-1);
    while cmp_rad(&RadNum::from_rat(&below), first)? != Ordering::Less {
        below = below.checked_mul(&two).ok()?;
    }
    out.push(RadNum::from_rat(&below));
    for pair in pts.windows(2) {
        out.push(sample_between_rad(&pair[0], &pair[1])?);
    }
    let mut above = Rat::from_i64(1);
    while cmp_rad(&RadNum::from_rat(&above), last)? != Ordering::Greater {
        above = above.checked_mul(&two).ok()?;
    }
    out.push(RadNum::from_rat(&above));
    Some(out)
}

/// Sorts and deduplicates a `Vec<RadNum>` by exact real order.
pub(super) fn sort_dedup_rad(mut pts: Vec<RadNum>) -> Option<Vec<RadNum>> {
    for i in 1..pts.len() {
        let mut j = i;
        while j > 0 && cmp_rad(&pts[j - 1], &pts[j])? == Ordering::Greater {
            pts.swap(j - 1, j);
            j -= 1;
        }
    }
    let mut out: Vec<RadNum> = Vec::with_capacity(pts.len());
    for pt in pts {
        if out
            .last()
            .is_none_or(|prev| cmp_rad(prev, &pt) == Some(Ordering::Less))
        {
            out.push(pt);
        }
    }
    Some(out)
}
