//! Exact `QuadSurd` polynomial root-finding, discriminants, resultants, and interval helpers.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use super::query_sub::TIv;
use super::roots::{certified_poly_roots, sort_dedup_surds};

/// Evaluates a slice of parameter polynomials at `p_val`, trimming trailing zeros.
pub(super) fn eval_coeffs_at(coeffs: &[UniPoly], p_val: &QuadSurd) -> Option<Vec<QuadSurd>> {
    let mut out = Vec::with_capacity(coeffs.len());
    for c in coeffs {
        out.push(c.eval_surd(p_val).ok()?);
    }
    while out.last().is_some_and(QuadSurd::is_zero) {
        out.pop();
    }
    Some(out)
}

/// Evaluates a `QuadSurd`-coefficient polynomial at `t` using Horner's method.
pub(super) fn eval_surd_poly(coeffs: &[QuadSurd], t: &QuadSurd) -> Option<QuadSurd> {
    let mut acc = QuadSurd::from_rat(&Rat::zero());
    for c in coeffs.iter().rev() {
        acc = acc.checked_mul(t).ok()?.checked_add(c).ok()?;
    }
    Some(acc)
}

/// Finds all real roots of a degree `<= 2`, biquadratic degree-4, or rational-coeff polynomial.
pub(super) fn surd_poly_roots(coeffs: &[QuadSurd]) -> Option<Vec<QuadSurd>> {
    match coeffs.len().saturating_sub(1) {
        0 => Some(Vec::new()),
        1 => {
            let neg_c0 = coeffs[0]
                .checked_mul(&QuadSurd::from_rat(&Rat::from_i64(-1)))
                .ok()?;
            Some(vec![neg_c0.checked_div(&coeffs[1]).ok()?])
        }
        2 => surd_quad_roots(&coeffs[2], &coeffs[1], &coeffs[0]),
        4 if coeffs[1].is_zero() && coeffs[3].is_zero() => {
            let u_roots = surd_quad_roots(&coeffs[4], &coeffs[2], &coeffs[0])?;
            let mut out = Vec::new();
            let neg1 = QuadSurd::from_rat(&Rat::from_i64(-1));
            for u in u_roots {
                match u.sign_real().ok()? {
                    Ordering::Less => {}
                    Ordering::Equal => out.push(QuadSurd::from_rat(&Rat::zero())),
                    Ordering::Greater => {
                        let r = surd_sqrt(&u)?;
                        out.push(r.checked_mul(&neg1).ok()?);
                        out.push(r);
                    }
                }
            }
            sort_dedup_surds(out)
        }
        _ => {
            if coeffs.iter().all(|c| c.b().is_zero()) {
                let u =
                    UniPoly::from_coeffs(coeffs.iter().map(|c| c.a().clone()).collect()).ok()?;
                return certified_poly_roots(&u);
            }
            None
        }
    }
}

fn surd_quad_roots(a: &QuadSurd, b: &QuadSurd, c: &QuadSurd) -> Option<Vec<QuadSurd>> {
    let four_ac = QuadSurd::from_rat(&Rat::from_i64(4))
        .checked_mul(a)
        .ok()?
        .checked_mul(c)
        .ok()?;
    let disc = b.checked_mul(b).ok()?.checked_sub(&four_ac).ok()?;
    if disc.sign_real().ok()? == Ordering::Less {
        return Some(Vec::new());
    }
    let two_a = QuadSurd::from_rat(&Rat::from_i64(2)).checked_mul(a).ok()?;
    let neg_b = b
        .checked_mul(&QuadSurd::from_rat(&Rat::from_i64(-1)))
        .ok()?;
    let mid = neg_b.checked_div(&two_a).ok()?;
    if disc.is_zero() {
        return Some(vec![mid]);
    }
    let delta = surd_sqrt(&disc)?.checked_div(&two_a).ok()?;
    sort_dedup_surds(vec![
        mid.checked_sub(&delta).ok()?,
        mid.checked_add(&delta).ok()?,
    ])
}

fn surd_sqrt(v: &QuadSurd) -> Option<QuadSurd> {
    if v.b().is_zero() {
        return QuadSurd::from_sqrt_rat(v.a()).ok();
    }
    let norm = v
        .a()
        .checked_mul(v.a())
        .ok()?
        .checked_sub(
            &v.b()
                .checked_mul(v.b())
                .ok()?
                .checked_mul(&Rat::from_int(v.d().clone()))
                .ok()?,
        )
        .ok()?;
    let n_rt = norm.checked_exact_sqrt().ok()??;
    let two = Rat::from_i64(2);
    let u = v
        .a()
        .checked_add(&n_rt)
        .ok()?
        .checked_div(&two)
        .ok()?
        .checked_exact_sqrt()
        .ok()??;
    if u.is_zero() {
        return None;
    }
    let w = v.b().checked_div(&u.checked_mul(&two).ok()?).ok()?;
    QuadSurd::new(u, w, v.d().clone()).ok()
}

/// Raises a `QuadSurd` to an integer power `k`.
pub(super) fn surd_pow_i32(v: &QuadSurd, k: i32) -> Option<QuadSurd> {
    if k == 0 {
        return Some(QuadSurd::from_rat(&Rat::one()));
    }
    let p = v.checked_pow(k.unsigned_abs()).ok()?;
    if k > 0 {
        Some(p)
    } else {
        QuadSurd::from_rat(&Rat::one()).checked_div(&p).ok()
    }
}

/// Builds `P(x) - bk * Q(x)` (or `P(x) - bk` when `q` is `None`) over `QuadSurd`.
pub(super) fn build_surd_diff(
    p: &[QuadSurd],
    q: Option<&[QuadSurd]>,
    bk: &QuadSurd,
) -> Option<Vec<QuadSurd>> {
    let len = p.len().max(q.map_or(1, |s| s.len()));
    let mut out = vec![QuadSurd::from_rat(&Rat::zero()); len];
    for (i, v) in p.iter().enumerate() {
        out[i] = v.clone();
    }
    if let Some(qs) = q {
        for (i, v) in qs.iter().enumerate() {
            out[i] = out[i].checked_sub(&v.checked_mul(bk).ok()?).ok()?;
        }
    } else {
        out[0] = out[0].checked_sub(bk).ok()?;
    }
    while out.last().is_some_and(QuadSurd::is_zero) {
        out.pop();
    }
    Some(out)
}

/// Builds cleared-denominator polynomial coefficients of `P(x,a) - (bn/bd)^exp_k * Q(x,a)`.
pub(super) fn build_log_diff_coeffs(
    bn: &UniPoly,
    bd: &UniPoly,
    exp_k: i32,
    p: &[UniPoly],
    q: Option<&[UniPoly]>,
) -> Option<Vec<UniPoly>> {
    let k = exp_k.unsigned_abs();
    let (num_p, den_p) = if exp_k >= 0 {
        (uni_pow(bn, k)?, uni_pow(bd, k)?)
    } else {
        (uni_pow(bd, k)?, uni_pow(bn, k)?)
    };
    let len = p.len().max(q.map_or(1, |s| s.len()));
    let mut out = Vec::with_capacity(len);
    for i in 0..len {
        let pi = p.get(i).cloned().unwrap_or_else(UniPoly::zero);
        let term1 = pi.checked_mul(&den_p).ok()?;
        let term2 = match q {
            Some(qs) => qs
                .get(i)
                .cloned()
                .unwrap_or_else(UniPoly::zero)
                .checked_mul(&num_p)
                .ok()?,
            None if i == 0 => num_p.clone(),
            None => UniPoly::zero(),
        };
        out.push(term1.checked_sub(&term2).ok()?);
    }
    Some(out)
}

fn uni_pow(p: &UniPoly, mut k: u32) -> Option<UniPoly> {
    let mut acc = UniPoly::one();
    let mut base = p.clone();
    while k > 0 {
        if k % 2 == 1 {
            acc = acc.checked_mul(&base).ok()?;
        }
        k /= 2;
        if k > 0 {
            base = base.checked_mul(&base).ok()?;
        }
    }
    Some(acc)
}

/// Returns discriminant/critical polynomials in `param` for degree `<= 3` or biquadratic degree 4.
pub(super) fn poly_disc_polys(c: &[UniPoly]) -> Option<Vec<UniPoly>> {
    match c.len() {
        0..=2 => Some(Vec::new()),
        3 => {
            let four_ac = c[2]
                .checked_mul(&c[0])
                .ok()?
                .checked_scale(&Rat::from_i64(4))
                .ok()?;
            Some(vec![
                c[1].checked_mul(&c[1]).ok()?.checked_sub(&four_ac).ok()?,
            ])
        }
        4 => Some(vec![cubic_disc(&c[3], &c[2], &c[1], &c[0])?]),
        5 if c[1].is_zero() && c[3].is_zero() => {
            let four_ac = c[4]
                .checked_mul(&c[0])
                .ok()?
                .checked_scale(&Rat::from_i64(4))
                .ok()?;
            let d = c[2].checked_mul(&c[2]).ok()?.checked_sub(&four_ac).ok()?;
            Some(vec![c[4].clone(), c[0].clone(), d])
        }
        _ => None,
    }
}

fn cubic_disc(a: &UniPoly, b: &UniPoly, c1: &UniPoly, d: &UniPoly) -> Option<UniPoly> {
    let t1 = a
        .checked_mul(b)
        .ok()?
        .checked_mul(c1)
        .ok()?
        .checked_mul(d)
        .ok()?
        .checked_scale(&Rat::from_i64(18))
        .ok()?;
    let t2 = uni_pow(b, 3)?
        .checked_mul(d)
        .ok()?
        .checked_scale(&Rat::from_i64(4))
        .ok()?;
    let t3 = b
        .checked_mul(b)
        .ok()?
        .checked_mul(&c1.checked_mul(c1).ok()?)
        .ok()?;
    let t4 = a
        .checked_mul(&uni_pow(c1, 3)?)
        .ok()?
        .checked_scale(&Rat::from_i64(4))
        .ok()?;
    let t5 = a
        .checked_mul(a)
        .ok()?
        .checked_mul(&d.checked_mul(d).ok()?)
        .ok()?
        .checked_scale(&Rat::from_i64(27))
        .ok()?;
    t1.checked_sub(&t2)
        .ok()?
        .checked_add(&t3)
        .ok()?
        .checked_sub(&t4)
        .ok()?
        .checked_sub(&t5)
        .ok()
}

/// Resultant of two polynomials of degree `<= 2` in `x` over `Q[param]`.
pub(super) fn resultant_deg2(p: &[UniPoly], q: &[UniPoly]) -> Option<UniPoly> {
    let get = |s: &[UniPoly], i: usize| s.get(i).cloned().unwrap_or_else(UniPoly::zero);
    let (p0, p1, p2) = (get(p, 0), get(p, 1), get(p, 2));
    let (q0, q1, q2) = (get(q, 0), get(q, 1), get(q, 2));
    let a = p2
        .checked_mul(&q0)
        .ok()?
        .checked_sub(&p0.checked_mul(&q2).ok()?)
        .ok()?;
    let b = p2
        .checked_mul(&q1)
        .ok()?
        .checked_sub(&p1.checked_mul(&q2).ok()?)
        .ok()?;
    let c = p1
        .checked_mul(&q0)
        .ok()?
        .checked_sub(&p0.checked_mul(&q1).ok()?)
        .ok()?;
    a.checked_mul(&a)
        .ok()?
        .checked_sub(&b.checked_mul(&c).ok()?)
        .ok()
}

/// Computes the rational norm `Re(f(t))^2 - d*Im(f(t))^2` in `Q[param]` at `t = a + b*sqrt(d)`.
pub(super) fn eval_bipoly_at_surd_norm(coeffs: &[UniPoly], t: &QuadSurd) -> Option<UniPoly> {
    let (mut re, mut im) = (UniPoly::zero(), UniPoly::zero());
    let (mut p_re, mut p_im) = (Rat::one(), Rat::zero());
    let d_rat = Rat::from_int(t.d().clone());
    for c in coeffs {
        re = re.checked_add(&c.checked_scale(&p_re).ok()?).ok()?;
        im = im.checked_add(&c.checked_scale(&p_im).ok()?).ok()?;
        let next_re = p_re
            .checked_mul(t.a())
            .ok()?
            .checked_add(&p_im.checked_mul(t.b()).ok()?.checked_mul(&d_rat).ok()?)
            .ok()?;
        let next_im = p_re
            .checked_mul(t.b())
            .ok()?
            .checked_add(&p_im.checked_mul(t.a()).ok()?)
            .ok()?;
        p_re = next_re;
        p_im = next_im;
    }
    if im.is_zero() {
        return Some(re);
    }
    let im_sq = im.checked_mul(&im).ok()?.checked_scale(&d_rat).ok()?;
    re.checked_mul(&re).ok()?.checked_sub(&im_sq).ok()
}

pub(super) fn pieces_contain(pieces: &[TIv], v: &QuadSurd) -> Option<bool> {
    for iv in pieces {
        if tiv_contains(iv, v)? {
            return Some(true);
        }
    }
    Some(false)
}

pub(super) fn tiv_contains(iv: &TIv, v: &QuadSurd) -> Option<bool> {
    if let Some((lo, inc)) = &iv.lo {
        let ord = v.cmp_real(lo).ok()?;
        if ord == Ordering::Less || (ord == Ordering::Equal && !inc) {
            return Some(false);
        }
    }
    if let Some((hi, inc)) = &iv.hi {
        let ord = v.cmp_real(hi).ok()?;
        if ord == Ordering::Greater || (ord == Ordering::Equal && !inc) {
            return Some(false);
        }
    }
    Some(true)
}

pub(super) fn piece_nonempty(iv: &TIv) -> bool {
    match (&iv.lo, &iv.hi) {
        (Some((a, ai)), Some((b, bi))) => match a.cmp_real(b).ok() {
            Some(Ordering::Less) => true,
            Some(Ordering::Equal) => *ai && *bi,
            _ => false,
        },
        _ => true,
    }
}

pub(super) fn push_poly(out: &mut Vec<UniPoly>, p: &UniPoly) {
    if p.degree().is_some_and(|d| d >= 1)
        && let Ok(m) = p.monic()
        && !out.contains(&m)
    {
        out.push(m);
    }
}
