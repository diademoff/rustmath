//! Independent TCB `QuadSurd` root-finding, discriminants, resultants, and interval helpers.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use super::super::interval_roots;
use super::query_cert::VDomRange;
use super::query_eval::VTIv;
use super::util::certified_roots_tcb;

pub(super) fn eval_vec_tcb(cs: &[UniPoly], p: &QuadSurd) -> Option<Vec<QuadSurd>> {
    let mut out: Vec<QuadSurd> = cs
        .iter()
        .map(|c| c.eval_surd(p).ok())
        .collect::<Option<_>>()?;
    while out.last().is_some_and(QuadSurd::is_zero) {
        out.pop();
    }
    Some(out)
}

pub(super) fn eval_spoly_tcb(cs: &[QuadSurd], t: &QuadSurd) -> Option<QuadSurd> {
    let mut acc = QuadSurd::from_rat(&Rat::zero());
    for c in cs.iter().rev() {
        acc = acc.checked_mul(t).ok()?.checked_add(c).ok()?;
    }
    Some(acc)
}

pub(super) fn surd_roots_tcb(cs: &[QuadSurd]) -> Option<Vec<QuadSurd>> {
    match cs.len().saturating_sub(1) {
        0 => Some(Vec::new()),
        1 => Some(vec![
            cs[0]
                .checked_mul(&QuadSurd::from_rat(&Rat::from_i64(-1)))
                .ok()?
                .checked_div(&cs[1])
                .ok()?,
        ]),
        2 => surd_quad_roots_tcb(&cs[2], &cs[1], &cs[0]),
        4 if cs[1].is_zero() && cs[3].is_zero() => {
            let u_roots = surd_quad_roots_tcb(&cs[4], &cs[2], &cs[0])?;
            let mut out = Vec::new();
            let neg1 = QuadSurd::from_rat(&Rat::from_i64(-1));
            for u in u_roots {
                match u.sign_real().ok()? {
                    Ordering::Less => {}
                    Ordering::Equal => out.push(QuadSurd::from_rat(&Rat::zero())),
                    Ordering::Greater => {
                        let r = surd_sqrt_tcb(&u)?;
                        out.push(r.checked_mul(&neg1).ok()?);
                        out.push(r);
                    }
                }
            }
            interval_roots::sorted_critical(out)
        }
        _ => {
            if cs.iter().all(|c| c.b().is_zero()) {
                certified_roots_tcb(
                    &UniPoly::from_coeffs(cs.iter().map(|c| c.a().clone()).collect()).ok()?,
                )
            } else {
                None
            }
        }
    }
}

fn surd_quad_roots_tcb(a: &QuadSurd, b: &QuadSurd, c: &QuadSurd) -> Option<Vec<QuadSurd>> {
    let d = b
        .checked_mul(b)
        .ok()?
        .checked_sub(
            &QuadSurd::from_rat(&Rat::from_i64(4))
                .checked_mul(a)
                .ok()?
                .checked_mul(c)
                .ok()?,
        )
        .ok()?;
    if d.sign_real().ok()? == Ordering::Less {
        return Some(Vec::new());
    }
    let ta = QuadSurd::from_rat(&Rat::from_i64(2)).checked_mul(a).ok()?;
    let mid = b
        .checked_mul(&QuadSurd::from_rat(&Rat::from_i64(-1)))
        .ok()?
        .checked_div(&ta)
        .ok()?;
    if d.is_zero() {
        return Some(vec![mid]);
    }
    let sd = surd_sqrt_tcb(&d)?.checked_div(&ta).ok()?;
    interval_roots::sorted_critical(vec![mid.checked_sub(&sd).ok()?, mid.checked_add(&sd).ok()?])
}

fn surd_sqrt_tcb(v: &QuadSurd) -> Option<QuadSurd> {
    if v.b().is_zero() {
        return QuadSurd::from_sqrt_rat(v.a()).ok();
    }
    let n = v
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
        .ok()?
        .checked_exact_sqrt()
        .ok()??;
    let two = Rat::from_i64(2);
    let u = v
        .a()
        .checked_add(&n)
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

pub(super) fn spow_i32(v: &QuadSurd, k: i32) -> Option<QuadSurd> {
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

pub(super) fn sdiff_tcb(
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

pub(super) fn log_diff_polys_tcb(
    bn: &UniPoly,
    bd: &UniPoly,
    ek: i32,
    p: &[UniPoly],
    q: Option<&[UniPoly]>,
) -> Option<Vec<UniPoly>> {
    let k = ek.unsigned_abs();
    let (np, dp) = if ek >= 0 {
        (upow_tcb(bn, k)?, upow_tcb(bd, k)?)
    } else {
        (upow_tcb(bd, k)?, upow_tcb(bn, k)?)
    };
    let len = p.len().max(q.map_or(1, |s| s.len()));
    (0..len)
        .map(|i| {
            let t1 = p
                .get(i)
                .cloned()
                .unwrap_or_else(UniPoly::zero)
                .checked_mul(&dp)
                .ok()?;
            let t2 = match q {
                Some(qs) => qs
                    .get(i)
                    .cloned()
                    .unwrap_or_else(UniPoly::zero)
                    .checked_mul(&np)
                    .ok()?,
                None if i == 0 => np.clone(),
                None => UniPoly::zero(),
            };
            t1.checked_sub(&t2).ok()
        })
        .collect()
}

fn upow_tcb(p: &UniPoly, mut k: u32) -> Option<UniPoly> {
    let (mut acc, mut b) = (UniPoly::one(), p.clone());
    while k > 0 {
        if k % 2 == 1 {
            acc = acc.checked_mul(&b).ok()?;
        }
        k /= 2;
        if k > 0 {
            b = b.checked_mul(&b).ok()?;
        }
    }
    Some(acc)
}

pub(super) fn disc_polys_tcb(c: &[UniPoly]) -> Option<Vec<UniPoly>> {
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
        4 => Some(vec![cubic_disc_tcb(&c[3], &c[2], &c[1], &c[0])?]),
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

fn cubic_disc_tcb(a: &UniPoly, b: &UniPoly, c1: &UniPoly, d: &UniPoly) -> Option<UniPoly> {
    let t1 = a
        .checked_mul(b)
        .ok()?
        .checked_mul(c1)
        .ok()?
        .checked_mul(d)
        .ok()?
        .checked_scale(&Rat::from_i64(18))
        .ok()?;
    let t2 = upow_tcb(b, 3)?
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
        .checked_mul(&upow_tcb(c1, 3)?)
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

pub(super) fn res_deg2_tcb(p: &[UniPoly], q: &[UniPoly]) -> Option<UniPoly> {
    let g = |s: &[UniPoly], i: usize| s.get(i).cloned().unwrap_or_else(UniPoly::zero);
    let (p0, p1, p2, q0, q1, q2) = (g(p, 0), g(p, 1), g(p, 2), g(q, 0), g(q, 1), g(q, 2));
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

pub(super) fn eval_norm_tcb(cs: &[UniPoly], t: &QuadSurd) -> Option<UniPoly> {
    let (mut re, mut im, mut pr, mut pi) =
        (UniPoly::zero(), UniPoly::zero(), Rat::one(), Rat::zero());
    let dr = Rat::from_int(t.d().clone());
    for c in cs {
        re = re.checked_add(&c.checked_scale(&pr).ok()?).ok()?;
        im = im.checked_add(&c.checked_scale(&pi).ok()?).ok()?;
        let nr = pr
            .checked_mul(t.a())
            .ok()?
            .checked_add(&pi.checked_mul(t.b()).ok()?.checked_mul(&dr).ok()?)
            .ok()?;
        let ni = pr
            .checked_mul(t.b())
            .ok()?
            .checked_add(&pi.checked_mul(t.a()).ok()?)
            .ok()?;
        pr = nr;
        pi = ni;
    }
    if im.is_zero() {
        return Some(re);
    }
    re.checked_mul(&re)
        .ok()?
        .checked_sub(&im.checked_mul(&im).ok()?.checked_scale(&dr).ok()?)
        .ok()
}

pub(super) fn collect_one_poly_crit(
    cs: &[UniPoly],
    dom: &VDomRange,
    out: &mut Vec<UniPoly>,
) -> Option<()> {
    for c in cs.iter().rev().take(2) {
        push_monic(out, c);
    }
    for d in disc_polys_tcb(cs)? {
        push_monic(out, &d);
    }
    if let Some((l, _)) = &dom.lo {
        push_monic(out, &eval_norm_tcb(cs, &QuadSurd::from_rat(l))?);
    }
    if let Some((h, _)) = &dom.hi {
        push_monic(out, &eval_norm_tcb(cs, &QuadSurd::from_rat(h))?);
    }
    Some(())
}

pub(super) fn vtiv_has(iv: &VTIv, v: &QuadSurd) -> Option<bool> {
    if let Some((l, i)) = &iv.lo {
        let o = interval_roots::compare_surds(v, l)?;
        if o == Ordering::Less || (o == Ordering::Equal && !i) {
            return Some(false);
        }
    }
    if let Some((h, i)) = &iv.hi {
        let o = interval_roots::compare_surds(v, h)?;
        if o == Ordering::Greater || (o == Ordering::Equal && !i) {
            return Some(false);
        }
    }
    Some(true)
}

pub(super) fn vtiv_nonempty(iv: &VTIv) -> bool {
    match (&iv.lo, &iv.hi) {
        (Some((a, ai)), Some((b, bi))) => {
            matches!(interval_roots::compare_surds(a, b), Some(Ordering::Less))
                || (interval_roots::compare_surds(a, b) == Some(Ordering::Equal) && *ai && *bi)
        }
        _ => true,
    }
}

pub(super) fn push_monic(out: &mut Vec<UniPoly>, p: &UniPoly) {
    if p.degree().is_some_and(|d| d >= 1)
        && let Ok(m) = p.monic()
        && !out.contains(&m)
    {
        out.push(m);
    }
}
