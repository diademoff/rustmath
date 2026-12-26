//! Certified root extraction, surd cell sampling, and Sturm utilities for `v43_param_ext`.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::canon::surd::QuadSurd;
use crate::num::{Int, Rat};
use crate::poly::unipoly::UniPoly;
use crate::verify::sturm_real_root_count;

/// Extracts ALL distinct real roots of `poly` as `QuadSurd`s, certified via Sturm.
pub(super) fn certified_uni_roots(poly: &UniPoly) -> Option<Vec<QuadSurd>> {
    if poly.is_zero() {
        return Some(Vec::new());
    }
    let expected = sturm_real_root_count(poly).ok()?;
    if expected == 0 {
        return Some(Vec::new());
    }
    let sorted = extract_known_roots(poly)?;
    (sorted.len() == expected).then_some(sorted)
}

/// Extracts rational and quadratic/biquadratic real roots even when irreducible higher factors remain.
pub(super) fn extract_known_roots(poly: &UniPoly) -> Option<Vec<QuadSurd>> {
    if poly.is_zero() {
        return Some(Vec::new());
    }
    let mut rem = poly.monic().ok()?;
    let mut roots = Vec::new();
    while rem.degree().is_some_and(|d| d >= 1) && rem.coeff(0).is_zero() {
        roots.push(QuadSurd::from_rat(&Rat::zero()));
        let x_poly = UniPoly::from_coeffs(vec![Rat::zero(), Rat::one()]).ok()?;
        rem = rem.checked_div_rem(&x_poly).ok()?.0;
    }
    extract_rat_roots(&mut rem, &mut roots)?;
    extract_quad_or_biquad_roots(&mut rem, &mut roots)?;
    sort_surds(roots)
}

fn extract_rat_roots(rem: &mut UniPoly, out: &mut Vec<QuadSurd>) -> Option<()> {
    for _ in 0..12 {
        if rem.degree().is_none_or(|d| d == 0) {
            break;
        }
        let Some(r) = find_one_rat_root(rem) else {
            break;
        };
        out.push(QuadSurd::from_rat(&r));
        let lin = UniPoly::from_coeffs(vec![r.neg_val(), Rat::one()]).ok()?;
        while rem.degree().is_some_and(|d| d >= 1) && rem.eval_rat(&r).ok()?.is_zero() {
            *rem = rem.checked_div_rem(&lin).ok()?.0;
        }
    }
    Some(())
}

fn find_one_rat_root(p: &UniPoly) -> Option<Rat> {
    let (_, ints) = p.primitive_int_coeffs().ok()?;
    let c0 = ints.first()?.abs().to_i64()?;
    let cn = ints.last()?.abs().to_i64()?;
    if c0 == 0 {
        return Some(Rat::zero());
    }
    let num_divs = small_divisors(c0)?;
    let den_divs = small_divisors(cn)?;
    for &n in &num_divs {
        for &d in &den_divs {
            for sign in [1_i64, -1] {
                let cand = Rat::new(Int::from_i64(sign * n), Int::from_i64(d)).ok()?;
                if p.eval_rat(&cand).ok()?.is_zero() {
                    return Some(cand);
                }
            }
        }
    }
    None
}

fn small_divisors(n: i64) -> Option<Vec<i64>> {
    if n <= 0 || n > 100_000 {
        return None;
    }
    let mut out = Vec::new();
    let mut d = 1_i64;
    while d * d <= n {
        if n % d == 0 {
            out.push(d);
            if d * d != n {
                out.push(n / d);
            }
            if out.len() > 64 {
                return None;
            }
        }
        d += 1;
    }
    Some(out)
}

fn extract_quad_or_biquad_roots(rem: &mut UniPoly, out: &mut Vec<QuadSurd>) -> Option<()> {
    match rem.degree() {
        None | Some(0) => Some(()),
        Some(1) => {
            let r = rem.coeff(0).neg_val().checked_div(&rem.coeff(1)).ok()?;
            out.push(QuadSurd::from_rat(&r));
            *rem = UniPoly::one();
            Some(())
        }
        Some(2) => {
            let (a, b, c) = (rem.coeff(2), rem.coeff(1), rem.coeff(0));
            let disc = b
                .checked_mul(&b)
                .ok()?
                .checked_sub(
                    &Rat::from_i64(4)
                        .checked_mul(&a)
                        .ok()?
                        .checked_mul(&c)
                        .ok()?,
                )
                .ok()?;
            if !disc.is_negative() {
                let sd = QuadSurd::from_sqrt_rat(&disc).ok()?;
                let two_a = QuadSurd::from_rat(&a.checked_mul(&Rat::from_i64(2)).ok()?);
                let nb = QuadSurd::from_rat(&b.neg_val());
                out.push(nb.checked_sub(&sd).ok()?.checked_div(&two_a).ok()?);
                out.push(nb.checked_add(&sd).ok()?.checked_div(&two_a).ok()?);
            }
            *rem = UniPoly::one();
            Some(())
        }
        Some(4) if rem.coeff(1).is_zero() && rem.coeff(3).is_zero() => {
            let q = UniPoly::from_coeffs(vec![rem.coeff(0), rem.coeff(2), rem.coeff(4)]).ok()?;
            for y in certified_uni_roots(&q)? {
                if y.b().is_zero() && !y.a().is_negative() {
                    let s = QuadSurd::from_sqrt_rat(y.a()).ok()?;
                    out.push(QuadSurd::from_rat(&Rat::zero()).checked_sub(&s).ok()?);
                    out.push(s);
                }
            }
            *rem = UniPoly::one();
            Some(())
        }
        _ => Some(()),
    }
}

pub(super) fn sort_surds(mut vals: Vec<QuadSurd>) -> Option<Vec<QuadSurd>> {
    for i in 1..vals.len() {
        let mut j = i;
        while j > 0 {
            if vals[j - 1].cmp_real(&vals[j]).ok()? != Ordering::Greater {
                break;
            }
            vals.swap(j - 1, j);
            j -= 1;
        }
    }
    let mut deduped = Vec::with_capacity(vals.len());
    for v in vals {
        let same = deduped
            .last()
            .is_some_and(|prev: &QuadSurd| prev.cmp_real(&v).ok() == Some(Ordering::Equal));
        if !same {
            deduped.push(v);
        }
    }
    Some(deduped)
}

/// Picks exact rational probe points in every open cell determined by sorted `crit`.
pub(super) fn surd_cell_samples(crit: &[QuadSurd]) -> Option<Vec<QuadSurd>> {
    if crit.is_empty() {
        return Some(vec![QuadSurd::from_rat(&Rat::zero())]);
    }
    let mut out = Vec::with_capacity(crit.len() + 1);
    out.push(QuadSurd::from_rat(&Rat::from_int(
        floor_surd(&crit[0])?.checked_sub(&Int::one()).ok()?,
    )));
    for pair in crit.windows(2) {
        out.push(between_rat(&pair[0], &pair[1])?);
    }
    let last = crit.last()?;
    out.push(QuadSurd::from_rat(&Rat::from_int(
        floor_surd(last)?.checked_add(&Int::from_i64(2)).ok()?,
    )));
    Some(out)
}

/// Always returns a pure rational `QuadSurd` strictly between `lo` and `hi`.
pub(super) fn between_rat(lo: &QuadSurd, hi: &QuadSurd) -> Option<QuadSurd> {
    if lo.b().is_zero() && hi.b().is_zero() {
        let mid = lo
            .a()
            .checked_add(hi.a())
            .ok()?
            .checked_div(&Rat::from_i64(2))
            .ok()?;
        return Some(QuadSurd::from_rat(&mid));
    }
    let mut a = Rat::from_int(floor_surd(lo)?);
    let mut b = Rat::from_int(floor_surd(hi)?.checked_add(&Int::one()).ok()?);
    let two = Rat::from_i64(2);
    for _ in 0..80 {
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

pub(super) fn floor_surd(v: &QuadSurd) -> Option<Int> {
    let base = v.a().numer().checked_div_euclid(&v.a().denom()).ok()?;
    if v.b().is_zero() {
        return Some(base);
    }
    let two = Int::from_i64(2);
    let (mut lo, mut hi) = (
        base.checked_sub(&Int::one()).ok()?,
        base.checked_add(&Int::one()).ok()?,
    );
    let mut step = Int::one();
    for _ in 0..48 {
        if QuadSurd::from_rat(&Rat::from_int(lo.clone()))
            .cmp_real(v)
            .ok()?
            != Ordering::Greater
        {
            break;
        }
        lo = lo.checked_sub(&step).ok()?;
        step = step.checked_mul(&two).ok()?;
    }
    step = Int::one();
    for _ in 0..48 {
        if QuadSurd::from_rat(&Rat::from_int(hi.clone()))
            .cmp_real(v)
            .ok()?
            == Ordering::Greater
        {
            break;
        }
        hi = hi.checked_add(&step).ok()?;
        step = step.checked_mul(&two).ok()?;
    }
    while lo.checked_add(&Int::one()).ok()? < hi {
        let mid = lo.checked_add(&hi).ok()?.checked_div_euclid(&two).ok()?;
        if QuadSurd::from_rat(&Rat::from_int(mid.clone()))
            .cmp_real(v)
            .ok()?
            != Ordering::Greater
        {
            lo = mid;
        } else {
            hi = mid;
        }
    }
    Some(lo)
}

/// Counts distinct real roots of `poly` in the open interval `(lo, hi)` via Sturm.
pub(super) fn sturm_roots_in_open(poly: &UniPoly, lo: &Rat, hi: &Rat) -> Option<usize> {
    if poly.is_zero() || lo >= hi {
        return Some(0);
    }
    let mut sf = sqfree_part(poly)?;
    for ep in [lo, hi] {
        if sf.degree().is_some_and(|d| d >= 1) && sf.eval_rat(ep).ok()?.is_zero() {
            let lin = UniPoly::from_coeffs(vec![ep.neg_val(), Rat::one()]).ok()?;
            sf = sf.checked_div_rem(&lin).ok()?.0;
        }
    }
    let chain = build_sturm_chain(&sf)?;
    let v_lo = sign_variations(&chain, lo)?;
    let v_hi = sign_variations(&chain, hi)?;
    Some(v_lo.saturating_sub(v_hi))
}

/// Returns `true` iff two polynomials have the exact same real root set in `R`.
pub(super) fn polys_same_real_roots(p: &UniPoly, q: &UniPoly) -> Option<bool> {
    if p.is_zero() || q.is_zero() {
        return Some(p.is_zero() && q.is_zero());
    }
    let rp = sqfree_part(p)?;
    let rq = sqfree_part(q)?;
    let g = rp.checked_gcd(&rq).ok()?;
    let dp = rp.checked_div_rem(&g).ok()?.0;
    let dq = rq.checked_div_rem(&g).ok()?.0;
    Some(sturm_real_root_count(&dp).ok()? == 0 && sturm_real_root_count(&dq).ok()? == 0)
}

fn sqfree_part(p: &UniPoly) -> Option<UniPoly> {
    if p.is_zero() {
        return Some(UniPoly::zero());
    }
    let dp = p.derivative().ok()?;
    let g = p.checked_gcd(&dp).ok()?;
    if g.is_zero() {
        return Some(p.clone());
    }
    Some(p.checked_div_rem(&g).ok()?.0)
}

fn build_sturm_chain(sf: &UniPoly) -> Option<Vec<UniPoly>> {
    if sf.is_zero() || sf.degree() == Some(0) {
        return Some(vec![sf.clone()]);
    }
    let mut chain = vec![sf.clone(), sf.derivative().ok()?];
    for _ in 0..32 {
        let len = chain.len();
        if chain[len - 1].degree().is_none_or(|d| d == 0) {
            break;
        }
        let (_, rem) = chain[len - 2].checked_div_rem(&chain[len - 1]).ok()?;
        if rem.is_zero() {
            break;
        }
        chain.push(rem.checked_scale(&Rat::from_i64(-1)).ok()?);
    }
    Some(chain)
}

fn sign_variations(chain: &[UniPoly], x: &Rat) -> Option<usize> {
    let mut prev = Ordering::Equal;
    let mut count = 0usize;
    for p in chain {
        let ord = p.eval_rat(x).ok()?.cmp(&Rat::zero());
        if ord == Ordering::Equal {
            continue;
        }
        if prev != Ordering::Equal && prev != ord {
            count += 1;
        }
        prev = ord;
    }
    Some(count)
}
