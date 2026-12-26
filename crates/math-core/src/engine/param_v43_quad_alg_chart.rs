//! Degree-`<= 2` quadratic root extraction and factored rational sign-chart
//! `RealSet` builder over `RadicalNum`.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::RelOp;
use crate::canon::surd::QuadSurd;
use crate::num::Rat;

use super::alg::{cmp_radical, rel_holds, sign_poly_at_rad};
use super::ir::{RBound, RadicalNum, RealIv, RealSet};

/// Real roots (sorted ascending) of a degree `<= 2` polynomial with `QuadSurd` coeffs.
pub(super) fn quad_roots_surd(coeffs: &[QuadSurd]) -> Option<Vec<RadicalNum>> {
    match coeffs.len().checked_sub(1) {
        None | Some(0) => Some(Vec::new()),
        Some(1) => {
            let neg = QuadSurd::from_rat(&Rat::from_i64(-1));
            let r = coeffs[0]
                .checked_mul(&neg)
                .ok()?
                .checked_div(&coeffs[1])
                .ok()?;
            Some(vec![RadicalNum::from_surd(r)])
        }
        Some(2) => quad_roots_deg2(&coeffs[2], &coeffs[1], &coeffs[0]),
        _ => None,
    }
}

fn quad_roots_deg2(a: &QuadSurd, b: &QuadSurd, c: &QuadSurd) -> Option<Vec<RadicalNum>> {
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
    let neg_one = QuadSurd::from_rat(&Rat::from_i64(-1));
    let base = b.checked_mul(&neg_one).ok()?.checked_div(&two_a).ok()?;
    if ds == Ordering::Equal {
        return Some(vec![RadicalNum::from_surd(base)]);
    }
    let inv_2a = QuadSurd::from_rat(&Rat::one()).checked_div(&two_a).ok()?;
    let step = if inv_2a.sign_real().ok()? == Ordering::Less {
        inv_2a.checked_mul(&neg_one).ok()?
    } else {
        inv_2a
    };
    let neg_step = step.checked_mul(&neg_one).ok()?;
    Some(vec![
        RadicalNum::new(base.clone(), neg_step, disc.clone())?,
        RadicalNum::new(base, step, disc)?,
    ])
}

/// Exact sign-chart `RealSet` for `prod(num_i^e_i) / prod(den_j^f_j) op 0`, each `deg <= 2`.
pub(super) fn factored_rat_set(
    op: RelOp,
    nums: &[(Vec<QuadSurd>, u32)],
    dens: &[(Vec<QuadSurd>, u32)],
) -> Option<RealSet> {
    if dens.iter().any(|(d, e)| *e > 0 && d.is_empty()) {
        return Some(RealSet::empty());
    }
    let mut crit: Vec<RadicalNum> = Vec::new();
    for (p, e) in nums.iter().chain(dens.iter()) {
        if *e > 0 {
            crit.extend(quad_roots_surd(p)?);
        }
    }
    sort_dedup_radicals(&mut crit)?;
    let samples = radical_cell_samples(&crit)?;
    let mut raw = Vec::new();
    for (idx, sample) in samples.iter().enumerate() {
        if let Some(sign) = eval_factored_sign(nums, dens, sample)?
            && rel_holds(op, sign)
        {
            raw.push(open_cell_iv(&crit, idx));
        }
    }
    for pt in &crit {
        if let Some(sign) = eval_factored_sign(nums, dens, pt)?
            && rel_holds(op, sign)
        {
            raw.push(point_iv(pt));
        }
    }
    RealSet::from_raw(raw)
}

fn open_cell_iv(crit: &[RadicalNum], idx: usize) -> RealIv {
    let lo = if idx == 0 {
        RBound::NegInf
    } else {
        RBound::Finite {
            val: crit[idx - 1].clone(),
            incl: false,
        }
    };
    let hi = if idx == crit.len() {
        RBound::PosInf
    } else {
        RBound::Finite {
            val: crit[idx].clone(),
            incl: false,
        }
    };
    RealIv { lo, hi }
}

fn point_iv(pt: &RadicalNum) -> RealIv {
    RealIv {
        lo: RBound::Finite {
            val: pt.clone(),
            incl: true,
        },
        hi: RBound::Finite {
            val: pt.clone(),
            incl: true,
        },
    }
}

/// Evaluates sign of `prod(num^e) / prod(den^f)` at `x`; `Some(None)` if any denominator vanishes.
pub(super) fn eval_factored_sign(
    nums: &[(Vec<QuadSurd>, u32)],
    dens: &[(Vec<QuadSurd>, u32)],
    x: &RadicalNum,
) -> Option<Option<Ordering>> {
    let mut neg = false;
    for (d, e) in dens {
        if *e == 0 {
            continue;
        }
        let s = sign_poly_at_rad(d, x)?;
        if s == Ordering::Equal {
            return Some(None);
        }
        if s == Ordering::Less && *e % 2 == 1 {
            neg = !neg;
        }
    }
    for (n, e) in nums {
        if *e == 0 {
            continue;
        }
        let s = sign_poly_at_rad(n, x)?;
        if s == Ordering::Equal {
            return Some(Some(Ordering::Equal));
        }
        if s == Ordering::Less && *e % 2 == 1 {
            neg = !neg;
        }
    }
    Some(Some(if neg {
        Ordering::Less
    } else {
        Ordering::Greater
    }))
}

/// Sorts and deduplicates `RadicalNum` values in ascending real order.
pub(super) fn sort_dedup_radicals(vals: &mut Vec<RadicalNum>) -> Option<()> {
    for i in 1..vals.len() {
        let mut j = i;
        while j > 0 && cmp_radical(&vals[j - 1], &vals[j])? == Ordering::Greater {
            vals.swap(j - 1, j);
            j -= 1;
        }
    }
    let mut uniq: Vec<RadicalNum> = Vec::with_capacity(vals.len());
    for v in vals.drain(..) {
        if uniq
            .last()
            .is_none_or(|prev| cmp_radical(prev, &v) != Some(Ordering::Equal))
        {
            uniq.push(v);
        }
    }
    *vals = uniq;
    Some(())
}

/// Exact rational cell sample points around sorted `RadicalNum` critical points.
pub(super) fn radical_cell_samples(crit: &[RadicalNum]) -> Option<Vec<RadicalNum>> {
    let Some(first) = crit.first() else {
        return Some(vec![RadicalNum::from_rat(&Rat::zero())]);
    };
    let last = crit.last().unwrap_or(first);
    let mut out = Vec::with_capacity(crit.len() + 1);
    let mut lo = Rat::from_i64(-1);
    while cmp_radical(&RadicalNum::from_rat(&lo), first)? != Ordering::Less {
        lo = lo.checked_mul(&Rat::from_i64(2)).ok()?;
    }
    out.push(RadicalNum::from_rat(&lo));
    for pair in crit.windows(2) {
        out.push(rational_between_radicals(&pair[0], &pair[1])?);
    }
    let mut hi = Rat::from_i64(1);
    while cmp_radical(&RadicalNum::from_rat(&hi), last)? != Ordering::Greater {
        hi = hi.checked_mul(&Rat::from_i64(2)).ok()?;
    }
    out.push(RadicalNum::from_rat(&hi));
    Some(out)
}

fn rational_between_radicals(lo: &RadicalNum, hi: &RadicalNum) -> Option<RadicalNum> {
    let mut a = Rat::from_i64(-1);
    let mut b = Rat::from_i64(1);
    while cmp_radical(&RadicalNum::from_rat(&a), lo)? != Ordering::Less {
        a = a.checked_mul(&Rat::from_i64(2)).ok()?;
    }
    while cmp_radical(&RadicalNum::from_rat(&b), hi)? != Ordering::Greater {
        b = b.checked_mul(&Rat::from_i64(2)).ok()?;
    }
    let two = Rat::from_i64(2);
    for _ in 0..96 {
        let mid = a.checked_add(&b).ok()?.checked_div(&two).ok()?;
        let cand = RadicalNum::from_rat(&mid);
        match (cmp_radical(&cand, lo)?, cmp_radical(&cand, hi)?) {
            (Ordering::Greater, Ordering::Less) => return Some(cand),
            (Ordering::Less | Ordering::Equal, _) => a = mid,
            (_, Ordering::Greater | Ordering::Equal) => b = mid,
        }
    }
    None
}
