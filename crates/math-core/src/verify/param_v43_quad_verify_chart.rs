//! Independent TCB degree-`<= 2` root extraction and factored rational
//! sign-chart `VSet` builder over `VRadical`.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::RelOp;
use crate::canon::surd::QuadSurd;
use crate::num::Rat;

use super::alg::{cmp_vrad, rel_holds, sign_poly_at_vrad};
use super::ir::{VBound, VIv, VRadical, VSet};

pub(super) fn quad_roots_tcb(coeffs: &[QuadSurd]) -> Option<Vec<VRadical>> {
    match coeffs.len().checked_sub(1) {
        None | Some(0) => Some(Vec::new()),
        Some(1) => {
            let neg = QuadSurd::from_rat(&Rat::from_i64(-1));
            let r = coeffs[0]
                .checked_mul(&neg)
                .ok()?
                .checked_div(&coeffs[1])
                .ok()?;
            Some(vec![VRadical::from_surd(r)])
        }
        Some(2) => quad_roots_deg2_tcb(&coeffs[2], &coeffs[1], &coeffs[0]),
        _ => None,
    }
}

fn quad_roots_deg2_tcb(a: &QuadSurd, b: &QuadSurd, c: &QuadSurd) -> Option<Vec<VRadical>> {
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
        return Some(vec![VRadical::from_surd(base)]);
    }
    let inv_2a = QuadSurd::from_rat(&Rat::one()).checked_div(&two_a).ok()?;
    let step = if inv_2a.sign_real().ok()? == Ordering::Less {
        inv_2a.checked_mul(&neg_one).ok()?
    } else {
        inv_2a
    };
    let neg_step = step.checked_mul(&neg_one).ok()?;
    Some(vec![
        VRadical::new(base.clone(), neg_step, disc.clone())?,
        VRadical::new(base, step, disc)?,
    ])
}

pub(super) fn factored_rat_set_tcb(
    op: RelOp,
    nums: &[(Vec<QuadSurd>, u32)],
    dens: &[(Vec<QuadSurd>, u32)],
) -> Option<VSet> {
    if dens.iter().any(|(d, e)| *e > 0 && d.is_empty()) {
        return Some(VSet::empty());
    }
    let mut crit = Vec::new();
    for (p, e) in nums.iter().chain(dens.iter()) {
        if *e > 0 {
            crit.extend(quad_roots_tcb(p)?);
        }
    }
    sort_dedup_vrads(&mut crit)?;
    let samples = vrad_cell_samples(&crit)?;
    let mut raw = Vec::new();
    for (idx, sample) in samples.iter().enumerate() {
        if let Some(sign) = eval_factored_sign_tcb(nums, dens, sample)?
            && rel_holds(op, sign)
        {
            raw.push(open_cell_viv(&crit, idx));
        }
    }
    for pt in &crit {
        if let Some(sign) = eval_factored_sign_tcb(nums, dens, pt)?
            && rel_holds(op, sign)
        {
            raw.push(point_viv(pt));
        }
    }
    VSet::from_raw(raw)
}

fn open_cell_viv(crit: &[VRadical], idx: usize) -> VIv {
    let lo = if idx == 0 {
        VBound::NegInf
    } else {
        VBound::Finite {
            val: crit[idx - 1].clone(),
            incl: false,
        }
    };
    let hi = if idx == crit.len() {
        VBound::PosInf
    } else {
        VBound::Finite {
            val: crit[idx].clone(),
            incl: false,
        }
    };
    VIv { lo, hi }
}

fn point_viv(pt: &VRadical) -> VIv {
    VIv {
        lo: VBound::Finite {
            val: pt.clone(),
            incl: true,
        },
        hi: VBound::Finite {
            val: pt.clone(),
            incl: true,
        },
    }
}

fn eval_factored_sign_tcb(
    nums: &[(Vec<QuadSurd>, u32)],
    dens: &[(Vec<QuadSurd>, u32)],
    x: &VRadical,
) -> Option<Option<Ordering>> {
    let mut neg = false;
    for (d, e) in dens {
        if *e == 0 {
            continue;
        }
        let s = sign_poly_at_vrad(d, x)?;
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
        let s = sign_poly_at_vrad(n, x)?;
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

pub(super) fn sort_dedup_vrads(vals: &mut Vec<VRadical>) -> Option<()> {
    for i in 1..vals.len() {
        let mut j = i;
        while j > 0 && cmp_vrad(&vals[j - 1], &vals[j])? == Ordering::Greater {
            vals.swap(j - 1, j);
            j -= 1;
        }
    }
    let mut uniq: Vec<VRadical> = Vec::with_capacity(vals.len());
    for v in vals.drain(..) {
        if uniq
            .last()
            .is_none_or(|prev| cmp_vrad(prev, &v) != Some(Ordering::Equal))
        {
            uniq.push(v);
        }
    }
    *vals = uniq;
    Some(())
}

pub(super) fn vrad_cell_samples(crit: &[VRadical]) -> Option<Vec<VRadical>> {
    let Some(first) = crit.first() else {
        return Some(vec![VRadical::from_rat(&Rat::zero())]);
    };
    let last = crit.last().unwrap_or(first);
    let mut out = Vec::with_capacity(crit.len() + 1);
    let mut lo = Rat::from_i64(-1);
    while cmp_vrad(&VRadical::from_rat(&lo), first)? != Ordering::Less {
        lo = lo.checked_mul(&Rat::from_i64(2)).ok()?;
    }
    out.push(VRadical::from_rat(&lo));
    for pair in crit.windows(2) {
        out.push(rat_between_vrads(&pair[0], &pair[1])?);
    }
    let mut hi = Rat::from_i64(1);
    while cmp_vrad(&VRadical::from_rat(&hi), last)? != Ordering::Greater {
        hi = hi.checked_mul(&Rat::from_i64(2)).ok()?;
    }
    out.push(VRadical::from_rat(&hi));
    Some(out)
}

fn rat_between_vrads(lo: &VRadical, hi: &VRadical) -> Option<VRadical> {
    let mut a = Rat::from_i64(-1);
    let mut b = Rat::from_i64(1);
    while cmp_vrad(&VRadical::from_rat(&a), lo)? != Ordering::Less {
        a = a.checked_mul(&Rat::from_i64(2)).ok()?;
    }
    while cmp_vrad(&VRadical::from_rat(&b), hi)? != Ordering::Greater {
        b = b.checked_mul(&Rat::from_i64(2)).ok()?;
    }
    let two = Rat::from_i64(2);
    for _ in 0..96 {
        let mid = a.checked_add(&b).ok()?.checked_div(&two).ok()?;
        let cand = VRadical::from_rat(&mid);
        match (cmp_vrad(&cand, lo)?, cmp_vrad(&cand, hi)?) {
            (Ordering::Greater, Ordering::Less) => return Some(cand),
            (Ordering::Less | Ordering::Equal, _) => a = mid,
            (_, Ordering::Greater | Ordering::Equal) => b = mid,
        }
    }
    None
}
