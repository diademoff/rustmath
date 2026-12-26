//! Independent TCB polynomial root extraction and rational root-chart evaluation over `VRad`.
//!
//! Strict TCB boundary: independent polynomial, surd, and exact-eval verification only.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::RelOp;
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use super::num::{VRad, certified_tcb_roots, cmp_vrad, sign_poly_at_vrad, v_rel_holds};
use super::setop::VRealSet;

pub(super) fn v_rational_rel_set(
    num: &[QuadSurd],
    den: &[QuadSurd],
    op: RelOp,
) -> Option<VRealSet> {
    if den.is_empty() {
        return Some(VRealSet::empty());
    }
    let mut pts = v_surd_poly_roots(num)?;
    pts.extend(v_surd_poly_roots(den)?);
    let pts = v_sort_dedup_rads(pts)?;
    let samples = v_rad_cell_samples(&pts)?;
    let eval_pt = |pt: &VRad| -> Option<bool> {
        let ds = sign_poly_at_vrad(den, pt)?;
        if ds == Ordering::Equal {
            return Some(false);
        }
        let ns = sign_poly_at_vrad(num, pt)?;
        Some(v_rel_holds(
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
    VRealSet::from_cells(&pts, &pt_in, &open_in)
}

pub(super) fn v_surd_poly_roots(coeffs: &[QuadSurd]) -> Option<Vec<VRad>> {
    match coeffs.len() {
        0 | 1 => Some(Vec::new()),
        2 => {
            let neg_c = QuadSurd::from_rat(&Rat::zero())
                .checked_sub(&coeffs[0])
                .ok()?;
            Some(vec![VRad::from_surd(neg_c.checked_div(&coeffs[1]).ok()?)])
        }
        3 => v_quad_roots(&coeffs[2], &coeffs[1], &coeffs[0]),
        _ if coeffs.iter().all(|c| c.b().is_zero()) => {
            let uni = UniPoly::from_coeffs(coeffs.iter().map(|c| c.a().clone()).collect()).ok()?;
            Some(
                certified_tcb_roots(&uni)?
                    .into_iter()
                    .map(VRad::from_surd)
                    .collect(),
            )
        }
        _ => None,
    }
}

fn v_quad_roots(a: &QuadSurd, b: &QuadSurd, c: &QuadSurd) -> Option<Vec<VRad>> {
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
    let base = QuadSurd::from_rat(&Rat::zero())
        .checked_sub(b)
        .ok()?
        .checked_div(&two_a)
        .ok()?;
    if ds == Ordering::Equal {
        return Some(vec![VRad::from_surd(base)]);
    }
    let inv = QuadSurd::from_rat(&Rat::one()).checked_div(&two_a).ok()?;
    let neg_inv = QuadSurd::from_rat(&Rat::zero()).checked_sub(&inv).ok()?;
    let (r1, r2) = (
        VRad::new(base.clone(), neg_inv, disc.clone())?,
        VRad::new(base, inv, disc)?,
    );
    Some(match cmp_vrad(&r1, &r2)? {
        Ordering::Less => vec![r1, r2],
        Ordering::Greater => vec![r2, r1],
        Ordering::Equal => vec![r1],
    })
}

fn v_sort_dedup_rads(mut vals: Vec<VRad>) -> Option<Vec<VRad>> {
    for i in 1..vals.len() {
        let mut j = i;
        while j > 0 && cmp_vrad(&vals[j - 1], &vals[j])? == Ordering::Greater {
            vals.swap(j - 1, j);
            j -= 1;
        }
    }
    let mut out: Vec<VRad> = Vec::with_capacity(vals.len());
    for v in vals {
        if out
            .last()
            .is_none_or(|p| cmp_vrad(p, &v) != Some(Ordering::Equal))
        {
            out.push(v);
        }
    }
    Some(out)
}

fn v_rad_cell_samples(pts: &[VRad]) -> Option<Vec<VRad>> {
    if pts.is_empty() {
        return Some(vec![VRad::from_rat(&Rat::zero())]);
    }
    let mut out = Vec::with_capacity(pts.len() + 1);
    let mut lo = Rat::from_i64(-1);
    while cmp_vrad(&VRad::from_rat(&lo), &pts[0])? != Ordering::Less {
        lo = lo.checked_mul(&Rat::from_i64(2)).ok()?;
    }
    out.push(VRad::from_rat(&lo));
    for pair in pts.windows(2) {
        out.push(v_rad_between(&pair[0], &pair[1])?);
    }
    let mut hi = Rat::from_i64(1);
    while cmp_vrad(&VRad::from_rat(&hi), pts.last()?)? != Ordering::Greater {
        hi = hi.checked_mul(&Rat::from_i64(2)).ok()?;
    }
    out.push(VRad::from_rat(&hi));
    Some(out)
}

fn v_rad_between(lo: &VRad, hi: &VRad) -> Option<VRad> {
    let (mut a, mut b) = (Rat::from_i64(-1), Rat::from_i64(1));
    while cmp_vrad(&VRad::from_rat(&a), lo)? != Ordering::Less {
        a = a.checked_mul(&Rat::from_i64(2)).ok()?;
    }
    while cmp_vrad(&VRad::from_rat(&b), hi)? != Ordering::Greater {
        b = b.checked_mul(&Rat::from_i64(2)).ok()?;
    }
    let two = Rat::from_i64(2);
    for _ in 0..96 {
        let mid = a.checked_add(&b).ok()?.checked_div(&two).ok()?;
        let c = VRad::from_rat(&mid);
        match (cmp_vrad(&c, lo)?, cmp_vrad(&c, hi)?) {
            (Ordering::Greater, Ordering::Less) => return Some(c),
            (Ordering::Less | Ordering::Equal, _) => a = mid,
            (_, Ordering::Greater | Ordering::Equal) => b = mid,
        }
    }
    None
}
