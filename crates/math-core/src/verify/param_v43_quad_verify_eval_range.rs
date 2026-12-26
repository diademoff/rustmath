//! Independent TCB domain and rational range-inclusion (`RangeSubset`) evaluator.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::canon::surd::QuadSurd;
use crate::num::Rat;

use super::alg::{
    cmp_vrad, eval_bipoly_param, eval_rat_at_vrad, sign_poly_at_vrad, wronskian_deg2,
};
use super::chart::{quad_roots_tcb, sort_dedup_vrads, vrad_cell_samples};
use super::ir::{VBiPoly, VBound, VDom, VDomIv, VEnd, VIv, VRadical, VSet};

pub(super) fn eval_vdom_tcb(dom: &VDom, p_val: &QuadSurd) -> Option<VSet> {
    let mut raw = Vec::with_capacity(dom.ivs.len());
    for iv in &dom.ivs {
        let lo = match &iv.lo {
            VEnd::NegInf => VBound::NegInf,
            VEnd::PosInf => VBound::PosInf,
            VEnd::Poly(p) => VBound::Finite {
                val: VRadical::from_surd(p.eval_surd(p_val).ok()?),
                incl: iv.lo_incl,
            },
        };
        let hi = match &iv.hi {
            VEnd::NegInf => VBound::NegInf,
            VEnd::PosInf => VBound::PosInf,
            VEnd::Poly(p) => VBound::Finite {
                val: VRadical::from_surd(p.eval_surd(p_val).ok()?),
                incl: iv.hi_incl,
            },
        };
        raw.push(VIv { lo, hi });
    }
    let mut set = VSet::from_raw(raw)?;
    for ex in &dom.excl {
        let pt = VRadical::from_surd(ex.eval_surd(p_val).ok()?);
        set = set.diff(&VSet::point(pt))?;
    }
    Some(set)
}

pub(super) fn eval_range_subset_tcb(
    target_iv: &VDomIv,
    dom: &VDom,
    num: &VBiPoly,
    den: &VBiPoly,
    p_val: &QuadSurd,
) -> Option<bool> {
    let target = eval_vdom_tcb(
        &VDom {
            ivs: vec![target_iv.clone()],
            excl: Vec::new(),
        },
        p_val,
    )?;
    if target.is_empty() {
        return Some(true);
    }
    let n_c = eval_bipoly_param(num, p_val)?;
    let d_c = eval_bipoly_param(den, p_val)?;
    if d_c.is_empty() {
        return Some(false);
    }
    let mut active = eval_vdom_tcb(dom, p_val)?;
    for pole in &quad_roots_tcb(&d_c)? {
        active = active.diff(&VSet::point(pole.clone()))?;
    }
    if active.is_empty() {
        return Some(false);
    }
    let w_c = eval_bipoly_param(&wronskian_deg2(num, den)?, p_val)?;
    let w_roots = quad_roots_tcb(&w_c)?;
    let mut img_ivs = Vec::new();
    for iv in &active.ivs {
        for sub in split_iv_at(iv, &w_roots)? {
            img_ivs.push(monotone_image_tcb(&n_c, &d_c, &sub)?);
        }
    }
    target.is_subset_of(&VSet::from_raw(img_ivs)?)
}

fn split_iv_at(iv: &VIv, pts: &[VRadical]) -> Option<Vec<VIv>> {
    let mut inside = Vec::new();
    for pt in pts {
        let gt_lo = match &iv.lo {
            VBound::NegInf => true,
            VBound::PosInf => false,
            VBound::Finite { val, .. } => cmp_vrad(pt, val)? == Ordering::Greater,
        };
        let lt_hi = match &iv.hi {
            VBound::PosInf => true,
            VBound::NegInf => false,
            VBound::Finite { val, .. } => cmp_vrad(pt, val)? == Ordering::Less,
        };
        if gt_lo && lt_hi {
            inside.push(pt.clone());
        }
    }
    sort_dedup_vrads(&mut inside)?;
    if inside.is_empty() {
        return Some(vec![iv.clone()]);
    }
    let mut out = Vec::with_capacity(inside.len() + 1);
    let mut cur_lo = iv.lo.clone();
    for pt in inside {
        out.push(VIv {
            lo: cur_lo,
            hi: VBound::Finite {
                val: pt.clone(),
                incl: true,
            },
        });
        cur_lo = VBound::Finite {
            val: pt,
            incl: true,
        };
    }
    out.push(VIv {
        lo: cur_lo,
        hi: iv.hi.clone(),
    });
    Some(out)
}

fn monotone_image_tcb(num: &[QuadSurd], den: &[QuadSurd], sub: &VIv) -> Option<VIv> {
    if let (VBound::Finite { val: l, incl: true }, VBound::Finite { val: r, incl: true }) =
        (&sub.lo, &sub.hi)
        && cmp_vrad(l, r)? == Ordering::Equal
    {
        let y = eval_rat_at_vrad(num, den, l)?;
        return Some(VIv {
            lo: VBound::Finite {
                val: y.clone(),
                incl: true,
            },
            hi: VBound::Finite { val: y, incl: true },
        });
    }
    let (p1, p2) = two_interior_samples(sub)?;
    let y1 = eval_rat_at_vrad(num, den, &p1)?;
    let y2 = eval_rat_at_vrad(num, den, &p2)?;
    let mono_dir = cmp_vrad(&y2, &y1)?;
    if mono_dir == Ordering::Equal {
        return Some(VIv {
            lo: VBound::Finite {
                val: y1.clone(),
                incl: true,
            },
            hi: VBound::Finite {
                val: y1,
                incl: true,
            },
        });
    }
    let y_lo = bound_limit(num, den, &sub.lo, true, mono_dir)?;
    let y_hi = bound_limit(num, den, &sub.hi, false, mono_dir)?;
    order_vbounds(y_lo, y_hi)
}

fn two_interior_samples(sub: &VIv) -> Option<(VRadical, VRadical)> {
    let mut pts = Vec::new();
    if let VBound::Finite { val, .. } = &sub.lo {
        pts.push(val.clone());
    }
    if let VBound::Finite { val, .. } = &sub.hi {
        pts.push(val.clone());
    }
    let samples = vrad_cell_samples(&pts)?;
    let mid = match (&sub.lo, &sub.hi) {
        (VBound::NegInf, VBound::PosInf | VBound::Finite { .. }) => samples[0].clone(),
        (VBound::Finite { .. }, VBound::PosInf | VBound::Finite { .. }) => samples[1].clone(),
        _ => return None,
    };
    pts.push(mid.clone());
    sort_dedup_vrads(&mut pts)?;
    let samples2 = vrad_cell_samples(&pts)?;
    let idx = pts
        .iter()
        .position(|v| cmp_vrad(v, &mid) == Some(Ordering::Equal))?;
    if matches!(sub.hi, VBound::NegInf) {
        return None;
    }
    Some((mid, samples2[idx + 1].clone()))
}

fn bound_limit(
    num: &[QuadSurd],
    den: &[QuadSurd],
    bound: &VBound,
    is_lo: bool,
    mono_dir: Ordering,
) -> Option<VBound> {
    match bound {
        VBound::NegInf | VBound::PosInf => inf_limit(num, den, is_lo, mono_dir),
        VBound::Finite { val, incl } => {
            if sign_poly_at_vrad(den, val)? != Ordering::Equal {
                return Some(VBound::Finite {
                    val: eval_rat_at_vrad(num, den, val)?,
                    incl: *incl,
                });
            }
            if sign_poly_at_vrad(num, val)? == Ordering::Equal
                && let Some(lim) = removable_limit(num, den, val)
            {
                return Some(VBound::Finite {
                    val: lim,
                    incl: false,
                });
            }
            let to_neg = matches!(
                (is_lo, mono_dir),
                (true, Ordering::Greater) | (false, Ordering::Less)
            );
            Some(if to_neg {
                VBound::NegInf
            } else {
                VBound::PosInf
            })
        }
    }
}

fn inf_limit(
    num: &[QuadSurd],
    den: &[QuadSurd],
    is_lo: bool,
    mono_dir: Ordering,
) -> Option<VBound> {
    let (dn, dd) = (num.len().saturating_sub(1), den.len().saturating_sub(1));
    if num.is_empty() || dn < dd {
        return Some(VBound::Finite {
            val: VRadical::from_rat(&Rat::zero()),
            incl: false,
        });
    }
    if dn == dd {
        return Some(VBound::Finite {
            val: VRadical::from_surd(num[dn].checked_div(&den[dd]).ok()?),
            incl: false,
        });
    }
    let to_neg = matches!(
        (is_lo, mono_dir),
        (true, Ordering::Greater) | (false, Ordering::Less)
    );
    Some(if to_neg {
        VBound::NegInf
    } else {
        VBound::PosInf
    })
}

fn removable_limit(num: &[QuadSurd], den: &[QuadSurd], r: &VRadical) -> Option<VRadical> {
    let deriv = |c: &[QuadSurd]| -> Option<Vec<QuadSurd>> {
        let mut out = Vec::with_capacity(c.len().saturating_sub(1));
        for (i, coeff) in c.iter().enumerate().skip(1) {
            let k = QuadSurd::from_rat(&Rat::from_i64(i64::try_from(i).ok()?));
            out.push(coeff.checked_mul(&k).ok()?);
        }
        Some(out)
    };
    let (n1, d1) = (deriv(num)?, deriv(den)?);
    if sign_poly_at_vrad(&d1, r)? != Ordering::Equal {
        return eval_rat_at_vrad(&n1, &d1, r);
    }
    if sign_poly_at_vrad(&n1, r)? != Ordering::Equal {
        return None;
    }
    eval_rat_at_vrad(&deriv(&n1)?, &deriv(&d1)?, r)
}

fn order_vbounds(a: VBound, b: VBound) -> Option<VIv> {
    match (&a, &b) {
        (VBound::NegInf, _) | (_, VBound::PosInf) => Some(VIv { lo: a, hi: b }),
        (VBound::PosInf, _) | (_, VBound::NegInf) => Some(VIv { lo: b, hi: a }),
        (VBound::Finite { val: va, incl: ia }, VBound::Finite { val: vb, incl: ib }) => {
            match cmp_vrad(va, vb)? {
                Ordering::Less => Some(VIv { lo: a, hi: b }),
                Ordering::Greater => Some(VIv { lo: b, hi: a }),
                Ordering::Equal => Some(VIv {
                    lo: VBound::Finite {
                        val: va.clone(),
                        incl: *ia || *ib,
                    },
                    hi: VBound::Finite {
                        val: va.clone(),
                        incl: *ia || *ib,
                    },
                }),
            }
        }
    }
}
