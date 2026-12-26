//! Exact evaluators for variable domains (`eval_var_dom`) and rational range
//! inclusion (`RangeSubset`) over `RadicalNum`.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::canon::surd::QuadSurd;
use crate::num::Rat;

use super::alg::{
    cmp_radical, eval_bipoly_param, eval_rat_at_rad, sign_poly_at_rad, wronskian_deg2,
};
use super::alg_chart::{quad_roots_surd, radical_cell_samples, sort_dedup_radicals};
use super::ir::{BiPoly, DomIv, EndSpec, RBound, RadicalNum, RealIv, RealSet, VarDom};

/// Evaluates `VarDom` at `p_val: QuadSurd` into a concrete `RealSet`.
pub(super) fn eval_var_dom(dom: &VarDom, p_val: &QuadSurd) -> Option<RealSet> {
    let mut raw = Vec::with_capacity(dom.ivs.len());
    for iv in &dom.ivs {
        let lo = match &iv.lo {
            EndSpec::NegInf => RBound::NegInf,
            EndSpec::PosInf => RBound::PosInf,
            EndSpec::Poly(p) => RBound::Finite {
                val: RadicalNum::from_surd(p.eval_surd(p_val).ok()?),
                incl: iv.lo_incl,
            },
        };
        let hi = match &iv.hi {
            EndSpec::NegInf => RBound::NegInf,
            EndSpec::PosInf => RBound::PosInf,
            EndSpec::Poly(p) => RBound::Finite {
                val: RadicalNum::from_surd(p.eval_surd(p_val).ok()?),
                incl: iv.hi_incl,
            },
        };
        raw.push(RealIv { lo, hi });
    }
    let mut set = RealSet::from_raw(raw)?;
    for ex in &dom.excl {
        let pt = RadicalNum::from_surd(ex.eval_surd(p_val).ok()?);
        set = set.diff(&RealSet::point(pt))?;
    }
    Some(set)
}

/// Evaluates `target subseteq { num(x, p) / den(x, p) : x in dom, den != 0 }` at `p_val`.
pub(super) fn eval_range_subset(
    target_iv: &DomIv,
    dom: &VarDom,
    num: &BiPoly,
    den: &BiPoly,
    p_val: &QuadSurd,
) -> Option<bool> {
    let t_dom = VarDom {
        ivs: vec![target_iv.clone()],
        excl: Vec::new(),
    };
    let target = eval_var_dom(&t_dom, p_val)?;
    if target.is_empty() {
        return Some(true);
    }
    let n_c = eval_bipoly_param(num, p_val)?;
    let d_c = eval_bipoly_param(den, p_val)?;
    if d_c.is_empty() {
        return Some(false);
    }
    let mut active = eval_var_dom(dom, p_val)?;
    for pole in &quad_roots_surd(&d_c)? {
        active = active.diff(&RealSet::point(pole.clone()))?;
    }
    if active.is_empty() {
        return Some(false);
    }
    let w_c = eval_bipoly_param(&wronskian_deg2(num, den)?, p_val)?;
    let w_roots = quad_roots_surd(&w_c)?;
    let mut img_ivs = Vec::new();
    for iv in &active.ivs {
        for sub in split_iv_at(iv, &w_roots)? {
            img_ivs.push(monotone_image(&n_c, &d_c, &sub)?);
        }
    }
    target.is_subset_of(&RealSet::from_raw(img_ivs)?)
}

fn split_iv_at(iv: &RealIv, pts: &[RadicalNum]) -> Option<Vec<RealIv>> {
    let mut inside = Vec::new();
    for pt in pts {
        let gt_lo = match &iv.lo {
            RBound::NegInf => true,
            RBound::PosInf => false,
            RBound::Finite { val, .. } => cmp_radical(pt, val)? == Ordering::Greater,
        };
        let lt_hi = match &iv.hi {
            RBound::PosInf => true,
            RBound::NegInf => false,
            RBound::Finite { val, .. } => cmp_radical(pt, val)? == Ordering::Less,
        };
        if gt_lo && lt_hi {
            inside.push(pt.clone());
        }
    }
    sort_dedup_radicals(&mut inside)?;
    if inside.is_empty() {
        return Some(vec![iv.clone()]);
    }
    let mut out = Vec::with_capacity(inside.len() + 1);
    let mut cur_lo = iv.lo.clone();
    for pt in inside {
        out.push(RealIv {
            lo: cur_lo,
            hi: RBound::Finite {
                val: pt.clone(),
                incl: true,
            },
        });
        cur_lo = RBound::Finite {
            val: pt,
            incl: true,
        };
    }
    out.push(RealIv {
        lo: cur_lo,
        hi: iv.hi.clone(),
    });
    Some(out)
}

fn monotone_image(num: &[QuadSurd], den: &[QuadSurd], sub: &RealIv) -> Option<RealIv> {
    if let (RBound::Finite { val: l, incl: true }, RBound::Finite { val: r, incl: true }) =
        (&sub.lo, &sub.hi)
        && cmp_radical(l, r)? == Ordering::Equal
    {
        let y = eval_rat_at_rad(num, den, l)?;
        return Some(RealIv {
            lo: RBound::Finite {
                val: y.clone(),
                incl: true,
            },
            hi: RBound::Finite { val: y, incl: true },
        });
    }
    let (p1, p2) = two_interior_samples(sub)?;
    let y1 = eval_rat_at_rad(num, den, &p1)?;
    let y2 = eval_rat_at_rad(num, den, &p2)?;
    let mono_dir = cmp_radical(&y2, &y1)?;
    if mono_dir == Ordering::Equal {
        return Some(RealIv {
            lo: RBound::Finite {
                val: y1.clone(),
                incl: true,
            },
            hi: RBound::Finite {
                val: y1,
                incl: true,
            },
        });
    }
    let y_lo = bound_limit(num, den, &sub.lo, true, mono_dir)?;
    let y_hi = bound_limit(num, den, &sub.hi, false, mono_dir)?;
    order_bounds(y_lo, y_hi)
}

fn two_interior_samples(sub: &RealIv) -> Option<(RadicalNum, RadicalNum)> {
    let mut pts = Vec::new();
    if let RBound::Finite { val, .. } = &sub.lo {
        pts.push(val.clone());
    }
    if let RBound::Finite { val, .. } = &sub.hi {
        pts.push(val.clone());
    }
    let samples = radical_cell_samples(&pts)?;
    let mid = match (&sub.lo, &sub.hi) {
        (RBound::NegInf, RBound::PosInf | RBound::Finite { .. }) => samples[0].clone(),
        (RBound::Finite { .. }, RBound::PosInf | RBound::Finite { .. }) => samples[1].clone(),
        _ => return None,
    };
    pts.push(mid.clone());
    sort_dedup_radicals(&mut pts)?;
    let samples2 = radical_cell_samples(&pts)?;
    let idx = pts
        .iter()
        .position(|v| cmp_radical(v, &mid) == Some(Ordering::Equal))?;
    if matches!(sub.hi, RBound::NegInf) {
        return None;
    }
    Some((mid, samples2[idx + 1].clone()))
}

fn bound_limit(
    num: &[QuadSurd],
    den: &[QuadSurd],
    bound: &RBound,
    is_lo: bool,
    mono_dir: Ordering,
) -> Option<RBound> {
    match bound {
        RBound::NegInf | RBound::PosInf => inf_limit(num, den, is_lo, mono_dir),
        RBound::Finite { val, incl } => {
            if sign_poly_at_rad(den, val)? != Ordering::Equal {
                return Some(RBound::Finite {
                    val: eval_rat_at_rad(num, den, val)?,
                    incl: *incl,
                });
            }
            if sign_poly_at_rad(num, val)? == Ordering::Equal
                && let Some(lim) = removable_limit(num, den, val)
            {
                return Some(RBound::Finite {
                    val: lim,
                    incl: false,
                });
            }
            let to_neg = matches!(
                (is_lo, mono_dir),
                (true, Ordering::Greater) | (false, Ordering::Less)
            );
            Some(if to_neg {
                RBound::NegInf
            } else {
                RBound::PosInf
            })
        }
    }
}

fn inf_limit(
    num: &[QuadSurd],
    den: &[QuadSurd],
    is_lo: bool,
    mono_dir: Ordering,
) -> Option<RBound> {
    let (dn, dd) = (num.len().saturating_sub(1), den.len().saturating_sub(1));
    if num.is_empty() || dn < dd {
        return Some(RBound::Finite {
            val: RadicalNum::from_rat(&Rat::zero()),
            incl: false,
        });
    }
    if dn == dd {
        return Some(RBound::Finite {
            val: RadicalNum::from_surd(num[dn].checked_div(&den[dd]).ok()?),
            incl: false,
        });
    }
    let to_neg = matches!(
        (is_lo, mono_dir),
        (true, Ordering::Greater) | (false, Ordering::Less)
    );
    Some(if to_neg {
        RBound::NegInf
    } else {
        RBound::PosInf
    })
}

fn removable_limit(num: &[QuadSurd], den: &[QuadSurd], r: &RadicalNum) -> Option<RadicalNum> {
    let deriv = |c: &[QuadSurd]| -> Option<Vec<QuadSurd>> {
        let mut out = Vec::with_capacity(c.len().saturating_sub(1));
        for (i, coeff) in c.iter().enumerate().skip(1) {
            let k = QuadSurd::from_rat(&Rat::from_i64(i64::try_from(i).ok()?));
            out.push(coeff.checked_mul(&k).ok()?);
        }
        Some(out)
    };
    let (n1, d1) = (deriv(num)?, deriv(den)?);
    if sign_poly_at_rad(&d1, r)? != Ordering::Equal {
        return eval_rat_at_rad(&n1, &d1, r);
    }
    if sign_poly_at_rad(&n1, r)? != Ordering::Equal {
        return None;
    }
    eval_rat_at_rad(&deriv(&n1)?, &deriv(&d1)?, r)
}

fn order_bounds(a: RBound, b: RBound) -> Option<RealIv> {
    match (&a, &b) {
        (RBound::NegInf, _) | (_, RBound::PosInf) => Some(RealIv { lo: a, hi: b }),
        (RBound::PosInf, _) | (_, RBound::NegInf) => Some(RealIv { lo: b, hi: a }),
        (RBound::Finite { val: va, incl: ia }, RBound::Finite { val: vb, incl: ib }) => {
            match cmp_radical(va, vb)? {
                Ordering::Less => Some(RealIv { lo: a, hi: b }),
                Ordering::Greater => Some(RealIv { lo: b, hi: a }),
                Ordering::Equal => Some(RealIv {
                    lo: RBound::Finite {
                        val: va.clone(),
                        incl: *ia || *ib,
                    },
                    hi: RBound::Finite {
                        val: va.clone(),
                        incl: *ia || *ib,
                    },
                }),
            }
        }
    }
}
