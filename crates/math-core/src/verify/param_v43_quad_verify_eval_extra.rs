//! Independent TCB evaluators for shifted-biquadratic root counts (`EvenCard`)
//! and quadratic root-location systems (`RootLoc`).
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use super::alg::{cmp_vrad, eval_bipoly_param, rel_holds};
use super::chart::quad_roots_tcb;
use super::eval_range::eval_vdom_tcb;
use super::ir::{VBiPoly, VCard, VDom, VDomIv, VEnd, VRadical, VRootCons};

pub(super) fn eval_even_card_tcb(
    shift: &UniPoly,
    x_dom: &VDom,
    u_poly: &VBiPoly,
    p_val: &QuadSurd,
) -> Option<VCard> {
    let u_coeffs = eval_bipoly_param(u_poly, p_val)?;
    if u_coeffs.is_empty() {
        return eval_vdom_tcb(x_dom, p_val)?.card();
    }
    let u_roots = quad_roots_tcb(&u_coeffs)?;
    let s = shift.eval_surd(p_val).ok()?;
    let zero = VRadical::from_rat(&Rat::zero());
    let mut count = 0usize;
    for u in &u_roots {
        match cmp_vrad(u, &zero)? {
            Ordering::Less => {}
            Ordering::Equal => {
                if shifted_root_in_dom(&s, u, 0, x_dom, p_val)? {
                    count += 1;
                }
            }
            Ordering::Greater => {
                if shifted_root_in_dom(&s, u, -1, x_dom, p_val)? {
                    count += 1;
                }
                if shifted_root_in_dom(&s, u, 1, x_dom, p_val)? {
                    count += 1;
                }
            }
        }
    }
    Some(VCard::Finite(count))
}

fn shifted_root_in_dom(
    s: &QuadSurd,
    u: &VRadical,
    dir: i8,
    dom: &VDom,
    p_val: &QuadSurd,
) -> Option<bool> {
    for ex in &dom.excl {
        let e = ex.eval_surd(p_val).ok()?;
        if cmp_shifted_vs_surd(s, u, dir, &e)? == Ordering::Equal {
            return Some(false);
        }
    }
    for iv in &dom.ivs {
        if shifted_in_iv(s, u, dir, iv, p_val)? {
            return Some(true);
        }
    }
    Some(false)
}

fn shifted_in_iv(
    s: &QuadSurd,
    u: &VRadical,
    dir: i8,
    iv: &VDomIv,
    p_val: &QuadSurd,
) -> Option<bool> {
    let above = match &iv.lo {
        VEnd::NegInf => true,
        VEnd::PosInf => false,
        VEnd::Poly(p) => {
            let e = p.eval_surd(p_val).ok()?;
            match cmp_shifted_vs_surd(s, u, dir, &e)? {
                Ordering::Greater => true,
                Ordering::Equal => iv.lo_incl,
                Ordering::Less => false,
            }
        }
    };
    let below = match &iv.hi {
        VEnd::PosInf => true,
        VEnd::NegInf => false,
        VEnd::Poly(p) => {
            let e = p.eval_surd(p_val).ok()?;
            match cmp_shifted_vs_surd(s, u, dir, &e)? {
                Ordering::Less => true,
                Ordering::Equal => iv.hi_incl,
                Ordering::Greater => false,
            }
        }
    };
    Some(above && below)
}

fn cmp_shifted_vs_surd(s: &QuadSurd, u: &VRadical, dir: i8, e: &QuadSurd) -> Option<Ordering> {
    let diff = e.checked_sub(s).ok()?;
    let ds = diff.sign_real().ok()?;
    let u_pos = cmp_vrad(u, &VRadical::from_rat(&Rat::zero()))? == Ordering::Greater;
    match dir {
        0 => Some(ds.reverse()),
        1 => match ds {
            Ordering::Less => Some(Ordering::Greater),
            Ordering::Equal => Some(if u_pos {
                Ordering::Greater
            } else {
                Ordering::Equal
            }),
            Ordering::Greater => {
                let d2 = VRadical::from_surd(diff.checked_mul(&diff).ok()?);
                cmp_vrad(u, &d2)
            }
        },
        -1 => match ds {
            Ordering::Greater => Some(Ordering::Less),
            Ordering::Equal => Some(if u_pos {
                Ordering::Less
            } else {
                Ordering::Equal
            }),
            Ordering::Less => {
                let d2 = VRadical::from_surd(diff.checked_mul(&diff).ok()?);
                Some(cmp_vrad(u, &d2)?.reverse())
            }
        },
        _ => None,
    }
}

pub(super) fn eval_root_loc_tcb(
    quad: &VBiPoly,
    constraints: &[VRootCons],
    p_val: &QuadSurd,
) -> Option<bool> {
    let coeffs = eval_bipoly_param(quad, p_val)?;
    if coeffs.len() != 3 {
        return Some(false);
    }
    let roots = quad_roots_tcb(&coeffs)?;
    let (r0, r1, distinct) = match roots.as_slice() {
        [r] => (r.clone(), r.clone(), false),
        [a, b] => (a.clone(), b.clone(), true),
        _ => return Some(false),
    };
    let has_distinct = constraints.iter().any(|c| matches!(c, VRootCons::Distinct));
    if check_vroot_pair(&r0, &r1, distinct, constraints, p_val)? {
        return Some(true);
    }
    if !has_distinct && check_vroot_pair(&r1, &r0, distinct, constraints, p_val)? {
        return Some(true);
    }
    Some(false)
}

fn check_vroot_pair(
    x0: &VRadical,
    x1: &VRadical,
    distinct: bool,
    constraints: &[VRootCons],
    p_val: &QuadSurd,
) -> Option<bool> {
    for c in constraints {
        match c {
            VRootCons::Distinct => {
                if !distinct {
                    return Some(false);
                }
            }
            VRootCons::CmpBound {
                root_idx,
                op,
                bound,
            } => {
                let b_val = VRadical::from_surd(bound.eval_surd(p_val).ok()?);
                let rv = if *root_idx == 0 { x0 } else { x1 };
                if !rel_holds(*op, cmp_vrad(rv, &b_val)?) {
                    return Some(false);
                }
            }
        }
    }
    Some(true)
}
