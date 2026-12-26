//! Independent TCB critical-polynomial collection and harmonic evaluators for Part B queries.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::RelOp;
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use super::super::interval_roots;
use super::query_alg::{
    collect_one_poly_crit, disc_polys_tcb, eval_norm_tcb, log_diff_polys_tcb, push_monic,
    res_deg2_tcb,
};
use super::query_cert::{VDomRange, VQKind};
use super::query_eval::{VModel, VTIv};
use super::util::rel_holds;

/// Collects all critical univariate parameter polynomials for `model`.
pub(super) fn collect_vmodel_crit_tcb(model: &VModel, out: &mut Vec<UniPoly>) -> Option<()> {
    match model {
        VModel::PolySub { coeffs, pieces, .. } => collect_polysub_crit(coeffs, pieces, out),
        VModel::LogArgRel {
            base_num,
            base_den,
            exp_k,
            p_coeffs,
            q_coeffs,
            x_dom,
            ..
        } => collect_logarg_crit(
            base_num,
            base_den,
            *exp_k,
            p_coeffs,
            q_coeffs.as_deref(),
            x_dom,
            out,
        ),
        VModel::HarmonicAbs {
            center,
            cos_c,
            sin_c,
            bound,
            ..
        } => collect_harm_abs_crit(center, cos_c, sin_c, bound, out),
        VModel::HarmonicLin { c0, c1, c2, .. } => {
            push_monic(out, c0);
            let r2 = c1
                .checked_mul(c1)
                .ok()?
                .checked_add(&c2.checked_mul(c2).ok()?)
                .ok()?;
            push_monic(out, &r2);
            push_monic(out, &c0.checked_mul(c0).ok()?.checked_sub(&r2).ok()?);
            Some(())
        }
    }
}

fn collect_polysub_crit(coeffs: &[UniPoly], pieces: &[VTIv], out: &mut Vec<UniPoly>) -> Option<()> {
    for c in coeffs.iter().rev().take(2) {
        push_monic(out, c);
    }
    for d in disc_polys_tcb(coeffs)? {
        push_monic(out, &d);
    }
    for iv in pieces {
        for (v, _) in [&iv.lo, &iv.hi].into_iter().flatten() {
            push_monic(out, &eval_norm_tcb(coeffs, v)?);
        }
    }
    Some(())
}

fn collect_logarg_crit(
    base_num: &UniPoly,
    base_den: &UniPoly,
    exp_k: i32,
    p_coeffs: &[UniPoly],
    q_coeffs: Option<&[UniPoly]>,
    x_dom: &VDomRange,
    out: &mut Vec<UniPoly>,
) -> Option<()> {
    push_monic(out, base_num);
    push_monic(out, base_den);
    push_monic(out, &base_num.checked_sub(base_den).ok()?);
    let r_c = log_diff_polys_tcb(base_num, base_den, exp_k, p_coeffs, q_coeffs)?;
    collect_one_poly_crit(p_coeffs, x_dom, out)?;
    collect_one_poly_crit(&r_c, x_dom, out)?;
    if let Some(q) = q_coeffs {
        collect_one_poly_crit(q, x_dom, out)?;
        push_monic(out, &res_deg2_tcb(p_coeffs, q)?);
    }
    push_monic(out, &res_deg2_tcb(p_coeffs, &r_c)?);
    Some(())
}

fn collect_harm_abs_crit(
    center: &UniPoly,
    cos_c: &UniPoly,
    sin_c: &UniPoly,
    bound: &Rat,
    out: &mut Vec<UniPoly>,
) -> Option<()> {
    let bp = UniPoly::constant(bound.clone());
    let r2 = cos_c
        .checked_mul(cos_c)
        .ok()?
        .checked_add(&sin_c.checked_mul(sin_c).ok()?)
        .ok()?;
    let mm = bp.checked_sub(center).ok()?;
    let mp = bp.checked_add(center).ok()?;
    push_monic(out, center);
    push_monic(out, &mm);
    push_monic(out, &mp);
    push_monic(out, &mm.checked_mul(&mm).ok()?.checked_sub(&r2).ok()?);
    push_monic(out, &mp.checked_mul(&mp).ok()?.checked_sub(&r2).ok()?);
    Some(())
}

pub(super) fn eval_harm_abs_tcb(
    op: RelOp,
    center: &UniPoly,
    cos_c: &UniPoly,
    sin_c: &UniPoly,
    bound: &Rat,
    kind: VQKind,
    p_val: &QuadSurd,
) -> Option<bool> {
    if kind != VQKind::ForAll {
        return None;
    }
    let (cv, cc, sc) = (
        center.eval_surd(p_val).ok()?,
        cos_c.eval_surd(p_val).ok()?,
        sin_c.eval_surd(p_val).ok()?,
    );
    let r2 = cc
        .checked_mul(&cc)
        .ok()?
        .checked_add(&sc.checked_mul(&sc).ok()?)
        .ok()?;
    let ac = if cv.sign_real().ok()? == Ordering::Less {
        cv.checked_mul(&QuadSurd::from_rat(&Rat::from_i64(-1)))
            .ok()?
    } else {
        cv
    };
    let m = QuadSurd::from_rat(bound).checked_sub(&ac).ok()?;
    Some(match m.sign_real().ok()? {
        Ordering::Less => false,
        Ordering::Equal => op == RelOp::Le && r2.is_zero(),
        Ordering::Greater => rel_holds(
            op,
            interval_roots::compare_surds(&r2, &m.checked_mul(&m).ok()?)?,
        ),
    })
}

pub(super) fn eval_harm_lin_tcb(
    op: RelOp,
    c0: &UniPoly,
    c1: &UniPoly,
    c2: &UniPoly,
    kind: VQKind,
    p_val: &QuadSurd,
) -> Option<bool> {
    let (v0, v1, v2) = (
        c0.eval_surd(p_val).ok()?,
        c1.eval_surd(p_val).ok()?,
        c2.eval_surd(p_val).ok()?,
    );
    let r2 = v1
        .checked_mul(&v1)
        .ok()?
        .checked_add(&v2.checked_mul(&v2).ok()?)
        .ok()?;
    let cmp = interval_roots::compare_surds(&v0.checked_mul(&v0).ok()?, &r2)?;
    let s0 = v0.sign_real().ok()?;
    let hz = cmp != Ordering::Greater;
    let hp = s0 == Ordering::Greater || cmp == Ordering::Less;
    let hn = s0 == Ordering::Less || cmp == Ordering::Less;
    let any = (hz && rel_holds(op, Ordering::Equal))
        || (hp && rel_holds(op, Ordering::Greater))
        || (hn && rel_holds(op, Ordering::Less));
    let all = (!hz || rel_holds(op, Ordering::Equal))
        && (!hp || rel_holds(op, Ordering::Greater))
        && (!hn || rel_holds(op, Ordering::Less));
    Some(match kind {
        VQKind::ForAll => all,
        VQKind::Exists => any,
        VQKind::NotExists => !any,
        _ => return None,
    })
}
