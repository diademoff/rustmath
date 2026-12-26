//! Independent TCB 1D CAD evaluator and critical-point collector.
//!
//! Strict TCB boundary: independent polynomial, surd, and exact-eval verification only.
#![forbid(unsafe_code)]

use crate::ast::{Confidence, RelOp, Step, SymbolId, VerifyFailure};
use crate::canon::surd::QuadSurd;
use crate::poly::unipoly::UniPoly;

use super::super::obligations::VerificationContext;
use super::claim::verify_oracle_against_claimed;
use super::num::{
    VBiPoly, VRad, bipoly_res_deg2, floor_rat_i64, push_crit, v_int_to_rat, v_rel_holds,
};
use super::parse::VVarDom;
use super::roots::v_rational_rel_set;
use super::setop::{VCard, VRealSet};

#[derive(Clone, Debug)]
pub(super) enum VPred1D {
    RatRel {
        op: RelOp,
        num: VBiPoly,
        den: VBiPoly,
    },
    And(Vec<VPred1D>),
    Or(Vec<VPred1D>),
    True,
}

#[derive(Clone, Debug)]
pub(super) enum VQuery1D {
    ForAll {
        dom: VVarDom,
        pred: VPred1D,
    },
    Exists {
        dom: VVarDom,
        pred: VPred1D,
    },
    CardCmp {
        dom: VVarDom,
        pred: VPred1D,
        op: RelOp,
        target: usize,
    },
    SetEq {
        dom1: VVarDom,
        pred1: VPred1D,
        dom2: VVarDom,
        pred2: VPred1D,
    },
    SetSubset {
        dom1: VVarDom,
        pred1: VPred1D,
        nonempty: bool,
        dom2: VVarDom,
        pred2: VPred1D,
    },
    And(Vec<VQuery1D>),
    Or(Vec<VQuery1D>),
}

pub(super) fn v_verify_query_1d(
    ctx: &VerificationContext<'_>,
    step: &Step,
    param: &SymbolId,
    param_dom: &VVarDom,
    query: &VQuery1D,
) -> Result<Confidence, VerifyFailure> {
    let mut crit_polys = Vec::new();
    v_collect_query_crit(query, &mut crit_polys)
        .ok_or_else(|| super::claim::mismatch_failure(&step.obligation))?;
    verify_over_domain(ctx, step, param, param_dom, crit_polys, |pv| {
        v_eval_query_1d(query, pv)
    })
}

pub(super) fn verify_over_domain(
    ctx: &VerificationContext<'_>,
    step: &Step,
    param: &SymbolId,
    param_dom: &VVarDom,
    mut crit_polys: Vec<UniPoly>,
    oracle: impl Fn(&QuadSurd) -> Option<bool>,
) -> Result<Confidence, VerifyFailure> {
    param_dom
        .parameter_cuts(&mut crit_polys)
        .ok_or_else(|| super::claim::mismatch_failure(&step.obligation))?;
    verify_oracle_against_claimed(ctx, step, param, param_dom.is_int, &crit_polys, |pv| {
        if !param_dom
            .eval_at(pv, VRad::from_surd)?
            .contains(&VRad::from_surd(pv.clone()))?
        {
            return Some(false);
        }
        oracle(pv)
    })
}

pub(super) fn v_eval_query_1d(query: &VQuery1D, pv: &QuadSurd) -> Option<bool> {
    match query {
        VQuery1D::ForAll { dom, pred } => dom
            .eval_at(pv, VRad::from_surd)?
            .is_subset_of(&v_eval_pred_1d(pred, pv)?),
        VQuery1D::Exists { dom, pred } => {
            let inter = dom
                .eval_at(pv, VRad::from_surd)?
                .intersect(&v_eval_pred_1d(pred, pv)?)?;
            Some(if dom.is_int {
                inter.int_card()? != VCard::Finite(0)
            } else {
                !inter.is_empty()
            })
        }
        VQuery1D::CardCmp {
            dom,
            pred,
            op,
            target,
        } => {
            let inter = dom
                .eval_at(pv, VRad::from_surd)?
                .intersect(&v_eval_pred_1d(pred, pv)?)?;
            let c = if dom.is_int {
                inter.int_card()?
            } else {
                inter.card()?
            };
            Some(v_rel_holds(*op, c.cmp(&VCard::Finite(*target))))
        }
        VQuery1D::SetEq {
            dom1,
            pred1,
            dom2,
            pred2,
        } => v_eval_set_cmp(dom1, pred1, dom2, pred2, false, false, pv),
        VQuery1D::SetSubset {
            dom1,
            pred1,
            nonempty,
            dom2,
            pred2,
        } => v_eval_set_cmp(dom1, pred1, dom2, pred2, true, *nonempty, pv),
        VQuery1D::And(xs) => v_eval_q_list(xs, pv, true),
        VQuery1D::Or(xs) => v_eval_q_list(xs, pv, false),
    }
}

fn v_eval_set_cmp(
    d1: &VVarDom,
    p1: &VPred1D,
    d2: &VVarDom,
    p2: &VPred1D,
    is_sub: bool,
    ne: bool,
    pv: &QuadSurd,
) -> Option<bool> {
    let s1 = d1
        .eval_at(pv, VRad::from_surd)?
        .intersect(&v_eval_pred_1d(p1, pv)?)?;
    if is_sub && ne && s1.is_empty() {
        return Some(false);
    }
    let s2 = d2
        .eval_at(pv, VRad::from_surd)?
        .intersect(&v_eval_pred_1d(p2, pv)?)?;
    if is_sub {
        s1.is_subset_of(&s2)
    } else {
        s1.equals(&s2)
    }
}

fn v_eval_q_list(xs: &[VQuery1D], pv: &QuadSurd, is_and: bool) -> Option<bool> {
    for q in xs {
        let v = v_eval_query_1d(q, pv)?;
        if is_and && !v {
            return Some(false);
        }
        if !is_and && v {
            return Some(true);
        }
    }
    Some(is_and)
}

pub(super) fn v_eval_pred_1d(pred: &VPred1D, pv: &QuadSurd) -> Option<VRealSet> {
    match pred {
        VPred1D::True => Some(VRealSet::all()),
        VPred1D::RatRel { op, num, den } => {
            v_rational_rel_set(&num.eval_param(pv)?, &den.eval_param(pv)?, *op)
        }
        VPred1D::And(xs) => {
            let mut acc = VRealSet::all();
            for item in xs {
                acc = acc.intersect(&v_eval_pred_1d(item, pv)?)?;
            }
            Some(acc)
        }
        VPred1D::Or(xs) => {
            let mut acc = VRealSet::empty();
            for item in xs {
                acc = acc.union(&v_eval_pred_1d(item, pv)?)?;
            }
            Some(acc)
        }
    }
}

pub(super) fn v_collect_query_crit(query: &VQuery1D, out: &mut Vec<UniPoly>) -> Option<()> {
    match query {
        VQuery1D::ForAll { dom, pred } | VQuery1D::Exists { dom, pred } => {
            v_collect_dp(dom, pred, out, dom.is_int.then_some(0))
        }
        VQuery1D::CardCmp {
            dom, pred, target, ..
        } => v_collect_dp(dom, pred, out, dom.is_int.then_some(*target)),
        VQuery1D::SetEq {
            dom1,
            pred1,
            dom2,
            pred2,
        }
        | VQuery1D::SetSubset {
            dom1,
            pred1,
            dom2,
            pred2,
            ..
        } => {
            let mut polys = Vec::new();
            v_collect_pred_bps(pred1, &mut polys);
            v_collect_pred_bps(pred2, &mut polys);
            let mut ends = dom1.finite_polys();
            ends.extend(dom2.finite_polys());
            v_emit_crit(&polys, &ends, out)
        }
        VQuery1D::And(xs) | VQuery1D::Or(xs) => {
            xs.iter().try_for_each(|q| v_collect_query_crit(q, out))
        }
    }
}

fn v_collect_dp(
    dom: &VVarDom,
    pred: &VPred1D,
    out: &mut Vec<UniPoly>,
    int_target: Option<usize>,
) -> Option<()> {
    let mut polys = Vec::new();
    v_collect_pred_bps(pred, &mut polys);
    v_emit_crit(&polys, &dom.finite_polys(), out)?;
    if let Some(target) = int_target {
        v_collect_int_crit(&polys, target, out)?;
    }
    Some(())
}

fn v_collect_int_crit(polys: &[&VBiPoly], target: usize, out: &mut Vec<UniPoly>) -> Option<()> {
    let mut cb = Vec::new();
    for bp in polys {
        if bp.deg_x() == Some(1)
            && bp.coeff(1).degree() == Some(0)
            && bp.coeff(0).degree() == Some(0)
        {
            let r = bp
                .coeff(0)
                .coeff(0)
                .neg_val()
                .checked_div(&bp.coeff(1).coeff(0))
                .ok()?;
            if let Some(iv) = floor_rat_i64(&r) {
                cb.push(iv);
            }
        }
    }
    let w = i64::try_from(target).ok()?.checked_add(4)?;
    let (lo, hi) = match (cb.iter().min(), cb.iter().max()) {
        (Some(&mn), Some(&mx)) => (mn.checked_sub(w)?, mx.checked_add(w)?),
        _ => (-16, 16),
    };
    if hi - lo > 48 {
        return None;
    }
    for bp in polys {
        if bp.deg_x().unwrap_or(0) == 0 {
            continue;
        }
        for k in lo..=hi {
            push_crit(out, bp.eval_at_x_poly(&UniPoly::constant(v_int_to_rat(k)))?);
        }
    }
    Some(())
}

pub(super) fn v_collect_pred_bps<'a>(pred: &'a VPred1D, out: &mut Vec<&'a VBiPoly>) {
    match pred {
        VPred1D::True => {}
        VPred1D::RatRel { num, den, .. } => {
            out.push(num);
            out.push(den);
        }
        VPred1D::And(xs) | VPred1D::Or(xs) => xs.iter().for_each(|p| v_collect_pred_bps(p, out)),
    }
}

pub(super) fn v_emit_crit(
    polys: &[&VBiPoly],
    ends: &[&UniPoly],
    out: &mut Vec<UniPoly>,
) -> Option<()> {
    for &bp in polys {
        let Some(deg) = bp.deg_x() else { continue };
        push_crit(out, bp.coeff(deg));
        if deg == 2 {
            push_crit(out, bp.disc_quad()?);
        }
        for &e in ends {
            push_crit(out, bp.eval_at_x_poly(e)?);
        }
    }
    for i in 0..ends.len() {
        for j in (i + 1)..ends.len() {
            push_crit(out, ends[i].checked_sub(ends[j]).ok()?);
        }
    }
    for i in 0..polys.len() {
        for j in (i + 1)..polys.len() {
            if let Some(res) = bipoly_res_deg2(polys[i], polys[j]) {
                push_crit(out, res);
            }
        }
    }
    Some(())
}
