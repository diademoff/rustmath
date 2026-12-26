//! Independent TCB 1D CAD evaluator and critical-point collector.
//!
//! Strict TCB boundary: independent polynomial, surd, and exact-eval verification only.
#![forbid(unsafe_code)]

use super::super::param_projection::intersection_cut;
use crate::ast::{Confidence, Step, SymbolId, VerifyFailure};
use crate::canon::surd::QuadSurd;
use crate::poly::unipoly::UniPoly;

use super::super::obligations::VerificationContext;
use super::claim::verify_oracle_against_claimed;
use super::num::{VBiPoly, VRad, push_crit, v_rel_holds};
use super::parse::VVarDom;
use super::roots::v_rational_rel_set;
use super::setop::{VCard, VRealSet};

use crate::canon::interval::query::{Predicate, Query};

pub(super) type VPred1D = Predicate<VBiPoly>;
pub(super) type VQuery1D = Query<VBiPoly>;

pub(super) fn v_verify_query_1d(
    ctx: &VerificationContext<'_>,
    step: &Step,
    param: &SymbolId,
    param_dom: &VVarDom,
    query: &VQuery1D,
) -> Result<Confidence, VerifyFailure> {
    let mut crit_polys = Vec::new();
    v_collect_query_crit(param_dom, query, &mut crit_polys)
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
        VQuery1D::ForAll { dom, pred } => {
            let domain = dom.eval_at(pv, VRad::from_surd)?;
            let accepted = v_eval_pred_1d(pred, pv)?;
            if dom.is_int {
                return Some(domain.diff(&accepted)?.int_card()? == VCard::Finite(0));
            }
            domain.is_subset_of(&accepted)
        }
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
    if d1.is_int != d2.is_int {
        return None;
    }
    let empty = |s: &VRealSet| {
        if d1.is_int {
            Some(s.int_card()? == VCard::Finite(0))
        } else {
            Some(s.is_empty())
        }
    };
    if is_sub && ne && empty(&s1)? {
        return Some(false);
    }
    let s2 = d2
        .eval_at(pv, VRad::from_surd)?
        .intersect(&v_eval_pred_1d(p2, pv)?)?;
    if d1.is_int {
        return Some(empty(&s1.diff(&s2)?)? && (is_sub || empty(&s2.diff(&s1)?)?));
    }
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

fn v_collect_query_crit(
    param_dom: &VVarDom,
    query: &VQuery1D,
    out: &mut Vec<UniPoly>,
) -> Option<()> {
    if let VQuery1D::And(xs) | VQuery1D::Or(xs) = query {
        return xs
            .iter()
            .try_for_each(|q| v_collect_query_crit(param_dom, q, out));
    }
    let mut polys = Vec::new();
    let mut ends = Vec::new();
    let operands = query.operands()?;
    for (dom, pred) in &operands {
        pred.boundaries(&mut polys);
        ends.extend(dom.finite_polys());
    }
    v_emit_crit(&polys, &ends, out)?;
    if operands.first()?.0.is_int {
        param_dom.parameter_cuts(out)?;
        super::lattice::certify(query, param_dom, &polys, &ends, out)?;
    }
    Some(())
}

pub(super) fn v_emit_crit(
    polys: &[&VBiPoly],
    ends: &[&UniPoly],
    out: &mut Vec<UniPoly>,
) -> Option<()> {
    for &bp in polys {
        let Some(deg) = bp.deg_x() else { continue };
        if deg > 2 {
            return None;
        }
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
            push_crit(out, intersection_cut(&polys[i].coeffs, &polys[j].coeffs)?);
        }
    }
    Some(())
}
