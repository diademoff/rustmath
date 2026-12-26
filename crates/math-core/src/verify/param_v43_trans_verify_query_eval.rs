//! Independent TCB model dispatch and CAD point evaluation for Part B queries.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{Expr, FuncKind, RelOp, SymbolId};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use super::super::{interval_roots, interval_scan};
use super::query_alg::{
    eval_spoly_tcb, eval_vec_tcb, sdiff_tcb, spow_i32, surd_roots_tcb, vtiv_has, vtiv_nonempty,
};
use super::query_cert::{VDomRange, VQKind};
use super::query_crit::{eval_harm_abs_tcb, eval_harm_lin_tcb};
use super::query_parse::fc_tcb;
use super::query_sub_explog::{
    poly_coeffs_tcb, try_exp_poly_tcb, try_exp_sub_tcb, try_log_arg_tcb, try_log_sub_tcb,
    vdom_to_tiv,
};
use super::query_sub_trig::{try_harm_abs_tcb, try_harm_lin_tcb, try_trig_sub_tcb};
use super::util::{flip_op, rel_holds};

#[derive(Clone, Debug)]
pub(super) struct VTIv {
    pub(super) lo: Option<(QuadSurd, bool)>,
    pub(super) hi: Option<(QuadSurd, bool)>,
}

pub(super) enum VModel {
    PolySub {
        op: RelOp,
        coeffs: Vec<UniPoly>,
        pieces: Vec<VTIv>,
        inf_mult: bool,
    },
    LogArgRel {
        op: RelOp,
        base_num: UniPoly,
        base_den: UniPoly,
        exp_k: i32,
        p_coeffs: Vec<UniPoly>,
        q_coeffs: Option<Vec<UniPoly>>,
        x_dom: VDomRange,
    },
    HarmonicAbs {
        op: RelOp,
        center: UniPoly,
        cos_c: UniPoly,
        sin_c: UniPoly,
        bound: Rat,
    },
    HarmonicLin {
        op: RelOp,
        c0: UniPoly,
        c1: UniPoly,
        c2: UniPoly,
    },
}

/// Independently extracts a transcendental reduction model from a Part B query body.
pub(super) fn build_vmodel_tcb(
    body: &Expr,
    x: &SymbolId,
    x_dom: &VDomRange,
    param: &SymbolId,
    kind: VQKind,
) -> Option<VModel> {
    if let Some([val, dom]) = fc_tcb(body, "set_in", 2)
        && fc_tcb(dom, "set_R", 1).is_some()
    {
        let arg = match val {
            Expr::Func(FuncKind::Ln | FuncKind::Log10, a) if a.len() == 1 => &a[0],
            Expr::Func(FuncKind::Log, a) if a.len() == 2 => &a[0],
            _ => return None,
        };
        return Some(VModel::PolySub {
            op: RelOp::Gt,
            coeffs: poly_coeffs_tcb(arg, x, param, 2)?,
            pieces: vec![vdom_to_tiv(x_dom)?],
            inf_mult: false,
        });
    }
    let Expr::Rel(op, lhs, rhs) = body else {
        return None;
    };
    try_harm_abs_tcb(*op, lhs, rhs, x, x_dom, param, kind)
        .or_else(|| try_harm_lin_tcb(*op, lhs, rhs, x, x_dom, param, kind))
        .or_else(|| try_log_arg_tcb(*op, lhs, rhs, x, x_dom, param, kind))
        .or_else(|| try_exp_poly_tcb(*op, lhs, rhs, x, x_dom, param))
        .or_else(|| try_trig_sub_tcb(*op, lhs, rhs, x, x_dom, param, kind))
        .or_else(|| try_exp_sub_tcb(*op, lhs, rhs, x, x_dom, param))
        .or_else(|| try_log_sub_tcb(*op, lhs, rhs, x, x_dom, param))
}

/// Independently evaluates `model` with quantifier `kind` at parameter value `p_val`.
pub(super) fn eval_vmodel_tcb(model: &VModel, kind: VQKind, p_val: &QuadSurd) -> Option<bool> {
    match model {
        VModel::PolySub {
            op,
            coeffs,
            pieces,
            inf_mult,
        } => eval_polysub_tcb(*op, coeffs, pieces, *inf_mult, kind, p_val),
        VModel::LogArgRel {
            op,
            base_num,
            base_den,
            exp_k,
            p_coeffs,
            q_coeffs,
            x_dom,
        } => eval_logarg_tcb(
            *op,
            base_num,
            base_den,
            *exp_k,
            p_coeffs,
            q_coeffs.as_deref(),
            x_dom,
            kind,
            p_val,
        ),
        VModel::HarmonicAbs {
            op,
            center,
            cos_c,
            sin_c,
            bound,
        } => eval_harm_abs_tcb(*op, center, cos_c, sin_c, bound, kind, p_val),
        VModel::HarmonicLin { op, c0, c1, c2 } => eval_harm_lin_tcb(*op, c0, c1, c2, kind, p_val),
    }
}

fn eval_polysub_tcb(
    op: RelOp,
    coeffs: &[UniPoly],
    pieces: &[VTIv],
    inf_mult: bool,
    kind: VQKind,
    p_val: &QuadSurd,
) -> Option<bool> {
    let f = eval_vec_tcb(coeffs, p_val)?;
    if matches!(kind, VQKind::Card(..) | VQKind::ExistsUnique) {
        if op != RelOp::Eq || inf_mult {
            return None;
        }
        return eval_card_tcb(&f, pieces, kind);
    }
    let mut pts = surd_roots_tcb(&f)?;
    for iv in pieces {
        if let Some((v, _)) = &iv.lo {
            pts.push(v.clone());
        }
        if let Some((v, _)) = &iv.hi {
            pts.push(v.clone());
        }
    }
    let pts = interval_roots::sorted_critical(pts)?;
    let samples = interval_scan::cell_samples(&pts)?;
    let (mut all, mut any) = (true, false);
    for t in pts.iter().chain(samples.iter()) {
        if pieces.iter().any(|iv| vtiv_has(iv, t) == Some(true)) {
            let h = rel_holds(op, eval_spoly_tcb(&f, t)?.sign_real().ok()?);
            all &= h;
            any |= h;
        }
    }
    Some(match kind {
        VQKind::ForAll => all,
        VQKind::Exists => any,
        VQKind::NotExists => !any,
        _ => return None,
    })
}

fn eval_card_tcb(f: &[QuadSurd], pieces: &[VTIv], kind: VQKind) -> Option<bool> {
    if f.iter().all(QuadSurd::is_zero) {
        let ne = pieces.iter().any(vtiv_nonempty);
        return Some(match kind {
            VQKind::ExistsUnique => false,
            VQKind::Card(cop, t) => rel_holds(
                cop,
                if ne {
                    Ordering::Greater
                } else {
                    0_usize.cmp(&t)
                },
            ),
            _ => return None,
        });
    }
    let roots = surd_roots_tcb(f)?;
    let mut cnt = 0_usize;
    for r in &roots {
        for iv in pieces {
            if vtiv_has(iv, r)? {
                cnt += 1;
            }
        }
    }
    Some(match kind {
        VQKind::ExistsUnique => cnt == 1,
        VQKind::Card(cop, t) => rel_holds(cop, cnt.cmp(&t)),
        _ => return None,
    })
}

#[allow(clippy::too_many_arguments)]
fn eval_logarg_tcb(
    op: RelOp,
    bn: &UniPoly,
    bd: &UniPoly,
    exp_k: i32,
    p_c: &[UniPoly],
    q_c: Option<&[UniPoly]>,
    x_dom: &VDomRange,
    kind: VQKind,
    p_val: &QuadSurd,
) -> Option<bool> {
    let bdv = bd.eval_surd(p_val).ok()?;
    if bdv.is_zero() {
        return Some(false);
    }
    let bv = bn.eval_surd(p_val).ok()?.checked_div(&bdv).ok()?;
    let one = QuadSurd::from_rat(&Rat::one());
    if bv.sign_real().ok()? != Ordering::Greater
        || interval_roots::compare_surds(&bv, &one)? == Ordering::Equal
    {
        return Some(false);
    }
    let eff = if interval_roots::compare_surds(&bv, &one)? == Ordering::Greater {
        op
    } else {
        flip_op(op)
    };
    let bk = spow_i32(&bv, exp_k)?;
    let pa = eval_vec_tcb(p_c, p_val)?;
    let qa = match q_c {
        Some(q) => Some(eval_vec_tcb(q, p_val)?),
        None => None,
    };
    let ra = sdiff_tcb(&pa, qa.as_deref(), &bk)?;
    logarg_grid_tcb(eff, &pa, qa.as_deref(), &ra, x_dom, kind)
}

fn logarg_grid_tcb(
    eff: RelOp,
    pa: &[QuadSurd],
    qa: Option<&[QuadSurd]>,
    ra: &[QuadSurd],
    x_dom: &VDomRange,
    kind: VQKind,
) -> Option<bool> {
    let mut pts = surd_roots_tcb(pa)?;
    pts.extend(surd_roots_tcb(ra)?);
    if let Some(q) = qa {
        pts.extend(surd_roots_tcb(q)?);
    }
    if let Some((l, _)) = &x_dom.lo {
        pts.push(QuadSurd::from_rat(l));
    }
    if let Some((h, _)) = &x_dom.hi {
        pts.push(QuadSurd::from_rat(h));
    }
    let pts = interval_roots::sorted_critical(pts)?;
    let samples = interval_scan::cell_samples(&pts)?;
    let (mut all, mut any) = (true, false);
    for xv in pts.iter().chain(samples.iter()) {
        if x_dom.contains_surd(xv)? {
            let p_ok = eval_spoly_tcb(pa, xv)?.sign_real().ok()? == Ordering::Greater;
            let q_ok = qa.is_none_or(|q| {
                eval_spoly_tcb(q, xv).and_then(|v| v.sign_real().ok()) == Some(Ordering::Greater)
            });
            let r_ok = rel_holds(eff, eval_spoly_tcb(ra, xv)?.sign_real().ok()?);
            let h = p_ok && q_ok && r_ok;
            all &= h;
            any |= h;
        }
    }
    Some(match kind {
        VQKind::ForAll => all,
        VQKind::Exists => any,
        VQKind::NotExists => !any,
        _ => return None,
    })
}
