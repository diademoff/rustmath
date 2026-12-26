//! Independent TCB verifier helper for 2D algebraic, cubic, radical, and
//! absolute-value elimination (`card_set` / `exists_rel` / `exists_uniq_rel`).
//!
//! Strict TCB boundary: independent polynomial, surd, and exact-eval verification only.
#![forbid(unsafe_code)]

use crate::ast::{Confidence, Expr, FuncKind, RelOp, Step, SymbolId, VerifyFailure};
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::rational::extract_multivar_rational;
use crate::poly::unipoly::UniPoly;

use super::super::obligations::VerificationContext;
use super::super::sturm;
use super::cad::{
    VPred1D, VQuery1D, v_collect_pred_bps, v_emit_crit, v_eval_pred_1d, v_verify_query_1d,
    verify_over_domain,
};
use super::num::{VBiPoly, push_crit, v_rel_holds};
use super::parse::VVarDom;
use super::pred::v_parse_rat_pred;
use super::setop::VCard;
use super::subst::{v_eq_multipoly, v_replace_exact, v_solve_linear_var, v_subst};
use super::sys2d::{v_find_param, v_parse_2d_card};

pub(super) fn try_v_2d_elim(
    ctx: &VerificationContext<'_>,
    step: &Step,
    expr: &Expr,
    p_dom: &VVarDom,
    exp_p: Option<&SymbolId>,
) -> Option<Result<Confidence, VerifyFailure>> {
    let (tuple, sys, op, target, is_ex) = v_parse_2d_card(expr)?;
    let Expr::System(eqs) = sys else { return None };
    if tuple.len() != 2 || eqs.len() != 2 {
        return None;
    }
    let (x, y) = (&tuple[0], &tuple[1]);
    let param = v_find_param(sys, &tuple, &SymbolId::new("__vn"), exp_p, ctx.target_var)?;
    try_v_lin_sub_elim(ctx, step, eqs, x, y, &param, p_dom, op, target, is_ex)
        .or_else(|| try_v_abs_sqrt_elim(ctx, step, eqs, x, y, &param, p_dom, op, target, is_ex))
}

#[allow(clippy::too_many_arguments)]
fn try_v_lin_sub_elim(
    ctx: &VerificationContext<'_>,
    step: &Step,
    eqs: &[Expr],
    x: &SymbolId,
    y: &SymbolId,
    param: &SymbolId,
    p_dom: &VVarDom,
    op: RelOp,
    target: usize,
    is_ex: bool,
) -> Option<Result<Confidence, VerifyFailure>> {
    let (p0, p1) = (v_eq_multipoly(&eqs[0])?, v_eq_multipoly(&eqs[1])?);
    for (lp, op_p) in [(&p0, &p1), (&p1, &p0)] {
        for (ev, kv) in [(y, x), (x, y)] {
            let Some((ve, den)) = v_solve_linear_var(lp, ev) else {
                continue;
            };
            // C y + B = 0 is equivalent to y = -B/C only off C = 0.
            // If B can vanish there too, try another pivot instead.
            if den.as_constant().is_none()
                && lp
                    .coeffs_in(ev)
                    .get(&0)
                    .and_then(MultiPoly::as_constant)
                    .is_none()
            {
                continue;
            }
            let sub = v_subst(&op_p.to_expr(), ev, &ve);
            if let Some(pred) = v_parse_rat_pred(RelOp::Eq, &sub, &Expr::int(0), kv, param) {
                let nz = v_parse_rat_pred(RelOp::Neq, &den.to_expr(), &Expr::int(0), kv, param)?;
                let full = VPred1D::And(vec![pred, nz]);
                let q = if is_ex {
                    VQuery1D::Exists {
                        dom: VVarDom::all_reals(),
                        pred: full,
                    }
                } else {
                    VQuery1D::CardCmp {
                        dom: VVarDom::all_reals(),
                        pred: full,
                        op,
                        target,
                    }
                };
                return Some(v_verify_query_1d(ctx, step, param, p_dom, &q));
            }
            if den.as_constant().is_some()
                && let Ok(Some((num_mp, _))) = extract_multivar_rational(&sub)
                && let Some(bp) = VBiPoly::from_multi(&num_mp, kv, param)
                && bp.deg_x() == Some(3)
            {
                return Some(verify_v_cubic_card(
                    ctx, step, &bp, param, p_dom, op, target,
                ));
            }
        }
    }
    None
}

fn verify_v_cubic_card(
    ctx: &VerificationContext<'_>,
    step: &Step,
    bp: &VBiPoly,
    param: &SymbolId,
    p_dom: &VVarDom,
    op: RelOp,
    target: usize,
) -> Result<Confidence, VerifyFailure> {
    let fail = super::claim::mismatch_failure(&step.obligation);
    let (a, b, c, d) = (bp.coeff(3), bp.coeff(2), bp.coeff(1), bp.coeff(0));
    let mut crit_p = Vec::new();
    push_crit(&mut crit_p, a.clone());
    let disc = v_cubic_disc(&a, &b, &c, &d).ok_or_else(|| fail.clone())?;
    push_crit(&mut crit_p, disc.clone());
    // The discriminant of the derivative vanishes precisely at a stationary
    // inflection point. Combined with a repeated root this detects a triple root.
    let derivative_disc = bp_derivative(bp)
        .and_then(|q| q.disc_quad())
        .ok_or_else(|| fail.clone())?;
    if disc.is_zero() {
        push_crit(&mut crit_p, derivative_disc.clone());
    }
    verify_over_domain(ctx, step, param, p_dom, crit_p, |pv| {
        let cs = bp.eval_param(pv)?;
        let cnt = if cs.is_empty() {
            VCard::Infinite
        } else if cs.iter().all(|c| c.b().is_zero()) {
            let uni = UniPoly::from_coeffs(cs.iter().map(|s| s.a().clone()).collect()).ok()?;
            VCard::Finite(sturm::real_root_count(&uni).ok()?)
        } else if cs.len() <= 3 {
            super::roots::v_rational_rel_set(
                &cs,
                &[crate::canon::surd::QuadSurd::from_rat(&Rat::one())],
                RelOp::Eq,
            )?
            .card()?
        } else {
            use core::cmp::Ordering::*;
            VCard::Finite(match disc.eval_surd(pv).ok()?.sign_real().ok()? {
                Less => 1,
                Greater => 3,
                Equal => 1 + usize::from(!derivative_disc.eval_surd(pv).ok()?.is_zero()),
            })
        };
        Some(v_rel_holds(op, cnt.cmp(&VCard::Finite(target))))
    })
}

fn bp_derivative(bp: &VBiPoly) -> Option<VBiPoly> {
    Some(VBiPoly::from_coeffs(vec![
        bp.coeff(1),
        bp.coeff(2).checked_scale(&Rat::from_i64(2)).ok()?,
        bp.coeff(3).checked_scale(&Rat::from_i64(3)).ok()?,
    ]))
}

fn v_cubic_disc(a: &UniPoly, b: &UniPoly, c: &UniPoly, d: &UniPoly) -> Option<UniPoly> {
    let t1 = a
        .checked_mul(b)
        .ok()?
        .checked_mul(c)
        .ok()?
        .checked_mul(d)
        .ok()?
        .checked_scale(&Rat::from_i64(18))
        .ok()?;
    let t2 = b
        .checked_mul(b)
        .ok()?
        .checked_mul(b)
        .ok()?
        .checked_mul(d)
        .ok()?
        .checked_scale(&Rat::from_i64(4))
        .ok()?;
    let t3 = b
        .checked_mul(b)
        .ok()?
        .checked_mul(c)
        .ok()?
        .checked_mul(c)
        .ok()?;
    let t4 = a
        .checked_mul(c)
        .ok()?
        .checked_mul(c)
        .ok()?
        .checked_mul(c)
        .ok()?
        .checked_scale(&Rat::from_i64(4))
        .ok()?;
    let t5 = a
        .checked_mul(a)
        .ok()?
        .checked_mul(d)
        .ok()?
        .checked_mul(d)
        .ok()?
        .checked_scale(&Rat::from_i64(27))
        .ok()?;
    t1.checked_sub(&t2)
        .ok()?
        .checked_add(&t3)
        .ok()?
        .checked_sub(&t4)
        .ok()?
        .checked_sub(&t5)
        .ok()
}

#[allow(clippy::too_many_arguments)]
fn try_v_abs_sqrt_elim(
    ctx: &VerificationContext<'_>,
    step: &Step,
    eqs: &[Expr],
    x: &SymbolId,
    y: &SymbolId,
    param: &SymbolId,
    p_dom: &VVarDom,
    op: RelOp,
    target: usize,
    is_ex: bool,
) -> Option<Result<Confidence, VerifyFailure>> {
    for (idx, oi) in [(0, 1), (1, 0)] {
        if let Expr::Rel(RelOp::Eq, l, r) = &eqs[idx]
            && l.as_ref() == &Expr::Symbol(y.clone())
            && r.as_ref() == &Expr::func(FuncKind::Sqrt, vec![Expr::Symbol(x.clone())])
        {
            let Expr::Rel(RelOp::Eq, sl, sr) = v_subst(
                &eqs[oi],
                x,
                &Expr::pow(Expr::Symbol(y.clone()), Expr::int(2)),
            ) else {
                return None;
            };
            let pred = v_parse_rat_pred(RelOp::Eq, &sl, &sr, y, param)?;
            let dom = VVarDom::const_iv(Some((Rat::zero(), true)), None);
            let q = if is_ex {
                VQuery1D::Exists { dom, pred }
            } else {
                VQuery1D::CardCmp {
                    dom,
                    pred,
                    op,
                    target,
                }
            };
            return Some(v_verify_query_1d(ctx, step, param, p_dom, &q));
        }
        if let Some(res) = try_v_abs_var_elim(
            ctx, step, &eqs[idx], &eqs[oi], x, y, param, p_dom, op, target,
        ) {
            return Some(res);
        }
    }
    None
}

#[allow(clippy::too_many_arguments)]
fn try_v_abs_var_elim(
    ctx: &VerificationContext<'_>,
    step: &Step,
    abs_eq: &Expr,
    poly_eq: &Expr,
    x: &SymbolId,
    y: &SymbolId,
    param: &SymbolId,
    p_dom: &VVarDom,
    op: RelOp,
    target: usize,
) -> Option<Result<Confidence, VerifyFailure>> {
    let other_mp = v_eq_multipoly(poly_eq)?;
    let Expr::Rel(RelOp::Eq, al, ar) = abs_eq else {
        return None;
    };
    let diff = Expr::add(vec![
        al.as_ref().clone(),
        Expr::mul(vec![Expr::int(-1), ar.as_ref().clone()]),
    ]);
    for (av, fv) in [(y, x), (x, y)] {
        let Some(t_e) = extract_v_abs_lin(&diff, av) else {
            continue;
        };
        let p_pos = VPred1D::And(vec![
            v_parse_rat_pred(RelOp::Ge, &t_e, &Expr::int(0), fv, param)?,
            v_parse_rat_pred(
                RelOp::Eq,
                &v_subst(&other_mp.to_expr(), av, &t_e),
                &Expr::int(0),
                fv,
                param,
            )?,
        ]);
        let p_neg = VPred1D::And(vec![
            v_parse_rat_pred(RelOp::Gt, &t_e, &Expr::int(0), fv, param)?,
            v_parse_rat_pred(
                RelOp::Eq,
                &v_subst(
                    &other_mp.to_expr(),
                    av,
                    &Expr::mul(vec![Expr::int(-1), t_e.clone()]),
                ),
                &Expr::int(0),
                fv,
                param,
            )?,
        ]);
        return verify_v_sum_card(ctx, step, &p_pos, &p_neg, param, p_dom, op, target);
    }
    None
}

fn extract_v_abs_lin(diff: &Expr, av: &SymbolId) -> Option<Expr> {
    let tgt = Expr::func(FuncKind::Abs, vec![Expr::Symbol(av.clone())]);
    let t_sym = SymbolId::new("__vav");
    let mp =
        MultiPoly::from_expr(&v_replace_exact(diff, &tgt, &Expr::Symbol(t_sym.clone()))).ok()??;
    if mp.degree_in(av) != 0 || mp.degree_in(&t_sym) != 1 {
        return None;
    }
    let (t_e, den) = v_solve_linear_var(&mp, &t_sym)?;
    den.as_constant().is_some().then_some(t_e)
}

#[allow(clippy::too_many_arguments)]
fn verify_v_sum_card(
    ctx: &VerificationContext<'_>,
    step: &Step,
    p_pos: &VPred1D,
    p_neg: &VPred1D,
    param: &SymbolId,
    p_dom: &VVarDom,
    op: RelOp,
    target: usize,
) -> Option<Result<Confidence, VerifyFailure>> {
    let (mut bps, mut crit_p) = (Vec::new(), Vec::new());
    v_collect_pred_bps(p_pos, &mut bps);
    v_collect_pred_bps(p_neg, &mut bps);
    v_emit_crit(&bps, &[], &mut crit_p)?;
    Some(verify_over_domain(ctx, step, param, p_dom, crit_p, |pv| {
        let sum = match (
            v_eval_pred_1d(p_pos, pv)?.card()?,
            v_eval_pred_1d(p_neg, pv)?.card()?,
        ) {
            (VCard::Finite(a), VCard::Finite(b)) => VCard::Finite(a + b),
            _ => VCard::Infinite,
        };
        Some(v_rel_holds(op, sum.cmp(&VCard::Finite(target))))
    }))
}
