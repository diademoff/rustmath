//! Independent TCB verifier for Part C1 extended: symmetric 2D quadratic systems
//! and symmetric parabola inequality uniqueness.
//!
//! Strict TCB boundary: independent polynomial, surd, and exact-eval verification only.
#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use crate::ast::{Confidence, Expr, RelOp, Step, SymbolId, VerifyFailure};
use crate::canon::surd::QuadSurd;
use crate::num::{Int, Rat};
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;

use super::super::obligations::VerificationContext;
use super::cad::{VPred1D, VQuery1D, v_verify_query_1d};
use super::claim::verify_oracle_against_claimed;
use super::num::{VBiPoly, push_crit, v_int_to_rat, v_rel_holds};
use super::parse::{VVarDom, v_func_args};
use super::setop::VCard;
use super::subst::v_eq_multipoly;
use super::sys2d::{v_extract_tuple, v_find_param, v_parse_2d_card};

pub(super) fn try_verify_ext(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Option<Result<Confidence, VerifyFailure>> {
    try_v_sym_quad_pair(ctx, step)
        .or_else(|| try_v_sym_parabola_ineq(ctx, step))
        .or_else(|| super::sys2d_sym::try_v_even_x_uniq(ctx, step))
        .or_else(|| super::sys2d_lp::try_verify_lp_or_z2(ctx, step))
}

fn try_v_sym_quad_pair(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Option<Result<Confidence, VerifyFailure>> {
    let (tuple, sys, op, target, _) = v_parse_2d_card(ctx.original_problem)?;
    let Expr::System(eqs) = sys else { return None };
    if tuple.len() != 2 || eqs.len() != 2 {
        return None;
    }
    let (x, y) = (&tuple[0], &tuple[1]);
    let param = v_find_param(sys, &tuple, &SymbolId::new("__vn"), None, ctx.target_var)?;
    let (a_u, b_u, c_u) = v_extract_sym_quad(
        &v_eq_multipoly(&eqs[0])?,
        &v_eq_multipoly(&eqs[1])?,
        x,
        y,
        &param,
    )?;
    let bm1 = b_u.checked_sub(&UniPoly::one()).ok()?;
    let bp1 = b_u.checked_add(&UniPoly::one()).ok()?;
    let bm3 = b_u.checked_sub(&UniPoly::constant(v_int_to_rat(3))).ok()?;
    let four_ac = a_u
        .checked_mul(&c_u)
        .ok()?
        .checked_scale(&Rat::from_i64(4))
        .ok()?;
    let d_diag = bm1.checked_mul(&bm1).ok()?.checked_sub(&four_ac).ok()?;
    let d_off = bp1.checked_mul(&bm3).ok()?.checked_sub(&four_ac).ok()?;
    let mut crit_p = Vec::new();
    for p in [&a_u, &bm1, &d_diag, &d_off] {
        push_crit(&mut crit_p, p.clone());
    }
    Some(verify_oracle_against_claimed(
        ctx,
        step,
        &param,
        false,
        &crit_p,
        |pv| {
            let cnt = eval_v_sym_count(&a_u, &b_u, &c_u, &d_diag, &d_off, pv)?;
            Some(v_rel_holds(op, cnt.cmp(&VCard::Finite(target))))
        },
    ))
}

fn eval_v_sym_count(
    a: &UniPoly,
    b: &UniPoly,
    c: &UniPoly,
    dd: &UniPoly,
    doff: &UniPoly,
    pv: &QuadSurd,
) -> Option<VCard> {
    if a.eval_surd(pv).ok()?.is_zero() {
        let (bv, cv) = (b.eval_surd(pv).ok()?, c.eval_surd(pv).ok()?);
        let b2m1 = bv
            .checked_mul(&bv)
            .ok()?
            .checked_sub(&QuadSurd::from_rat(&Rat::one()))
            .ok()?;
        return Some(if !b2m1.is_zero() {
            VCard::Finite(1)
        } else if cv.is_zero() {
            VCard::Infinite
        } else {
            VCard::Finite(0)
        });
    }
    let dc = match dd.eval_surd(pv).ok()?.sign_real().ok()? {
        core::cmp::Ordering::Greater => 2usize,
        core::cmp::Ordering::Equal => 1,
        core::cmp::Ordering::Less => 0,
    };
    let oc =
        usize::from(doff.eval_surd(pv).ok()?.sign_real().ok()? == core::cmp::Ordering::Greater) * 2;
    Some(VCard::Finite(dc + oc))
}

fn v_extract_sym_quad(
    p0: &MultiPoly,
    p1: &MultiPoly,
    x: &SymbolId,
    y: &SymbolId,
    param: &SymbolId,
) -> Option<(UniPoly, UniPoly, UniPoly)> {
    let (f0, g0) = (v_quad_fn(p0, x, y, param)?, v_quad_fn(p1, y, x, param)?);
    if f0 == g0 {
        return Some(f0);
    }
    let ((a0, b0, c0), (a1, b1, c1)) = (f0, g0);
    if a0 != a1 || a0.is_zero() {
        return None;
    }
    let two_a = a0.checked_scale(&Rat::from_i64(2)).ok()?;
    let ((hq, hr), (kq, kr)) = (
        b0.checked_div_rem(&two_a).ok()?,
        b1.checked_div_rem(&two_a).ok()?,
    );
    if !hr.is_zero()
        || !kr.is_zero()
        || hq.degree().unwrap_or(0) > 0
        || kq.degree().unwrap_or(0) > 0
    {
        return None;
    }
    let (h, k) = (hq.coeff(0), kq.coeff(0));
    let c0s = c0
        .checked_sub(&a0.checked_scale(&h.checked_mul(&h).ok()?).ok()?)
        .ok()?
        .checked_add(&UniPoly::constant(k.clone()))
        .ok()?;
    let c1s = c1
        .checked_sub(&a1.checked_scale(&k.checked_mul(&k).ok()?).ok()?)
        .ok()?
        .checked_add(&UniPoly::constant(h))
        .ok()?;
    (c0s == c1s).then_some((a0, UniPoly::zero(), c0s))
}

fn v_quad_fn(
    p: &MultiPoly,
    iv: &SymbolId,
    ov: &SymbolId,
    param: &SymbolId,
) -> Option<(UniPoly, UniPoly, UniPoly)> {
    if p.degree_in(ov) != 1 || p.degree_in(iv) > 2 {
        return None;
    }
    let cy = p.coeffs_in(ov).get(&1)?.as_constant()?.clone();
    let rest = p
        .coeffs_in(ov)
        .get(&0)?
        .checked_scale(&cy.neg_val().checked_recip().ok()?)
        .ok()?;
    let cs = rest.coeffs_in(iv);
    let get = |k: u32| {
        UniPoly::from_expr(
            &cs.get(&k)
                .cloned()
                .unwrap_or_else(MultiPoly::zero)
                .to_expr(),
            param,
        )
        .ok()
        .flatten()
    };
    Some((get(2)?, get(1)?, get(0)?))
}

fn try_v_sym_parabola_ineq(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Option<Result<Confidence, VerifyFailure>> {
    let [binder, sys] = v_func_args(ctx.original_problem, "exists_uniq_rel", 2)? else {
        return None;
    };
    let tuple = v_extract_tuple(binder)?;
    let Expr::System(eqs) = sys else { return None };
    if tuple.len() != 2 || eqs.len() != 2 {
        return None;
    }
    let (x, y) = (&tuple[0], &tuple[1]);
    let param = v_find_param(sys, &tuple, &SymbolId::new("__vn"), None, ctx.target_var)?;
    let (q0, q1) = (
        super::sys2d_lp::v_ineq_to_le_zero(&eqs[0])?,
        super::sys2d_lp::v_ineq_to_le_zero(&eqs[1])?,
    );
    if v_swap_xy(&q0, x, y)? != q1 {
        return None;
    }
    let sum = q0.checked_add(&q1).ok()?;
    let (det2, det3) = v_conic_dets(&sum, x, y, &param)?;
    let a_u = UniPoly::from_expr(&sum.coeffs_in(x).get(&2)?.to_expr(), &param).ok()??;
    let q = VQuery1D::ForAll {
        dom: VVarDom::const_iv(Some((Rat::zero(), true)), Some((Rat::zero(), true))),
        pred: VPred1D::And(vec![
            VPred1D::RatRel {
                op: RelOp::Gt,
                num: VBiPoly::from_coeffs(vec![a_u]),
                den: VBiPoly::one(),
            },
            VPred1D::RatRel {
                op: RelOp::Gt,
                num: VBiPoly::from_coeffs(vec![det2]),
                den: VBiPoly::one(),
            },
            VPred1D::RatRel {
                op: RelOp::Eq,
                num: VBiPoly::from_coeffs(vec![det3]),
                den: VBiPoly::one(),
            },
        ]),
    };
    Some(v_verify_query_1d(
        ctx,
        step,
        &param,
        &VVarDom::all_reals(),
        &q,
    ))
}

fn v_swap_xy(poly: &MultiPoly, x: &SymbolId, y: &SymbolId) -> Option<MultiPoly> {
    let mut terms = BTreeMap::new();
    for (mon, c) in poly.terms() {
        let mut nm = mon.clone();
        let (ex, ey) = (nm.remove(x), nm.remove(y));
        if let Some(v) = ey {
            nm.insert(x.clone(), v);
        }
        if let Some(v) = ex {
            nm.insert(y.clone(), v);
        }
        terms.insert(nm, c.clone());
    }
    MultiPoly::from_terms(terms).ok()
}

pub(super) fn v_conic_dets(
    poly: &MultiPoly,
    x: &SymbolId,
    y: &SymbolId,
    param: &SymbolId,
) -> Option<(UniPoly, UniPoly)> {
    if poly
        .terms()
        .keys()
        .any(|m| m.get(x).copied().unwrap_or(0) + m.get(y).copied().unwrap_or(0) > 2)
    {
        return None;
    }
    let half = Rat::new(Int::one(), Int::from_i64(2)).ok()?;
    let g = |ex: u32, ey: u32| -> Option<UniPoly> {
        let m = poly
            .coeffs_in(x)
            .get(&ex)
            .cloned()
            .unwrap_or_else(MultiPoly::zero)
            .coeffs_in(y)
            .get(&ey)
            .cloned()
            .unwrap_or_else(MultiPoly::zero);
        UniPoly::from_expr(&m.to_expr(), param).ok()?
    };
    let (a, b, c) = (g(2, 0)?, g(1, 1)?.checked_scale(&half).ok()?, g(0, 2)?);
    let (d, e, f) = (
        g(1, 0)?.checked_scale(&half).ok()?,
        g(0, 1)?.checked_scale(&half).ok()?,
        g(0, 0)?,
    );
    v_sym3_dets(&a, &b, &c, &d, &e, &f)
}

fn v_sym3_dets(
    a: &UniPoly,
    b: &UniPoly,
    c: &UniPoly,
    d: &UniPoly,
    e: &UniPoly,
    f: &UniPoly,
) -> Option<(UniPoly, UniPoly)> {
    let det2 = a
        .checked_mul(c)
        .ok()?
        .checked_sub(&b.checked_mul(b).ok()?)
        .ok()?;
    let t1 = a
        .checked_mul(
            &c.checked_mul(f)
                .ok()?
                .checked_sub(&e.checked_mul(e).ok()?)
                .ok()?,
        )
        .ok()?;
    let t2 = b
        .checked_mul(
            &b.checked_mul(f)
                .ok()?
                .checked_sub(&d.checked_mul(e).ok()?)
                .ok()?,
        )
        .ok()?;
    let t3 = d
        .checked_mul(
            &b.checked_mul(e)
                .ok()?
                .checked_sub(&c.checked_mul(d).ok()?)
                .ok()?,
        )
        .ok()?;
    Some((det2, t1.checked_sub(&t2).ok()?.checked_add(&t3).ok()?))
}
