//! Part C1 extended: Symmetric 2D quadratic systems (exact diagonal + off-diagonal
//! algebra) and symmetric parabola inequality uniqueness.
#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use crate::ast::{Expr, Interval, RelOp, SymbolId};
use crate::canon::surd::QuadSurd;
use crate::num::{Int, Rat};
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;

use super::cad::{Pred1D, Query1D, solve_query_1d};
use super::iff2d::eq_multipoly;
use super::num::{BiPoly, int_to_rat, rel_holds};
use super::parse::{VarDom, func_call_args};
use super::roots::{assemble_intervals, certified_roots, outer_samples, push_crit_poly};
use super::setop::Card;
use super::sys2d::{extract_tuple_from_binder, parse_2d_card_or_exists};
use super::sys2d_lp::{
    detect_param_2d, ineq_to_le_zero, try_2d_lp_unique, try_factorable_z2_diophantine,
};

pub(super) fn try_solve_ext(
    input: &Expr,
    opt_target: Option<&SymbolId>,
) -> Option<(SymbolId, Vec<Interval>)> {
    try_symmetric_quad_pair(input, opt_target)
        .or_else(|| try_symmetric_parabola_ineq_uniq(input, opt_target))
        .or_else(|| super::sys2d_sym::try_even_x_trig_or_rad_uniq(input, opt_target))
        .or_else(|| try_2d_lp_unique(input, opt_target))
        .or_else(|| try_factorable_z2_diophantine(input, opt_target))
}

fn try_symmetric_quad_pair(
    input: &Expr,
    opt_target: Option<&SymbolId>,
) -> Option<(SymbolId, Vec<Interval>)> {
    let (tuple, sys, op, target, _) = parse_2d_card_or_exists(input)?;
    if tuple.len() != 2 {
        return None;
    }
    let (x, y) = (&tuple[0], &tuple[1]);
    let Expr::System(eqs) = sys else { return None };
    if eqs.len() != 2 {
        return None;
    }
    let param = detect_param_2d(sys, x, y, opt_target)?;
    let (a_u, b_u, c_u) = extract_shifted_sym_quad(
        &eq_multipoly(&eqs[0])?,
        &eq_multipoly(&eqs[1])?,
        x,
        y,
        &param,
    )?;
    let (d_diag, d_off, crit) = sym_quad_discs_and_crit(&a_u, &b_u, &c_u)?;
    let eval_at = |pv: &QuadSurd| -> Option<bool> {
        let cnt = eval_sym_quad_count(&a_u, &b_u, &c_u, &d_diag, &d_off, pv)?;
        Some(rel_holds(op, cnt.cmp(&Card::Finite(target))))
    };
    let samples = outer_samples(&crit)?;
    let open_h = samples.iter().map(eval_at).collect::<Option<Vec<_>>>()?;
    let pt_h = crit.iter().map(eval_at).collect::<Option<Vec<_>>>()?;
    Some((param, assemble_intervals(&crit, &open_h, &pt_h)?))
}

fn sym_quad_discs_and_crit(
    a_u: &UniPoly,
    b_u: &UniPoly,
    c_u: &UniPoly,
) -> Option<(UniPoly, UniPoly, Vec<QuadSurd>)> {
    let bm1 = b_u.checked_sub(&UniPoly::one()).ok()?;
    let bp1 = b_u.checked_add(&UniPoly::one()).ok()?;
    let bm3 = b_u.checked_sub(&UniPoly::constant(int_to_rat(3))).ok()?;
    let four_ac = a_u
        .checked_mul(c_u)
        .ok()?
        .checked_scale(&Rat::from_i64(4))
        .ok()?;
    let d_diag = bm1.checked_mul(&bm1).ok()?.checked_sub(&four_ac).ok()?;
    let d_off = bp1.checked_mul(&bm3).ok()?.checked_sub(&four_ac).ok()?;
    let mut crit_polys = Vec::new();
    for p in [a_u, &bm1, &d_diag, &d_off] {
        push_crit_poly(&mut crit_polys, p.clone());
    }
    let mut crit = Vec::new();
    for cp in &crit_polys {
        crit.extend(certified_roots(cp)?);
    }
    Some((
        d_diag,
        d_off,
        super::super::ineq_extra::sorted_roots(crit).ok()?,
    ))
}

fn eval_sym_quad_count(
    a_u: &UniPoly,
    b_u: &UniPoly,
    c_u: &UniPoly,
    d_diag: &UniPoly,
    d_off: &UniPoly,
    pv: &QuadSurd,
) -> Option<Card> {
    if a_u.eval_surd(pv).ok()?.is_zero() {
        let bv = b_u.eval_surd(pv).ok()?;
        let cv = c_u.eval_surd(pv).ok()?;
        let b2_m1 = bv
            .checked_mul(&bv)
            .ok()?
            .checked_sub(&QuadSurd::from_rat(&Rat::one()))
            .ok()?;
        return Some(if !b2_m1.is_zero() {
            Card::Finite(1)
        } else if cv.is_zero() {
            Card::Infinite
        } else {
            Card::Finite(0)
        });
    }
    let diag_c = match d_diag.eval_surd(pv).ok()?.sign_real().ok()? {
        core::cmp::Ordering::Greater => 2usize,
        core::cmp::Ordering::Equal => 1,
        core::cmp::Ordering::Less => 0,
    };
    let off_c =
        usize::from(d_off.eval_surd(pv).ok()?.sign_real().ok()? == core::cmp::Ordering::Greater)
            * 2;
    Some(Card::Finite(diag_c + off_c))
}

fn extract_shifted_sym_quad(
    p0: &MultiPoly,
    p1: &MultiPoly,
    x: &SymbolId,
    y: &SymbolId,
    param: &SymbolId,
) -> Option<(UniPoly, UniPoly, UniPoly)> {
    let (f0, g0) = (
        extract_quad_fn(p0, x, y, param)?,
        extract_quad_fn(p1, y, x, param)?,
    );
    if f0 == g0 {
        return Some(f0);
    }
    let ((a0, b0, c0), (a1, b1, c1)) = (f0, g0);
    if a0 != a1 || a0.is_zero() {
        return None;
    }
    let two_a = a0.checked_scale(&Rat::from_i64(2)).ok()?;
    let (h_q, h_r) = b0.checked_div_rem(&two_a).ok()?;
    let (k_q, k_r) = b1.checked_div_rem(&two_a).ok()?;
    if !h_r.is_zero()
        || !k_r.is_zero()
        || h_q.degree().unwrap_or(0) > 0
        || k_q.degree().unwrap_or(0) > 0
    {
        return None;
    }
    let (h, k) = (h_q.coeff(0), k_q.coeff(0));
    let c0_s = c0
        .checked_sub(&a0.checked_scale(&h.checked_mul(&h).ok()?).ok()?)
        .ok()?
        .checked_add(&UniPoly::constant(k.clone()))
        .ok()?;
    let c1_s = c1
        .checked_sub(&a1.checked_scale(&k.checked_mul(&k).ok()?).ok()?)
        .ok()?
        .checked_add(&UniPoly::constant(h))
        .ok()?;
    (c0_s == c1_s).then_some((a0, UniPoly::zero(), c0_s))
}

fn extract_quad_fn(
    p: &MultiPoly,
    in_v: &SymbolId,
    out_v: &SymbolId,
    param: &SymbolId,
) -> Option<(UniPoly, UniPoly, UniPoly)> {
    if p.degree_in(out_v) != 1 || p.degree_in(in_v) > 2 {
        return None;
    }
    let cy = p.coeffs_in(out_v).get(&1)?.as_constant()?.clone();
    let rest = p
        .coeffs_in(out_v)
        .get(&0)?
        .checked_scale(&cy.neg_val().checked_recip().ok()?)
        .ok()?;
    let cs = rest.coeffs_in(in_v);
    let get = |k: u32| -> Option<UniPoly> {
        let m = cs.get(&k).cloned().unwrap_or_else(MultiPoly::zero);
        UniPoly::from_expr(&m.to_expr(), param).ok()?
    };
    Some((get(2)?, get(1)?, get(0)?))
}

fn try_symmetric_parabola_ineq_uniq(
    input: &Expr,
    opt_target: Option<&SymbolId>,
) -> Option<(SymbolId, Vec<Interval>)> {
    let [binder, sys] = func_call_args(input, "exists_uniq_rel", 2)? else {
        return None;
    };
    let tuple = extract_tuple_from_binder(binder)?;
    if tuple.len() != 2 {
        return None;
    }
    let (x, y) = (&tuple[0], &tuple[1]);
    let Expr::System(eqs) = sys else { return None };
    if eqs.len() != 2 {
        return None;
    }
    let param = detect_param_2d(sys, x, y, opt_target)?;
    let (q0, q1) = (ineq_to_le_zero(&eqs[0])?, ineq_to_le_zero(&eqs[1])?);
    if swap_xy_poly(&q0, x, y)? != q1 {
        return None;
    }
    let sum = q0.checked_add(&q1).ok()?;
    let (det2, det3) = conic_dets_in_param(&sum, x, y, &param)?;
    let a_u = UniPoly::from_expr(&sum.coeffs_in(x).get(&2)?.to_expr(), &param).ok()??;
    let q = Query1D::ForAll {
        dom: VarDom::const_iv(Some((Rat::zero(), true)), Some((Rat::zero(), true))),
        pred: Pred1D::And(vec![
            Pred1D::RatRel {
                op: RelOp::Gt,
                num: BiPoly::from_coeffs(vec![a_u]),
                den: BiPoly::one(),
            },
            Pred1D::RatRel {
                op: RelOp::Gt,
                num: BiPoly::from_coeffs(vec![det2]),
                den: BiPoly::one(),
            },
            Pred1D::RatRel {
                op: RelOp::Eq,
                num: BiPoly::from_coeffs(vec![det3]),
                den: BiPoly::one(),
            },
        ]),
    };
    Some((param, solve_query_1d(&VarDom::all_reals(), &q)?))
}

fn swap_xy_poly(poly: &MultiPoly, x: &SymbolId, y: &SymbolId) -> Option<MultiPoly> {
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

pub(super) fn conic_dets_in_param(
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
    sym3_dets(&a, &b, &c, &d, &e, &f)
}

fn sym3_dets(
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
