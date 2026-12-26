//! Independent TCB verifier for O8 (Vieta opt) and 1D polynomial closed-interval opt.
#![forbid(unsafe_code)]

use core::cmp::Ordering;
use std::collections::BTreeSet;

use crate::ast::{Endpoint, Expr, Interval, RelOp, SymbolId};
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;

use super::common::{
    v_cmp, v_const_eq, v_diff, v_func_args, v_poly_c1, v_poly_c2, v_quad_roots_rat,
    v_solve_quad_ineq, v_sub_one,
};
use super::opt_v::VOptKind;

pub(super) fn check_vieta_opt(problem: &Expr, claimed: &Expr) -> bool {
    let Some([target, cond]) = v_func_args(problem, "eval_where", 2) else {
        return false;
    };
    let Some((param, s_poly, p_poly, is_diff)) = extract_vieta_v(cond) else {
        return false;
    };
    let Ok(disc) = (if is_diff {
        s_poly.checked_mul(&s_poly).and_then(|s2| {
            p_poly
                .checked_scale(&Rat::from_i64(4))
                .and_then(|p4| s2.checked_add(&p4))
        })
    } else {
        s_poly.checked_mul(&s_poly).and_then(|s2| {
            p_poly
                .checked_scale(&Rat::from_i64(4))
                .and_then(|p4| s2.checked_sub(&p4))
        })
    }) else {
        return false;
    };
    let Some(ivs) = v_solve_quad_ineq(&disc, RelOp::Ge) else {
        return false;
    };
    if ivs.len() != 1 {
        return false;
    }
    let iv = &ivs[0];
    if let (Some([o1, o2]), Some([c1, c2])) = (
        v_func_args(target, "tuple_expr", 2),
        v_func_args(claimed, "tuple_expr", 2),
    ) {
        return verify_vieta_item_v(o1, c1, &param, &s_poly, &p_poly, is_diff, iv)
            && verify_vieta_item_v(o2, c2, &param, &s_poly, &p_poly, is_diff, iv);
    }
    verify_vieta_item_v(target, claimed, &param, &s_poly, &p_poly, is_diff, iv)
}

fn extract_vieta_v(cond: &Expr) -> Option<(SymbolId, UniPoly, UniPoly, bool)> {
    if let Expr::Rel(RelOp::Eq, l, r) = cond
        && let Some(res) = extract_vieta_quad_v(l, r, cond)
    {
        return Some(res);
    }
    let Expr::System(items) = cond else {
        return None;
    };
    let eqs: Vec<&Expr> = items
        .iter()
        .filter(|e| matches!(e, Expr::Rel(RelOp::Eq, _, _)))
        .collect();
    if eqs.len() != 2 {
        return None;
    }
    for (un, vn) in [("x_1", "x_2"), ("x", "y")] {
        let (u, v) = (SymbolId::new(un), SymbolId::new(vn));
        let mut syms: BTreeSet<SymbolId> = eqs.iter().flat_map(|e| e.free_symbols()).collect();
        if !syms.remove(&u) || !syms.remove(&v) || syms.len() != 1 {
            continue;
        }
        let param = syms.into_iter().next()?;
        if let Some(res) = match_sp_v(eqs[0], eqs[1], &u, &v, &param)
            .or_else(|| match_sp_v(eqs[1], eqs[0], &u, &v, &param))
        {
            return Some((param, res.0, res.1, res.2));
        }
    }
    None
}

fn extract_vieta_quad_v(
    l: &Expr,
    r: &Expr,
    cond: &Expr,
) -> Option<(SymbolId, UniPoly, UniPoly, bool)> {
    let mp = MultiPoly::from_expr(&v_diff(l, r)).ok()??;
    let x = SymbolId::new("x");
    if mp.degree_in(&x) != 2 {
        return None;
    }
    let mut syms = cond.free_symbols();
    syms.remove(&x);
    if syms.len() != 1 {
        return None;
    }
    let a = syms.into_iter().next()?;
    let cs = mp.coeffs_in(&x);
    let ca = cs.get(&2)?.as_constant()?;
    if ca.is_zero() {
        return None;
    }
    let cb = cs
        .get(&1)
        .map(MultiPoly::to_expr)
        .unwrap_or_else(|| Expr::int(0));
    let cc = cs
        .get(&0)
        .map(MultiPoly::to_expr)
        .unwrap_or_else(|| Expr::int(0));
    let s = UniPoly::from_expr(&cb, &a)
        .ok()??
        .checked_scale(&ca.neg_val().checked_recip().ok()?)
        .ok()?;
    let p = UniPoly::from_expr(&cc, &a)
        .ok()??
        .checked_scale(&ca.checked_recip().ok()?)
        .ok()?;
    Some((a, s, p, false))
}

fn match_sp_v(
    el: &Expr,
    ep: &Expr,
    u: &SymbolId,
    v: &SymbolId,
    param: &SymbolId,
) -> Option<(UniPoly, UniPoly, bool)> {
    let (Expr::Rel(RelOp::Eq, l1, r1), Expr::Rel(RelOp::Eq, l2, r2)) = (el, ep) else {
        return None;
    };
    let (m1, m2) = (
        MultiPoly::from_expr(&v_diff(l1, r1)).ok()??,
        MultiPoly::from_expr(&v_diff(l2, r2)).ok()??,
    );
    let (cu, cv) = (v_poly_c1(&m1, u, 1), v_poly_c1(&m1, v, 1));
    if cu.is_zero() || (cu != cv && cu != cv.neg_val()) {
        return None;
    }
    let is_diff = cu == cv.neg_val();
    let rem1 = m1
        .checked_sub(&MultiPoly::var(u.clone()).checked_scale(&cu).ok()?)
        .ok()?
        .checked_sub(&MultiPoly::var(v.clone()).checked_scale(&cv).ok()?)
        .ok()?;
    let s = UniPoly::from_expr(&rem1.to_expr(), param)
        .ok()??
        .checked_scale(&cu.neg_val().checked_recip().ok()?)
        .ok()?;
    let cuv = v_poly_c2(&m2, u, v);
    if cuv.is_zero() {
        return None;
    }
    let uv = MultiPoly::var(u.clone())
        .checked_mul(&MultiPoly::var(v.clone()))
        .ok()?
        .checked_scale(&cuv)
        .ok()?;
    let p = UniPoly::from_expr(&m2.checked_sub(&uv).ok()?.to_expr(), param)
        .ok()??
        .checked_scale(&cuv.neg_val().checked_recip().ok()?)
        .ok()?;
    Some((s, p, is_diff))
}

fn verify_vieta_item_v(
    expr: &Expr,
    claimed: &Expr,
    param: &SymbolId,
    s_poly: &UniPoly,
    p_poly: &UniPoly,
    is_diff: bool,
    iv: &Interval,
) -> bool {
    let Expr::FuncCall {
        name,
        order: 0,
        args,
    } = expr
    else {
        return false;
    };
    let Some(kind) = VOptKind::from_name(name.as_str()) else {
        return false;
    };
    let [_, obj] = args.as_slice() else {
        return false;
    };
    if !is_sum_sq_expr_v(obj) {
        return false;
    }
    let Ok(two_p) = p_poly.checked_scale(&Rat::from_i64(2)) else {
        return false;
    };
    let Ok(poly) = (if is_diff {
        s_poly
            .checked_mul(s_poly)
            .and_then(|s2| s2.checked_add(&two_p))
    } else {
        s_poly
            .checked_mul(s_poly)
            .and_then(|s2| s2.checked_sub(&two_p))
    }) else {
        return false;
    };
    verify_quad_poly_opt(&poly, param, iv, kind, claimed)
}

fn is_sum_sq_expr_v(obj: &Expr) -> bool {
    let Ok(Some(obj_mp)) = MultiPoly::from_expr(obj) else {
        return false;
    };
    [
        (SymbolId::new("x_1"), SymbolId::new("x_2")),
        (SymbolId::new("x"), SymbolId::new("y")),
    ]
    .iter()
    .any(|(u, v)| {
        MultiPoly::var(u.clone())
            .checked_pow(2)
            .and_then(|a| {
                MultiPoly::var(v.clone())
                    .checked_pow(2)
                    .and_then(|b| a.checked_add(&b))
            })
            .is_ok_and(|t| t == obj_mp)
    })
}

pub(super) fn verify_quad_poly_opt(
    poly: &UniPoly,
    var: &SymbolId,
    iv: &Interval,
    kind: VOptKind,
    claimed: &Expr,
) -> bool {
    let Some(cands) = quad_poly_crit_cands_v(poly, iv) else {
        return false;
    };
    let pe = poly.to_expr(var);
    let (mut best_v, mut best_pts): (Option<Expr>, Vec<Expr>) = (None, Vec::new());
    for pt in cands {
        let v = v_sub_one(&pe, var, &pt);
        match &best_v {
            None => {
                best_v = Some(v);
                best_pts = vec![pt];
            }
            Some(bv) => {
                let Some(ord) = v_cmp(&v, bv) else {
                    return false;
                };
                if (kind.is_min() && ord == Ordering::Less)
                    || (!kind.is_min() && ord == Ordering::Greater)
                {
                    best_v = Some(v);
                    best_pts = vec![pt];
                } else if ord == Ordering::Equal && !best_pts.iter().any(|p| v_const_eq(p, &pt)) {
                    best_pts.push(pt);
                }
            }
        }
    }
    let Some(bv) = best_v else {
        return false;
    };
    match_opt_best_v(kind, &bv, &best_pts, claimed)
}

fn quad_poly_crit_cands_v(poly: &UniPoly, iv: &Interval) -> Option<Vec<Expr>> {
    if poly.degree().is_some_and(|d| d > 3) {
        return None;
    }
    let (Endpoint::Finite(lo), Endpoint::Finite(hi)) =
        (iv.lower().endpoint(), iv.upper().endpoint())
    else {
        return None;
    };
    let mut cands = vec![lo.clone(), hi.clone()];
    if let Ok(dp) = poly.derivative()
        && !dp.is_zero()
        && dp.degree().is_some_and(|d| d <= 2)
    {
        let a = if dp.degree() == Some(2) {
            dp.coeff(2)
        } else {
            Rat::zero()
        };
        if let Some(rts) = v_quad_roots_rat(&a, &dp.coeff(1), &dp.coeff(0)) {
            for r in rts {
                if v_cmp(&r, lo).is_some_and(|o| o != Ordering::Less)
                    && v_cmp(&r, hi).is_some_and(|o| o != Ordering::Greater)
                {
                    cands.push(r);
                }
            }
        }
    }
    Some(cands)
}

fn match_opt_best_v(kind: VOptKind, bv: &Expr, best_pts: &[Expr], claimed: &Expr) -> bool {
    if !kind.is_arg() {
        return v_const_eq(claimed, bv);
    }
    if best_pts.len() == 1 {
        return v_const_eq(claimed, &best_pts[0]);
    }
    let Expr::FuncCall {
        name,
        order: 0,
        args,
    } = claimed
    else {
        return false;
    };
    name.as_str() == "set_list"
        && args.len() == best_pts.len()
        && best_pts
            .iter()
            .all(|p| args.iter().any(|a| v_const_eq(a, p)))
}
