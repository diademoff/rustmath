//! Parametric Vieta optimization solver (O8) and 1D polynomial closed-interval opt.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{Endpoint, Expr, Interval, MethodId, RelOp, Report, Solution, SymbolId};
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;

use super::super::alg_eq::real_roots;
use super::build_expr_sol;
use super::common::{
    clean, diff_expr, exact_cmp, exact_eq, func_args, poly_coeff_1, poly_coeff_2, solve_poly_ineq,
    sub_one,
};
use super::opt::OptKind;

/// O8: Vieta / symmetric quadratic optimization (`[39]`, `[142]`, `[212]`).
pub(super) fn try_solve_vieta_opt(input: &Expr) -> Option<(Solution, Report)> {
    let [target, cond] = func_args(input, "eval_where", 2)? else {
        return None;
    };
    let (param, s_poly, p_poly, is_diff) = extract_vieta_cond(cond)?;
    let disc = if is_diff {
        s_poly
            .checked_mul(&s_poly)
            .ok()?
            .checked_add(&p_poly.checked_scale(&Rat::from_i64(4)).ok()?)
            .ok()?
    } else {
        s_poly
            .checked_mul(&s_poly)
            .ok()?
            .checked_sub(&p_poly.checked_scale(&Rat::from_i64(4)).ok()?)
            .ok()?
    };
    let ivs = solve_poly_ineq(&disc, RelOp::Ge)?;
    if ivs.len() != 1 {
        return None;
    }
    let iv = &ivs[0];
    if let Some([o1, o2]) = func_args(target, "tuple_expr", 2) {
        let (v1, w1) = eval_vieta_opt_item(o1, &param, &s_poly, &p_poly, is_diff, iv)?;
        let (v2, w2) = eval_vieta_opt_item(o2, &param, &s_poly, &p_poly, is_diff, iv)?;
        let tup = Expr::func_call(SymbolId::new("tuple_expr"), 0, vec![v1, v2]);
        return build_expr_sol(
            input,
            tup,
            vec![w1, w2],
            "param_v43_sys_deriv_expr",
            MethodId::FunctionAnalyze,
        );
    }
    let (v, w) = eval_vieta_opt_item(target, &param, &s_poly, &p_poly, is_diff, iv)?;
    build_expr_sol(
        input,
        v,
        vec![w],
        "param_v43_sys_deriv_expr",
        MethodId::FunctionAnalyze,
    )
}

fn extract_vieta_cond(cond: &Expr) -> Option<(SymbolId, UniPoly, UniPoly, bool)> {
    if let Expr::Rel(RelOp::Eq, l, r) = cond
        && let Some(res) = extract_vieta_quad_eq(l, r, cond)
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
    for (u_name, v_name) in [("x_1", "x_2"), ("x", "y")] {
        let (u, v) = (SymbolId::new(u_name), SymbolId::new(v_name));
        let mut syms: std::collections::BTreeSet<SymbolId> =
            eqs.iter().flat_map(|e| e.free_symbols()).collect();
        if !syms.remove(&u) || !syms.remove(&v) || syms.len() != 1 {
            continue;
        }
        let param = syms.into_iter().next()?;
        if let Some((s, p, is_diff)) = match_sp_pair(eqs[0], eqs[1], &u, &v, &param)
            .or_else(|| match_sp_pair(eqs[1], eqs[0], &u, &v, &param))
        {
            return Some((param, s, p, is_diff));
        }
    }
    None
}

fn extract_vieta_quad_eq(
    l: &Expr,
    r: &Expr,
    cond: &Expr,
) -> Option<(SymbolId, UniPoly, UniPoly, bool)> {
    let mp = MultiPoly::from_expr(&diff_expr(l, r)).ok()??;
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
    let coeffs = mp.coeffs_in(&x);
    let ca = coeffs.get(&2)?.as_constant()?;
    if ca.is_zero() {
        return None;
    }
    let cb = coeffs
        .get(&1)
        .map(MultiPoly::to_expr)
        .unwrap_or_else(|| Expr::int(0));
    let cc = coeffs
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

fn match_sp_pair(
    eq_lin: &Expr,
    eq_prod: &Expr,
    u: &SymbolId,
    v: &SymbolId,
    param: &SymbolId,
) -> Option<(UniPoly, UniPoly, bool)> {
    let (Expr::Rel(RelOp::Eq, l1, r1), Expr::Rel(RelOp::Eq, l2, r2)) = (eq_lin, eq_prod) else {
        return None;
    };
    let m1 = MultiPoly::from_expr(&diff_expr(l1, r1)).ok()??;
    let m2 = MultiPoly::from_expr(&diff_expr(l2, r2)).ok()??;
    let cu = poly_coeff_1(&m1, u, 1);
    let cv = poly_coeff_1(&m1, v, 1);
    if cu.is_zero() || (cu != cv && cu != cv.neg_val()) {
        return None;
    }
    let is_diff = cu == cv.neg_val();
    let rem1 = m1
        .checked_sub(&MultiPoly::var(u.clone()).checked_scale(&cu).ok()?)
        .ok()?
        .checked_sub(&MultiPoly::var(v.clone()).checked_scale(&cv).ok()?)
        .ok()?;
    let s_poly = UniPoly::from_expr(&rem1.to_expr(), param)
        .ok()??
        .checked_scale(&cu.neg_val().checked_recip().ok()?)
        .ok()?;
    let cuv = poly_coeff_2(&m2, u, v);
    if cuv.is_zero() {
        return None;
    }
    let uv_term = MultiPoly::var(u.clone())
        .checked_mul(&MultiPoly::var(v.clone()))
        .ok()?
        .checked_scale(&cuv)
        .ok()?;
    let rem2 = m2.checked_sub(&uv_term).ok()?;
    let p_poly = UniPoly::from_expr(&rem2.to_expr(), param)
        .ok()??
        .checked_scale(&cuv.neg_val().checked_recip().ok()?)
        .ok()?;
    Some((s_poly, p_poly, is_diff))
}

fn eval_vieta_opt_item(
    expr: &Expr,
    param: &SymbolId,
    s_poly: &UniPoly,
    p_poly: &UniPoly,
    is_diff: bool,
    iv: &Interval,
) -> Option<(Expr, Expr)> {
    let Expr::FuncCall {
        name,
        order: 0,
        args,
    } = expr
    else {
        return None;
    };
    let kind = OptKind::from_name(name.as_str())?;
    let [spec, obj] = args.as_slice() else {
        return None;
    };
    let spec_ok = spec == &Expr::Symbol(param.clone())
        || matches!(func_args(spec, "set_in", 2), Some([Expr::Symbol(v), s]) if v == param && func_args(s, "set_R", 1).is_some());
    if !spec_ok {
        return None;
    }
    let obj_mp = MultiPoly::from_expr(obj).ok()??;
    let is_sum_sq = [
        (SymbolId::new("x_1"), SymbolId::new("x_2")),
        (SymbolId::new("x"), SymbolId::new("y")),
    ]
    .iter()
    .any(|(u, v)| {
        let sq = MultiPoly::var(u.clone()).checked_pow(2).and_then(|a| {
            MultiPoly::var(v.clone())
                .checked_pow(2)
                .and_then(|b| a.checked_add(&b))
        });
        sq.is_ok_and(|target| target == obj_mp)
    });
    if !is_sum_sq {
        return None;
    }
    let two_p = p_poly.checked_scale(&Rat::from_i64(2)).ok()?;
    let obj_poly = if is_diff {
        s_poly.checked_mul(s_poly).ok()?.checked_add(&two_p).ok()?
    } else {
        s_poly.checked_mul(s_poly).ok()?.checked_sub(&two_p).ok()?
    };
    opt_unipoly_on_closed(&obj_poly, iv, kind)
}

pub(super) fn opt_unipoly_on_closed(
    poly: &UniPoly,
    iv: &Interval,
    kind: OptKind,
) -> Option<(Expr, Expr)> {
    let cands = collect_poly_crit_cands(poly, iv)?;
    let var = SymbolId::new("__t");
    let p_expr = poly.to_expr(&var);
    let (mut best_v, mut best_pts): (Option<Expr>, Vec<Expr>) = (None, Vec::new());
    for pt in cands {
        let v = clean(&sub_one(&p_expr, &var, &pt));
        match &best_v {
            None => {
                best_v = Some(v);
                best_pts = vec![pt];
            }
            Some(bv) => {
                let ord = exact_cmp(&v, bv)?;
                let better = (kind.is_min() && ord == Ordering::Less)
                    || (!kind.is_min() && ord == Ordering::Greater);
                if better {
                    best_v = Some(v);
                    best_pts = vec![pt];
                } else if ord == Ordering::Equal && !best_pts.iter().any(|p| exact_eq(p, &pt)) {
                    best_pts.push(pt);
                }
            }
        }
    }
    let bv = best_v?;
    if kind.is_arg() {
        let claimed = if best_pts.len() == 1 {
            best_pts[0].clone()
        } else {
            Expr::func_call(SymbolId::new("set_list"), 0, best_pts)
        };
        Some((claimed, bv))
    } else {
        Some((bv, best_pts.into_iter().next()?))
    }
}

fn collect_poly_crit_cands(poly: &UniPoly, iv: &Interval) -> Option<Vec<Expr>> {
    let (Endpoint::Finite(lo), Endpoint::Finite(hi)) =
        (iv.lower().endpoint(), iv.upper().endpoint())
    else {
        return None;
    };
    if !iv.lower().is_inclusive() || !iv.upper().is_inclusive() {
        return None;
    }
    let mut cands = vec![lo.clone(), hi.clone()];
    let dp = poly.derivative().ok()?;
    if !dp.is_zero() {
        let ext = real_roots(&dp).ok()?;
        if ext.unresolved_real {
            return None;
        }
        for (rt, _) in ext.roots {
            if exact_cmp(&rt, lo)? != Ordering::Less && exact_cmp(&rt, hi)? != Ordering::Greater {
                cands.push(rt);
            }
        }
    }
    Some(cands)
}
