//! Part C1 helper: 2D algebraic, cubic, radical, and absolute-value elimination
//! for `card_set((x, y) in R^2, {eq1, eq2}) op k` and `exists_rel`.
#![forbid(unsafe_code)]

use crate::ast::{Expr, FuncKind, Interval, RelOp, SymbolId};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::rational::extract_multivar_rational;
use crate::poly::unipoly::UniPoly;

use super::cad::{Pred1D, Query1D, collect_pred_bipolys, eval_pred_1d, solve_query_1d};
use super::iff2d::eq_multipoly;
use super::num::{BiPoly, RadNum, bipoly_resultant_deg2, rel_holds};
use super::parse::VarDom;
use super::pred::{parse_rat_pred, replace_exact};
use super::roots::{assemble_intervals, certified_roots, outer_samples, push_crit_poly};
use super::setop::Card;
use super::subst::{solve_linear_var, substitute_expr};
use super::sys2d::{find_single_param, parse_2d_card_or_exists};

pub(super) fn try_2d_elim_card_or_exists(
    expr: &Expr,
    param_dom: &VarDom,
    explicit_p: Option<&SymbolId>,
    opt_target: Option<&SymbolId>,
) -> Option<(SymbolId, Vec<Interval>)> {
    let (tuple, sys, cmp_op, target, is_exists) = parse_2d_card_or_exists(expr)?;
    if tuple.len() != 2 {
        return None;
    }
    let (x, y) = (&tuple[0], &tuple[1]);
    let Expr::System(eqs) = sys else { return None };
    if eqs.len() != 2 {
        return None;
    }
    let param = find_single_param(
        sys,
        &tuple,
        &SymbolId::new("__none"),
        explicit_p,
        opt_target,
    )?;
    try_2d_linear_subst_elim(eqs, x, y, &param, param_dom, cmp_op, target, is_exists)
        .or_else(|| {
            try_2d_abs_or_sqrt_elim(eqs, x, y, &param, param_dom, cmp_op, target, is_exists)
        })
        .map(|ivs| (param, ivs))
}

#[allow(clippy::too_many_arguments)]
fn try_2d_linear_subst_elim(
    eqs: &[Expr],
    x: &SymbolId,
    y: &SymbolId,
    param: &SymbolId,
    param_dom: &VarDom,
    op: RelOp,
    target: usize,
    is_exists: bool,
) -> Option<Vec<Interval>> {
    let (p0, p1) = (eq_multipoly(&eqs[0])?, eq_multipoly(&eqs[1])?);
    for (lin_p, other_p) in [(&p0, &p1), (&p1, &p0)] {
        for (elim_v, keep_v) in [(y, x), (x, y)] {
            let Some((expr_v, den_v)) = solve_linear_var(lin_p, elim_v) else {
                continue;
            };
            let sub = substitute_expr(&other_p.to_expr(), elim_v, &expr_v);
            if let Some(pred) = parse_rat_pred(RelOp::Eq, &sub, &Expr::int(0), keep_v, param) {
                let nz =
                    parse_rat_pred(RelOp::Neq, &den_v.to_expr(), &Expr::int(0), keep_v, param)?;
                let full = Pred1D::And(vec![pred, nz]);
                let q = if is_exists {
                    Query1D::Exists {
                        dom: VarDom::all_reals(),
                        pred: full,
                    }
                } else {
                    Query1D::CardCmp {
                        dom: VarDom::all_reals(),
                        pred: full,
                        op,
                        target,
                    }
                };
                if let Some(ivs) = solve_query_1d(param_dom, &q) {
                    return Some(ivs);
                }
            }
            if den_v.as_constant().is_some()
                && let Ok(Some((num_mp, _))) = extract_multivar_rational(&sub)
                && let Some(bp) = BiPoly::from_multi(&num_mp, keep_v, param)
                && bp.deg_x() == Some(3)
            {
                return solve_cubic_card_2d(&bp, op, target);
            }
        }
    }
    None
}

fn solve_cubic_card_2d(bp: &BiPoly, op: RelOp, target: usize) -> Option<Vec<Interval>> {
    let (a, b, c, d) = (bp.coeff(3), bp.coeff(2), bp.coeff(1), bp.coeff(0));
    let mut crit_polys = Vec::new();
    push_crit_poly(&mut crit_polys, a.clone());
    push_crit_poly(&mut crit_polys, cubic_disc(&a, &b, &c, &d)?);
    let mut crit = Vec::new();
    for cp in &crit_polys {
        crit.extend(certified_roots(cp)?);
    }
    let crit = super::super::ineq_extra::sorted_roots(crit).ok()?;
    let eval_at = |p_val: &QuadSurd| -> Option<bool> {
        if !p_val.b().is_zero() {
            return None;
        }
        let cs = bp.eval_param(p_val)?;
        let uni = UniPoly::from_coeffs(cs.iter().map(|s| s.a().clone()).collect()).ok()?;
        let cnt = if uni.is_zero() {
            Card::Infinite
        } else {
            Card::Finite(crate::verify::sturm_real_root_count(&uni).ok()?)
        };
        Some(rel_holds(op, cnt.cmp(&Card::Finite(target))))
    };
    let samples = outer_samples(&crit)?;
    let open_h = samples.iter().map(eval_at).collect::<Option<Vec<_>>>()?;
    let pt_h = crit.iter().map(eval_at).collect::<Option<Vec<_>>>()?;
    assemble_intervals(&crit, &open_h, &pt_h)
}

fn cubic_disc(a: &UniPoly, b: &UniPoly, c: &UniPoly, d: &UniPoly) -> Option<UniPoly> {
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
fn try_2d_abs_or_sqrt_elim(
    eqs: &[Expr],
    x: &SymbolId,
    y: &SymbolId,
    param: &SymbolId,
    param_dom: &VarDom,
    op: RelOp,
    target: usize,
    is_exists: bool,
) -> Option<Vec<Interval>> {
    for (idx, other_idx) in [(0, 1), (1, 0)] {
        if let Expr::Rel(RelOp::Eq, l, r) = &eqs[idx]
            && l.as_ref() == &Expr::Symbol(y.clone())
            && r.as_ref() == &Expr::func(FuncKind::Sqrt, vec![Expr::Symbol(x.clone())])
        {
            let sub = substitute_expr(
                &eqs[other_idx],
                x,
                &Expr::pow(Expr::Symbol(y.clone()), Expr::int(2)),
            );
            let Expr::Rel(RelOp::Eq, sl, sr) = sub else {
                return None;
            };
            let pred = parse_rat_pred(RelOp::Eq, &sl, &sr, y, param)?;
            let dom = VarDom::const_iv(Some((Rat::zero(), true)), None);
            let q = if is_exists {
                Query1D::Exists { dom, pred }
            } else {
                Query1D::CardCmp {
                    dom,
                    pred,
                    op,
                    target,
                }
            };
            return solve_query_1d(param_dom, &q);
        }
        if let Some(ivs) = try_abs_var_elim(
            &eqs[idx],
            &eqs[other_idx],
            x,
            y,
            param,
            param_dom,
            op,
            target,
        ) {
            return Some(ivs);
        }
    }
    None
}

#[allow(clippy::too_many_arguments)]
fn try_abs_var_elim(
    abs_eq: &Expr,
    poly_eq: &Expr,
    x: &SymbolId,
    y: &SymbolId,
    param: &SymbolId,
    param_dom: &VarDom,
    op: RelOp,
    target: usize,
) -> Option<Vec<Interval>> {
    let other_mp = eq_multipoly(poly_eq)?;
    let Expr::Rel(RelOp::Eq, al, ar) = abs_eq else {
        return None;
    };
    let diff = Expr::add(vec![
        al.as_ref().clone(),
        Expr::mul(vec![Expr::int(-1), ar.as_ref().clone()]),
    ]);
    for (abs_v, free_v) in [(y, x), (x, y)] {
        let Some(t_expr) = extract_abs_linear_rhs(&diff, abs_v) else {
            continue;
        };
        let sub_pos = substitute_expr(&other_mp.to_expr(), abs_v, &t_expr);
        let sub_neg = substitute_expr(
            &other_mp.to_expr(),
            abs_v,
            &Expr::mul(vec![Expr::int(-1), t_expr.clone()]),
        );
        let p_pos = Pred1D::And(vec![
            parse_rat_pred(RelOp::Ge, &t_expr, &Expr::int(0), free_v, param)?,
            parse_rat_pred(RelOp::Eq, &sub_pos, &Expr::int(0), free_v, param)?,
        ]);
        let p_neg = Pred1D::And(vec![
            parse_rat_pred(RelOp::Gt, &t_expr, &Expr::int(0), free_v, param)?,
            parse_rat_pred(RelOp::Eq, &sub_neg, &Expr::int(0), free_v, param)?,
        ]);
        return solve_sum_card_2d(&p_pos, &p_neg, param_dom, op, target);
    }
    None
}

fn extract_abs_linear_rhs(diff: &Expr, abs_v: &SymbolId) -> Option<Expr> {
    let target_abs = Expr::func(FuncKind::Abs, vec![Expr::Symbol(abs_v.clone())]);
    if !contains_expr(diff, &target_abs) {
        return None;
    }
    let t_sym = SymbolId::new("__av");
    let mp = MultiPoly::from_expr(&replace_exact(
        diff,
        &target_abs,
        &Expr::Symbol(t_sym.clone()),
    ))
    .ok()??;
    if mp.degree_in(abs_v) != 0 || mp.degree_in(&t_sym) != 1 {
        return None;
    }
    let (t_expr, den) = solve_linear_var(&mp, &t_sym)?;
    den.as_constant().is_some().then_some(t_expr)
}

fn solve_sum_card_2d(
    p1: &Pred1D,
    p2: &Pred1D,
    param_dom: &VarDom,
    op: RelOp,
    target: usize,
) -> Option<Vec<Interval>> {
    let mut crit_polys = Vec::new();
    collect_pred_crit_polys(p1, &mut crit_polys)?;
    collect_pred_crit_polys(p2, &mut crit_polys)?;
    let mut crit = Vec::new();
    for cp in &crit_polys {
        crit.extend(certified_roots(cp)?);
    }
    let crit = super::super::ineq_extra::sorted_roots(crit).ok()?;
    let eval_at = |pv: &QuadSurd| -> Option<bool> {
        if !param_dom
            .eval_at(pv)?
            .contains(&RadNum::from_surd(pv.clone()))?
        {
            return Some(false);
        }
        let sum = match (eval_pred_1d(p1, pv)?.card()?, eval_pred_1d(p2, pv)?.card()?) {
            (Card::Finite(a), Card::Finite(b)) => Card::Finite(a + b),
            _ => Card::Infinite,
        };
        Some(rel_holds(op, sum.cmp(&Card::Finite(target))))
    };
    let samples = outer_samples(&crit)?;
    let open_h = samples.iter().map(eval_at).collect::<Option<Vec<_>>>()?;
    let pt_h = crit.iter().map(eval_at).collect::<Option<Vec<_>>>()?;
    assemble_intervals(&crit, &open_h, &pt_h)
}

fn collect_pred_crit_polys(pred: &Pred1D, out: &mut Vec<UniPoly>) -> Option<()> {
    let mut bps = Vec::new();
    collect_pred_bipolys(pred, &mut bps);
    for &bp in &bps {
        if let Some(d) = bp.deg_x() {
            push_crit_poly(out, bp.coeff(d));
            if d == 2 {
                push_crit_poly(out, bp.disc_quad()?);
            }
        }
    }
    for i in 0..bps.len() {
        for j in (i + 1)..bps.len() {
            if let Some(r) = bipoly_resultant_deg2(bps[i], bps[j]) {
                push_crit_poly(out, r);
            }
        }
    }
    Some(())
}

fn contains_expr(hay: &Expr, needle: &Expr) -> bool {
    hay == needle || hay.any_child(|c| contains_expr(c, needle))
}
