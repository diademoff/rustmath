//! Independent verifier for Family D3 Part 1a: multi-variable `R^2` quantifiers
//! and nested 2-variable linear elimination.
#![forbid(unsafe_code)]

use std::collections::BTreeSet;

use crate::ast::{Confidence, Expr, RelOp, Step, SymbolId, VerifyFailure};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;

use super::super::interval_roots::sorted_critical;
use super::super::obligations::VerificationContext;
use super::v43_param_ext_verify_match::verify_param_oracle;
use super::v43_param_ext_verify_quant_ray::{verify_exists_r2_parabola, verify_forall_xy_order};
use super::v43_param_ext_verify_quant_set::verify_implies_or_subset;
use super::v43_param_ext_verify_quant_trig_bnd::verify_bounded_trig;
use super::v43_param_ext_verify_util::{
    v_as_rat, v_certified_roots, v_collect_syms, v_diff_expr, v_flip_op, v_func_args, v_mp_to_uni,
    v_rat_cell_samples, v_rel_holds,
};

pub(super) fn check_step(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Option<Result<Confidence, VerifyFailure>> {
    verify_r2_tuple_quant(ctx, step)
        .or_else(|| verify_nested_2var(ctx, step))
        .or_else(|| verify_implies_or_subset(ctx, step))
        .or_else(|| verify_bounded_trig(ctx, step))
        .or_else(|| super::v43_param_ext_verify_quant_ext::check_step(ctx, step))
        .or_else(|| super::v43_param_ext_verify_quant_exp::check_step(ctx, step))
        .or_else(|| super::v43_param_ext_verify_quant_trig::check_step(ctx, step))
}

fn verify_r2_tuple_quant(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Option<Result<Confidence, VerifyFailure>> {
    let (is_forall, v1, v2, op, mp, param) = parse_r2_tuple_quant(ctx)?;
    let (lv, rv) = if mp.degree_in(&v1) == 1 {
        (&v1, &v2)
    } else if mp.degree_in(&v2) == 1 {
        (&v2, &v1)
    } else {
        return None;
    };
    let cs = mp.coeffs_in(lv);
    let l_mp = cs.get(&1)?.clone();
    let m_mp = cs.get(&0).cloned().unwrap_or_else(MultiPoly::zero);
    if l_mp.degree_in(rv) > 2 || m_mp.degree_in(rv) > 2 {
        return None;
    }
    let mut crit_polys = Vec::new();
    for p in [&l_mp, &m_mp] {
        v_push_quad_crit(p, rv, &param, &mut crit_polys)?;
    }
    let rv_owned = rv.clone();
    Some(verify_param_oracle(
        ctx,
        step,
        &param,
        false,
        &crit_polys,
        &[],
        |pv| {
            let lu = v_sub_param_uni(&l_mp, &param, pv, &rv_owned)?;
            let mu = v_sub_param_uni(&m_mp, &param, pv, &rv_owned)?;
            if is_forall {
                Some(lu.is_zero() && v_poly_all_reals(&mu, op)?)
            } else {
                Some(!lu.is_zero() || v_poly_exists_real(&mu, op)?)
            }
        },
    ))
}

fn parse_r2_tuple_quant(
    ctx: &VerificationContext<'_>,
) -> Option<(bool, SymbolId, SymbolId, RelOp, MultiPoly, SymbolId)> {
    let (is_forall, args) = match (
        v_func_args(ctx.original_problem, "forall_rel", 2),
        v_func_args(ctx.original_problem, "exists_rel", 2),
    ) {
        (Some(a), None) => (true, a),
        (None, Some(a)) => (false, a),
        _ => return None,
    };
    let [tup, sr2] = v_func_args(&args[0], "set_in", 2)? else {
        return None;
    };
    v_func_args(sr2, "set_R2", 1)?;
    let [Expr::Symbol(v1), Expr::Symbol(v2)] = v_func_args(tup, "tuple_expr", 2)? else {
        return None;
    };
    let Expr::Rel(op, l, r) = &args[1] else {
        return None;
    };
    let mp = MultiPoly::from_expr(&v_diff_expr(l, r)).ok()??;
    let param = v_unique_param(&args[1], &[v1, v2], ctx.target_var)?;
    Some((is_forall, v1.clone(), v2.clone(), *op, mp, param))
}

pub(super) fn v_unique_param(
    expr: &Expr,
    bound: &[&SymbolId],
    tv: Option<&SymbolId>,
) -> Option<SymbolId> {
    let mut syms = BTreeSet::new();
    v_collect_syms(expr, &mut syms);
    for v in bound {
        syms.remove(*v);
    }
    if syms.len() != 1 {
        return None;
    }
    let param = syms.into_iter().next()?;
    if tv.is_some_and(|t| t != &param) {
        return None;
    }
    Some(param)
}

fn v_push_quad_crit(
    p: &MultiPoly,
    var: &SymbolId,
    param: &SymbolId,
    out: &mut Vec<UniPoly>,
) -> Option<()> {
    for (_, c) in p.coeffs_in(var) {
        if let Some(u) = v_mp_to_uni(&c, param) {
            out.push(u);
        }
    }
    if p.degree_in(var) == 2 {
        let pc = p.coeffs_in(var);
        let a = v_mp_to_uni(pc.get(&2)?, param)?;
        let b = v_mp_to_uni(pc.get(&1).unwrap_or(&MultiPoly::zero()), param)?;
        let c = v_mp_to_uni(pc.get(&0).unwrap_or(&MultiPoly::zero()), param)?;
        out.push(
            b.checked_mul(&b)
                .ok()?
                .checked_sub(
                    &a.checked_mul(&c)
                        .ok()?
                        .checked_scale(&Rat::from_i64(4))
                        .ok()?,
                )
                .ok()?,
        );
    }
    Some(())
}

pub(super) fn v_sub_param_uni(
    mp: &MultiPoly,
    param: &SymbolId,
    pv: &QuadSurd,
    var: &SymbolId,
) -> Option<UniPoly> {
    if !pv.b().is_zero() {
        return None;
    }
    let sub = mp
        .substitute_var(param, &MultiPoly::constant(pv.a().clone()))
        .ok()?;
    v_mp_to_uni(&sub, var)
}

fn v_poly_all_reals(u: &UniPoly, op: RelOp) -> Option<bool> {
    let crit = v_certified_roots(u)?;
    let probes = v_rat_cell_samples(&crit)?;
    for pt in crit.iter().chain(probes.iter()) {
        if !v_rel_holds(op, u.eval_surd(pt).ok()?.sign_real().ok()?) {
            return Some(false);
        }
    }
    Some(true)
}

fn v_poly_exists_real(u: &UniPoly, op: RelOp) -> Option<bool> {
    let crit = v_certified_roots(u)?;
    let probes = v_rat_cell_samples(&crit)?;
    for pt in crit.iter().chain(probes.iter()) {
        if v_rel_holds(op, u.eval_surd(pt).ok()?.sign_real().ok()?) {
            return Some(true);
        }
    }
    Some(false)
}

fn verify_nested_2var(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Option<Result<Confidence, VerifyFailure>> {
    verify_exists_pair_lin(ctx, step)
        .or_else(|| verify_exists_r2_parabola(ctx, step))
        .or_else(|| verify_forall_xy_order(ctx, step))
}

fn verify_exists_pair_lin(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Option<Result<Confidence, VerifyFailure>> {
    let [b1, inner] = v_func_args(ctx.original_problem, "exists_rel", 2)? else {
        return None;
    };
    let [b2, Expr::System(items)] = v_func_args(inner, "exists_rel", 2)? else {
        return None;
    };
    let (v1, op1, c1) = v_ray_binder(b1)?;
    let (v2, op2, c2) = v_ray_binder(b2)?;
    let param = v_unique_param(&Expr::System(items.clone()), &[&v1, &v2], ctx.target_var)?;
    let (eq_mp, ineq_mp, iop) = v_split_eq_ineq(items)?;
    let (ev, eo, ec, kv, ko, kc) = if eq_mp.degree_in(&v2) == 1
        && eq_mp.coeffs_in(&v2).get(&1)?.as_constant().is_some()
    {
        (&v2, op2, c2, &v1, op1, c1)
    } else if eq_mp.degree_in(&v1) == 1 && eq_mp.coeffs_in(&v1).get(&1)?.as_constant().is_some() {
        (&v1, op1, c1, &v2, op2, c2)
    } else {
        return None;
    };
    let ce = eq_mp.coeffs_in(ev).get(&1)?.as_constant()?.clone();
    let e_expr = eq_mp
        .coeffs_in(ev)
        .get(&0)
        .cloned()
        .unwrap_or_else(MultiPoly::zero)
        .checked_scale(&ce.neg_val().checked_recip().ok()?)
        .ok()?;
    let conds = [
        (
            MultiPoly::var(kv.clone())
                .checked_sub(&MultiPoly::constant(kc))
                .ok()?,
            ko,
        ),
        (e_expr.checked_sub(&MultiPoly::constant(ec)).ok()?, eo),
        (ineq_mp.substitute_var(ev, &e_expr).ok()?, iop),
    ];
    let rows = v_build_lin_rows(&conds, kv, &param)?;
    let crit_polys = v_lin_rows_crit_polys(&rows)?;
    Some(verify_param_oracle(
        ctx,
        step,
        &param,
        false,
        &crit_polys,
        &[],
        |pv| v_exists_lin_rows_at(&rows, pv),
    ))
}

pub(super) fn v_split_eq_ineq(items: &[Expr]) -> Option<(MultiPoly, MultiPoly, RelOp)> {
    if items.len() != 2 {
        return None;
    }
    let (ei, ii) = match (&items[0], &items[1]) {
        (Expr::Rel(RelOp::Eq, _, _), Expr::Rel(op, _, _)) if *op != RelOp::Eq => (0, 1),
        (Expr::Rel(op, _, _), Expr::Rel(RelOp::Eq, _, _)) if *op != RelOp::Eq => (1, 0),
        _ => return None,
    };
    let (Expr::Rel(RelOp::Eq, el, er), Expr::Rel(iop, il, ir)) = (&items[ei], &items[ii]) else {
        return None;
    };
    Some((
        MultiPoly::from_expr(&v_diff_expr(el, er)).ok()??,
        MultiPoly::from_expr(&v_diff_expr(il, ir)).ok()??,
        *iop,
    ))
}

fn v_build_lin_rows(
    conds: &[(MultiPoly, RelOp)],
    kv: &SymbolId,
    param: &SymbolId,
) -> Option<Vec<(UniPoly, UniPoly, RelOp)>> {
    let mut rows = Vec::with_capacity(conds.len());
    for (mp, op) in conds {
        if mp.degree_in(kv) > 1 {
            return None;
        }
        let cs = mp.coeffs_in(kv);
        rows.push((
            v_mp_to_uni(cs.get(&1).unwrap_or(&MultiPoly::zero()), param)?,
            v_mp_to_uni(cs.get(&0).unwrap_or(&MultiPoly::zero()), param)?,
            *op,
        ));
    }
    Some(rows)
}

fn v_lin_rows_crit_polys(rows: &[(UniPoly, UniPoly, RelOp)]) -> Option<Vec<UniPoly>> {
    let mut crit_polys = Vec::new();
    for (a, b, _) in rows {
        crit_polys.push(a.clone());
        crit_polys.push(b.clone());
    }
    for i in 0..rows.len() {
        for j in (i + 1)..rows.len() {
            crit_polys.push(
                rows[i]
                    .0
                    .checked_mul(&rows[j].1)
                    .ok()?
                    .checked_sub(&rows[j].0.checked_mul(&rows[i].1).ok()?)
                    .ok()?,
            );
        }
    }
    Some(crit_polys)
}

fn v_exists_lin_rows_at(rows: &[(UniPoly, UniPoly, RelOp)], pv: &QuadSurd) -> Option<bool> {
    let mut xcs = Vec::new();
    for (a, b, _) in rows {
        let (av, bv) = (a.eval_surd(pv).ok()?, b.eval_surd(pv).ok()?);
        if !av.is_zero() {
            xcs.push(
                QuadSurd::from_rat(&Rat::zero())
                    .checked_sub(&bv)
                    .ok()?
                    .checked_div(&av)
                    .ok()?,
            );
        }
    }
    let xcs = sorted_critical(xcs)?;
    let xps = v_rat_cell_samples(&xcs)?;
    for xv in xcs.iter().chain(xps.iter()) {
        if rows.iter().all(|(a, b, op)| {
            a.eval_surd(pv)
                .ok()
                .and_then(|av| av.checked_mul(xv).ok())
                .and_then(|p| p.checked_add(&b.eval_surd(pv).ok()?).ok())
                .and_then(|v| v.sign_real().ok())
                .is_some_and(|ord| v_rel_holds(*op, ord))
        }) {
            return Some(true);
        }
    }
    Some(false)
}

fn v_ray_binder(b: &Expr) -> Option<(SymbolId, RelOp, Rat)> {
    let Expr::Rel(op, l, r) = b else { return None };
    if matches!(op, RelOp::Eq | RelOp::Neq) {
        return None;
    }
    match (l.as_ref(), r.as_ref()) {
        (Expr::Symbol(v), c) => Some((v.clone(), *op, v_as_rat(c)?)),
        (c, Expr::Symbol(v)) => Some((v.clone(), v_flip_op(*op), v_as_rat(c)?)),
        _ => None,
    }
}
