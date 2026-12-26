//! Family D3 Part 1: Multi-variable `R^2` linear quantifiers and nested 2-variable linear elimination.
#![forbid(unsafe_code)]

use std::collections::BTreeSet;

use crate::ast::{Expr, Interval, Opts, RelOp, Report, Solution, SymbolId, Unsupported};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;

use super::v43_param_ext_build::{assemble_intervals, finalize_param_set};
use super::v43_param_ext_quant_ray::try_r2_ray_quant;
use super::v43_param_ext_quant_set::try_implies_or_subset;
use super::v43_param_ext_quant_trig_bnd::try_bounded_trig_forall;
use super::v43_param_ext_util::{
    as_rat, certified_uni_roots, collect_math_symbols, diff_expr, flip_op, func_call_args,
    mp_to_uni, rel_holds, sort_surds, surd_cell_samples,
};

pub(super) fn try_solve_quant(
    input: &Expr,
    opts: &Opts,
) -> Result<Option<(Solution, Report)>, Unsupported> {
    let tv = opts.target_var();
    if let Some((p, ivs)) = try_r2_tuple_quant(input, tv)
        .or_else(|| try_exists_pair_lin_elim(input, tv))
        .or_else(|| try_r2_ray_quant(input, tv))
        .or_else(|| try_implies_or_subset(input, tv))
        .or_else(|| try_bounded_trig_forall(input, tv))
    {
        return Ok(finalize_param_set(input, &p, ivs));
    }
    super::v43_param_ext_quant_ext::try_solve_quant_ext(input, opts)
}

fn try_r2_tuple_quant(input: &Expr, tv: Option<&SymbolId>) -> Option<(SymbolId, Vec<Interval>)> {
    let (is_forall, args) = match (
        func_call_args(input, "forall_rel", 2),
        func_call_args(input, "exists_rel", 2),
    ) {
        (Some(a), None) => (true, a),
        (None, Some(a)) => (false, a),
        _ => return None,
    };
    let [tup, set_r2] = func_call_args(&args[0], "set_in", 2)? else {
        return None;
    };
    func_call_args(set_r2, "set_R2", 1)?;
    let [Expr::Symbol(v1), Expr::Symbol(v2)] = func_call_args(tup, "tuple_expr", 2)? else {
        return None;
    };
    let Expr::Rel(op, l, r) = &args[1] else {
        return None;
    };
    let mp = MultiPoly::from_expr(&diff_expr(l, r)).ok()??;
    let param = unique_param(&args[1], &[v1, v2], tv)?;
    let (lin_v, rem_v) = if mp.degree_in(v1) == 1 {
        (v1, v2)
    } else if mp.degree_in(v2) == 1 {
        (v2, v1)
    } else {
        return None;
    };
    let cs = mp.coeffs_in(lin_v);
    let l_mp = cs.get(&1)?;
    let m_mp = cs.get(&0).cloned().unwrap_or_else(MultiPoly::zero);
    if l_mp.degree_in(rem_v) > 2 || m_mp.degree_in(rem_v) > 2 {
        return None;
    }
    Some((
        param.clone(),
        eval_r2_lin_elim(is_forall, *op, l_mp, &m_mp, rem_v, &param)?,
    ))
}

pub(super) fn unique_param(
    expr: &Expr,
    bound: &[&SymbolId],
    tv: Option<&SymbolId>,
) -> Option<SymbolId> {
    let mut syms = BTreeSet::new();
    collect_math_symbols(expr, &mut syms);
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

fn eval_r2_lin_elim(
    is_forall: bool,
    op: RelOp,
    l_mp: &MultiPoly,
    m_mp: &MultiPoly,
    rem_v: &SymbolId,
    param: &SymbolId,
) -> Option<Vec<Interval>> {
    let mut crit_polys = Vec::new();
    for p in [l_mp, m_mp] {
        push_quad_crit_polys(p, rem_v, param, &mut crit_polys)?;
    }
    let mut crit = Vec::new();
    for cp in &crit_polys {
        crit.extend(certified_uni_roots(cp)?);
    }
    let crit = sort_surds(crit)?;
    let probes = surd_cell_samples(&crit)?;
    let check = |pv: &QuadSurd| -> Option<bool> {
        let lu = sub_param_to_uni(l_mp, param, pv, rem_v)?;
        let mu = sub_param_to_uni(m_mp, param, pv, rem_v)?;
        if is_forall {
            Some(lu.is_zero() && poly_rel_all_reals(&mu, op)?)
        } else {
            Some(!lu.is_zero() || poly_rel_exists_real(&mu, op)?)
        }
    };
    let open_h = probes.iter().map(check).collect::<Option<Vec<_>>>()?;
    let pt_h = crit.iter().map(check).collect::<Option<Vec<_>>>()?;
    assemble_intervals(&crit, &open_h, &pt_h)
}

fn push_quad_crit_polys(
    p: &MultiPoly,
    var: &SymbolId,
    param: &SymbolId,
    out: &mut Vec<UniPoly>,
) -> Option<()> {
    for (_, c) in p.coeffs_in(var) {
        if let Some(u) = mp_to_uni(&c, param) {
            out.push(u);
        }
    }
    if p.degree_in(var) == 2 {
        let cs = p.coeffs_in(var);
        let a = mp_to_uni(cs.get(&2)?, param)?;
        let b = mp_to_uni(cs.get(&1).unwrap_or(&MultiPoly::zero()), param)?;
        let c = mp_to_uni(cs.get(&0).unwrap_or(&MultiPoly::zero()), param)?;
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

pub(super) fn sub_param_to_uni(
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
    mp_to_uni(&sub, var)
}

fn poly_rel_all_reals(u: &UniPoly, op: RelOp) -> Option<bool> {
    let crit = certified_uni_roots(u)?;
    let probes = surd_cell_samples(&crit)?;
    for pt in crit.iter().chain(probes.iter()) {
        if !rel_holds(op, u.eval_surd(pt).ok()?.sign_real().ok()?) {
            return Some(false);
        }
    }
    Some(true)
}

fn poly_rel_exists_real(u: &UniPoly, op: RelOp) -> Option<bool> {
    let crit = certified_uni_roots(u)?;
    let probes = surd_cell_samples(&crit)?;
    for pt in crit.iter().chain(probes.iter()) {
        if rel_holds(op, u.eval_surd(pt).ok()?.sign_real().ok()?) {
            return Some(true);
        }
    }
    Some(false)
}

fn try_exists_pair_lin_elim(
    input: &Expr,
    tv: Option<&SymbolId>,
) -> Option<(SymbolId, Vec<Interval>)> {
    let [b1, inner] = func_call_args(input, "exists_rel", 2)? else {
        return None;
    };
    let [b2, sys_e] = func_call_args(inner, "exists_rel", 2)? else {
        return None;
    };
    let Expr::System(items) = sys_e else {
        return None;
    };
    let (v1, op1, c1) = parse_ray_binder(b1)?;
    let (v2, op2, c2) = parse_ray_binder(b2)?;
    let param = unique_param(sys_e, &[&v1, &v2], tv)?;
    let (eq_mp, ineq_mp, iop) = split_eq_and_ineq_pair(items)?;
    let (ev, eo, ec, kv, ko, kc) = pick_const_lin_var(&eq_mp, (&v1, op1, c1), (&v2, op2, c2))?;
    let c_e = eq_mp.coeffs_in(ev).get(&1)?.as_constant()?.clone();
    let elim_expr = eq_mp
        .coeffs_in(ev)
        .get(&0)
        .cloned()
        .unwrap_or_else(MultiPoly::zero)
        .checked_scale(&c_e.neg_val().checked_recip().ok()?)
        .ok()?;
    let conds = [
        (
            MultiPoly::var(kv.clone())
                .checked_sub(&MultiPoly::constant(kc))
                .ok()?,
            ko,
        ),
        (elim_expr.checked_sub(&MultiPoly::constant(ec)).ok()?, eo),
        (ineq_mp.substitute_var(ev, &elim_expr).ok()?, iop),
    ];
    Some((param.clone(), solve_exists_3_linear_1d(&conds, kv, &param)?))
}

pub(super) fn split_eq_and_ineq_pair(items: &[Expr]) -> Option<(MultiPoly, MultiPoly, RelOp)> {
    if items.len() != 2 {
        return None;
    }
    let (eq_i, ineq_i) = match (&items[0], &items[1]) {
        (Expr::Rel(RelOp::Eq, _, _), Expr::Rel(op, _, _)) if *op != RelOp::Eq => (0, 1),
        (Expr::Rel(op, _, _), Expr::Rel(RelOp::Eq, _, _)) if *op != RelOp::Eq => (1, 0),
        _ => return None,
    };
    let (Expr::Rel(RelOp::Eq, el, er), Expr::Rel(iop, il, ir)) = (&items[eq_i], &items[ineq_i])
    else {
        return None;
    };
    Some((
        MultiPoly::from_expr(&diff_expr(el, er)).ok()??,
        MultiPoly::from_expr(&diff_expr(il, ir)).ok()??,
        *iop,
    ))
}

type RayVar<'a> = (&'a SymbolId, RelOp, Rat);

fn pick_const_lin_var<'a>(
    eq_mp: &MultiPoly,
    a: RayVar<'a>,
    b: RayVar<'a>,
) -> Option<(&'a SymbolId, RelOp, Rat, &'a SymbolId, RelOp, Rat)> {
    if eq_mp.degree_in(b.0) == 1 && eq_mp.coeffs_in(b.0).get(&1)?.as_constant().is_some() {
        Some((b.0, b.1, b.2, a.0, a.1, a.2))
    } else if eq_mp.degree_in(a.0) == 1 && eq_mp.coeffs_in(a.0).get(&1)?.as_constant().is_some() {
        Some((a.0, a.1, a.2, b.0, b.1, b.2))
    } else {
        None
    }
}

fn parse_ray_binder(b: &Expr) -> Option<(SymbolId, RelOp, Rat)> {
    let Expr::Rel(op, l, r) = b else { return None };
    if matches!(op, RelOp::Eq | RelOp::Neq) {
        return None;
    }
    match (l.as_ref(), r.as_ref()) {
        (Expr::Symbol(v), c) => Some((v.clone(), *op, as_rat(c)?)),
        (c, Expr::Symbol(v)) => Some((v.clone(), flip_op(*op), as_rat(c)?)),
        _ => None,
    }
}

fn solve_exists_3_linear_1d(
    conds: &[(MultiPoly, RelOp)],
    x: &SymbolId,
    param: &SymbolId,
) -> Option<Vec<Interval>> {
    let mut rows = Vec::with_capacity(conds.len());
    for (mp, op) in conds {
        if mp.degree_in(x) > 1 {
            return None;
        }
        let cs = mp.coeffs_in(x);
        rows.push((
            mp_to_uni(cs.get(&1).unwrap_or(&MultiPoly::zero()), param)?,
            mp_to_uni(cs.get(&0).unwrap_or(&MultiPoly::zero()), param)?,
            *op,
        ));
    }
    let crit = linear_1d_crit_surds(&rows)?;
    let probes = surd_cell_samples(&crit)?;
    let open_h = probes
        .iter()
        .map(|pv| exists_lin_rows_at(&rows, pv))
        .collect::<Option<Vec<_>>>()?;
    let pt_h = crit
        .iter()
        .map(|pv| exists_lin_rows_at(&rows, pv))
        .collect::<Option<Vec<_>>>()?;
    assemble_intervals(&crit, &open_h, &pt_h)
}

fn linear_1d_crit_surds(rows: &[(UniPoly, UniPoly, RelOp)]) -> Option<Vec<QuadSurd>> {
    let mut polys = Vec::new();
    for (a, b, _) in rows {
        polys.push(a.clone());
        polys.push(b.clone());
    }
    for i in 0..rows.len() {
        for j in (i + 1)..rows.len() {
            polys.push(
                rows[i]
                    .0
                    .checked_mul(&rows[j].1)
                    .ok()?
                    .checked_sub(&rows[j].0.checked_mul(&rows[i].1).ok()?)
                    .ok()?,
            );
        }
    }
    let mut crit = Vec::new();
    for p in &polys {
        crit.extend(certified_uni_roots(p)?);
    }
    sort_surds(crit)
}

fn exists_lin_rows_at(rows: &[(UniPoly, UniPoly, RelOp)], pv: &QuadSurd) -> Option<bool> {
    let mut eval_rows = Vec::with_capacity(rows.len());
    let mut x_crits = Vec::new();
    for (a, b, op) in rows {
        let (av, bv) = (a.eval_surd(pv).ok()?, b.eval_surd(pv).ok()?);
        if !av.is_zero() {
            x_crits.push(
                QuadSurd::from_rat(&Rat::zero())
                    .checked_sub(&bv)
                    .ok()?
                    .checked_div(&av)
                    .ok()?,
            );
        }
        eval_rows.push((av, bv, *op));
    }
    let x_crits = sort_surds(x_crits)?;
    let x_probes = surd_cell_samples(&x_crits)?;
    for xv in x_crits.iter().chain(x_probes.iter()) {
        if eval_rows.iter().all(|(av, bv, op)| {
            av.checked_mul(xv)
                .ok()
                .and_then(|p| p.checked_add(bv).ok())
                .and_then(|v| v.sign_real().ok())
                .is_some_and(|ord| rel_holds(*op, ord))
        }) {
            return Some(true);
        }
    }
    Some(false)
}
