//! Family D1 (quadratic): Parametric 2x2 linear+quadratic and two-circle systems.
#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use crate::ast::{
    Answer, BaseSet, Completeness, Condition, Expr, FuncKind, Guard, MethodId, RelOp, Report,
    Solution, SymbolId,
};
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;

use super::v43_param_ext_build::{RawBranch, finalize_conditional};
use super::v43_param_ext_util::{
    clean_expr, diff_expr, exact_poly_sqrt, mp_to_uni, rat_expr, subst_expr,
};

struct QuadSysData<'a> {
    vars: &'a [SymbolId; 2],
    elim_v: &'a SymbolId,
    keep_v: &'a SymbolId,
    param: &'a SymbolId,
    lin_expr: &'a Expr,
    inv_2a: Rat,
    mid_u: UniPoly,
    disc: UniPoly,
}

/// Solves 2x2 linear+quadratic or two-circle parametric systems into `SolutionTuples`.
pub(super) fn try_solve_quad_sys2(
    problem: &Expr,
    eqs: &[Expr],
    vars: &[SymbolId; 2],
    param: &SymbolId,
) -> Option<(Solution, Report)> {
    let (Expr::Rel(RelOp::Eq, l0, r0), Expr::Rel(RelOp::Eq, l1, r1)) = (&eqs[0], &eqs[1]) else {
        return None;
    };
    let p0 = MultiPoly::from_expr(&diff_expr(l0, r0)).ok()??;
    let p1 = MultiPoly::from_expr(&diff_expr(l1, r1)).ok()??;
    let (lin, quad) = find_lin_and_quad(&p0, &p1, vars)?;
    let (elim_idx, keep_idx, lin_expr) = solve_const_linear_elim(&lin, vars)?;
    let (elim_v, keep_v) = (&vars[elim_idx], &vars[keep_idx]);
    let sub_e = subst_expr(&quad.to_expr(), elim_v, &lin_expr);
    let sub_mp = MultiPoly::from_expr(&sub_e).ok()??;
    if sub_mp.degree_in(keep_v) != 2 {
        return None;
    }
    let cs = sub_mp.coeffs_in(keep_v);
    let a_c = cs.get(&2)?.as_constant()?.clone();
    let b_u = mp_to_uni(cs.get(&1).unwrap_or(&MultiPoly::zero()), param)?;
    let c_u = mp_to_uni(cs.get(&0).unwrap_or(&MultiPoly::zero()), param)?;
    let disc = b_u
        .checked_mul(&b_u)
        .ok()?
        .checked_sub(
            &c_u.checked_scale(&a_c.checked_mul(&Rat::from_i64(4)).ok()?)
                .ok()?,
        )
        .ok()?;
    if disc.degree().is_none_or(|d| d == 0 || d > 2) {
        return None;
    }
    let inv_2a = a_c
        .checked_mul(&Rat::from_i64(2))
        .ok()?
        .checked_recip()
        .ok()?;
    let mid_u = b_u.checked_neg().ok()?.checked_scale(&inv_2a).ok()?;
    let data = QuadSysData {
        vars,
        elim_v,
        keep_v,
        param,
        lin_expr: &lin_expr,
        inv_2a,
        mid_u,
        disc,
    };
    build_quad_sys_branches(problem, &data)
}

fn find_lin_and_quad(
    p0: &MultiPoly,
    p1: &MultiPoly,
    vars: &[SymbolId; 2],
) -> Option<(MultiPoly, MultiPoly)> {
    if is_linear_in_pair(p0, vars) && is_quad_in_pair(p1, vars) {
        return Some((p0.clone(), p1.clone()));
    }
    if is_linear_in_pair(p1, vars) && is_quad_in_pair(p0, vars) {
        return Some((p1.clone(), p0.clone()));
    }
    let (c0x, c0y) = (sq_const_coeff(p0, &vars[0])?, sq_const_coeff(p0, &vars[1])?);
    let (c1x, c1y) = (sq_const_coeff(p1, &vars[0])?, sq_const_coeff(p1, &vars[1])?);
    if has_xy(p0, vars) || has_xy(p1, vars) {
        return None;
    }
    let ratio = c0x.checked_div(&c1x).ok()?;
    if c0y.checked_div(&c1y).ok()? != ratio {
        return None;
    }
    let diff = p0.checked_sub(&p1.checked_scale(&ratio).ok()?).ok()?;
    (is_linear_in_pair(&diff, vars) && is_quad_in_pair(p0, vars)).then_some((diff, p0.clone()))
}

fn is_linear_in_pair(p: &MultiPoly, vars: &[SymbolId; 2]) -> bool {
    p.degree_in(&vars[0]) <= 1 && p.degree_in(&vars[1]) <= 1 && !has_xy(p, vars)
}

fn is_quad_in_pair(p: &MultiPoly, vars: &[SymbolId; 2]) -> bool {
    p.terms()
        .keys()
        .map(|m| m.get(&vars[0]).copied().unwrap_or(0) + m.get(&vars[1]).copied().unwrap_or(0))
        .max()
        .unwrap_or(0)
        == 2
}

fn has_xy(p: &MultiPoly, vars: &[SymbolId; 2]) -> bool {
    p.terms().keys().any(|m| {
        m.get(&vars[0]).copied().unwrap_or(0) > 0 && m.get(&vars[1]).copied().unwrap_or(0) > 0
    })
}

fn sq_const_coeff(p: &MultiPoly, v: &SymbolId) -> Option<Rat> {
    if p.degree_in(v) != 2 {
        return None;
    }
    p.coeffs_in(v).get(&2)?.as_constant().cloned()
}

fn solve_const_linear_elim(lin: &MultiPoly, vars: &[SymbolId; 2]) -> Option<(usize, usize, Expr)> {
    for (ei, ki) in [(1usize, 0usize), (0, 1)] {
        if lin.degree_in(&vars[ei]) != 1 {
            continue;
        }
        let cs = lin.coeffs_in(&vars[ei]);
        let Some(c) = cs.get(&1).and_then(MultiPoly::as_constant) else {
            continue;
        };
        let rest = cs.get(&0).cloned().unwrap_or_else(MultiPoly::zero);
        let scale = c.neg_val().checked_recip().ok()?;
        let expr = clean_expr(rest.checked_scale(&scale).ok()?.to_expr());
        return Some((ei, ki, expr));
    }
    None
}

fn build_quad_sys_branches(problem: &Expr, d: &QuadSysData<'_>) -> Option<(Solution, Report)> {
    let (guard_expr, flip_sign, lin_root) = normalize_disc_guard(&d.disc, d.param)?;
    let (lt_op, gt_op) = if flip_sign {
        (RelOp::Gt, RelOp::Lt)
    } else {
        (RelOp::Lt, RelOp::Gt)
    };
    let eq_tuple = build_eq_tuple(d, lin_root.as_ref())?;
    let two_tuples = build_pos_tuples(d);
    let branches = vec![
        RawBranch {
            condition: Condition::from_guards([Guard::new(lt_op, guard_expr.clone())]),
            answer: Answer::NoSolution {
                base_set: BaseSet::Real,
            },
            rule: "param_v43_quad_case",
        },
        RawBranch {
            condition: Condition::from_guards([Guard::zero(guard_expr.clone())]),
            answer: Answer::SolutionTuples {
                vars: d.vars.to_vec(),
                tuples: vec![eq_tuple],
                completeness: Completeness::Complete,
            },
            rule: "param_v43_quad_case",
        },
        RawBranch {
            condition: Condition::from_guards([Guard::new(gt_op, guard_expr)]),
            answer: Answer::SolutionTuples {
                vars: d.vars.to_vec(),
                tuples: two_tuples,
                completeness: Completeness::Complete,
            },
            rule: "param_v43_quad_case",
        },
    ];
    finalize_conditional(
        problem,
        d.vars.to_vec(),
        MethodId::SystemParametric,
        branches,
    )
}

fn build_eq_tuple(d: &QuadSysData<'_>, lin_root: Option<&Rat>) -> Option<BTreeMap<SymbolId, Expr>> {
    let kv_e = match lin_root {
        Some(r) => rat_expr(&d.mid_u.eval_rat(r).ok()?),
        None => clean_expr(d.mid_u.to_expr(d.param)),
    };
    let ev_raw = subst_expr(d.lin_expr, d.keep_v, &kv_e);
    let ev_e = match lin_root {
        Some(r) => clean_expr(subst_expr(&ev_raw, d.param, &rat_expr(r))),
        None => clean_expr(ev_raw),
    };
    Some(make_tuple(d.elim_v, ev_e, d.keep_v, kv_e))
}

fn build_pos_tuples(d: &QuadSysData<'_>) -> Vec<BTreeMap<SymbolId, Expr>> {
    let sd_e = match exact_poly_sqrt(&d.disc) {
        Some(q) => clean_expr(q.to_expr(d.param)),
        None => Expr::func(FuncKind::Sqrt, vec![clean_expr(d.disc.to_expr(d.param))]),
    };
    let delta = clean_expr(Expr::mul(vec![rat_expr(&d.inv_2a.abs()), sd_e]));
    let k1 = clean_expr(Expr::add(vec![
        d.mid_u.to_expr(d.param),
        Expr::mul(vec![Expr::int(-1), delta.clone()]),
    ]));
    let k2 = clean_expr(Expr::add(vec![d.mid_u.to_expr(d.param), delta]));
    let mut out = vec![
        make_tuple(
            d.elim_v,
            clean_expr(subst_expr(d.lin_expr, d.keep_v, &k1)),
            d.keep_v,
            k1,
        ),
        make_tuple(
            d.elim_v,
            clean_expr(subst_expr(d.lin_expr, d.keep_v, &k2)),
            d.keep_v,
            k2,
        ),
    ];
    out.sort();
    out
}

fn normalize_disc_guard(disc: &UniPoly, param: &SymbolId) -> Option<(Expr, bool, Option<Rat>)> {
    let flip = disc.leading_coeff()?.is_negative();
    let monic = disc.monic().ok()?;
    let lin_root = (monic.degree() == Some(1)).then(|| monic.coeff(0).neg_val());
    Some((clean_expr(monic.to_expr(param)), flip, lin_root))
}

fn make_tuple(v1: &SymbolId, e1: Expr, v2: &SymbolId, e2: Expr) -> BTreeMap<SymbolId, Expr> {
    let mut m = BTreeMap::new();
    m.insert(v1.clone(), e1);
    m.insert(v2.clone(), e2);
    m
}
