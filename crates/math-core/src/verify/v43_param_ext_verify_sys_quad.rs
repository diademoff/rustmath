//! Independent verifier for Family D1 (quadratic): parametric 2x2
//! linear+quadratic and two-circle systems.
#![forbid(unsafe_code)]

use core::cmp::Ordering;
use std::collections::BTreeMap;

use crate::ast::{Answer, BaseSet, Completeness, Confidence, Expr, RelOp, SymbolId, VerifyFailure};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;

use super::super::eval::eval_diff_is_zero;
use super::super::exact_eval::constant_expr_value;
use super::super::obligations::VerificationContext;
use super::v43_param_ext_verify_match::{decode_param_constraints, region_witnesses_tcb};
use super::v43_param_ext_verify_util::{v_certified_roots, v_diff_expr, v_mp_to_uni, v_subst};

pub(super) struct VQuadSys2 {
    vars: [SymbolId; 2],
    elim_v: SymbolId,
    keep_v: SymbolId,
    param: SymbolId,
    p0: MultiPoly,
    p1: MultiPoly,
    lin_expr: Expr,
    disc: UniPoly,
}

pub(super) fn v_extract_quad_sys2(
    eqs: &[Expr],
    vars: &[SymbolId; 2],
    param: &SymbolId,
) -> Option<VQuadSys2> {
    let (Expr::Rel(RelOp::Eq, l0, r0), Expr::Rel(RelOp::Eq, l1, r1)) = (&eqs[0], &eqs[1]) else {
        return None;
    };
    let p0 = MultiPoly::from_expr(&v_diff_expr(l0, r0)).ok()??;
    let p1 = MultiPoly::from_expr(&v_diff_expr(l1, r1)).ok()??;
    let (lin, quad) = v_find_lin_quad(&p0, &p1, vars)?;
    let (ei, ki, lin_expr) = v_solve_const_lin(&lin, vars)?;
    let (elim_v, keep_v) = (vars[ei].clone(), vars[ki].clone());
    let sub_mp = MultiPoly::from_expr(&v_subst(&quad.to_expr(), &elim_v, &lin_expr)).ok()??;
    if sub_mp.degree_in(&keep_v) != 2 {
        return None;
    }
    let cs = sub_mp.coeffs_in(&keep_v);
    let a_c = cs.get(&2)?.as_constant()?.clone();
    let b_u = v_mp_to_uni(cs.get(&1).unwrap_or(&MultiPoly::zero()), param)?;
    let c_u = v_mp_to_uni(cs.get(&0).unwrap_or(&MultiPoly::zero()), param)?;
    let disc = b_u
        .checked_mul(&b_u)
        .ok()?
        .checked_sub(
            &c_u.checked_scale(&a_c.checked_mul(&Rat::from_i64(4)).ok()?)
                .ok()?,
        )
        .ok()?;
    Some(VQuadSys2 {
        vars: vars.clone(),
        elim_v,
        keep_v,
        param: param.clone(),
        p0,
        p1,
        lin_expr,
        disc,
    })
}

pub(super) fn verify_quad_branch(
    ctx: &VerificationContext<'_>,
    qs: &VQuadSys2,
) -> Result<Confidence, VerifyFailure> {
    let pc = decode_param_constraints(ctx.active_domain, &qs.param)
        .ok_or(VerifyFailure::NonlinearTupleMismatch)?;
    let d_roots = v_certified_roots(&qs.disc).ok_or(VerifyFailure::NonlinearTupleMismatch)?;
    let wits = region_witnesses_tcb(&pc, &d_roots).ok_or(VerifyFailure::NonlinearTupleMismatch)?;
    for (pt, _) in &wits {
        verify_quad_at_param(ctx.answer, qs, pt)?;
    }
    Ok(Confidence::Proved)
}

fn verify_quad_at_param(
    answer: Option<&Answer>,
    qs: &VQuadSys2,
    p_val: &QuadSurd,
) -> Result<(), VerifyFailure> {
    let dv = qs
        .disc
        .eval_surd(p_val)
        .map_err(|_| VerifyFailure::NonlinearTupleMismatch)?;
    let d_sign = dv
        .sign_real()
        .map_err(|_| VerifyFailure::NonlinearTupleMismatch)?;
    match answer {
        Some(Answer::NoSolution {
            base_set: BaseSet::Real,
        }) => {
            if d_sign == Ordering::Less {
                Ok(())
            } else {
                Err(VerifyFailure::NoSolutionUnproved)
            }
        }
        Some(Answer::SolutionTuples {
            vars,
            tuples,
            completeness: Completeness::Complete,
        }) if *vars == qs.vars => {
            let expected_len = match d_sign {
                Ordering::Less => return Err(VerifyFailure::NonlinearTupleMismatch),
                Ordering::Equal => 1,
                Ordering::Greater => 2,
            };
            if tuples.len() != expected_len {
                return Err(VerifyFailure::NonlinearTupleMismatch);
            }
            verify_tuples_at_pt(tuples, qs, p_val)
        }
        _ => Err(VerifyFailure::NonlinearTupleMismatch),
    }
}

fn verify_tuples_at_pt(
    tuples: &[BTreeMap<SymbolId, Expr>],
    qs: &VQuadSys2,
    p_val: &QuadSurd,
) -> Result<(), VerifyFailure> {
    let p_expr = p_val.to_expr();
    let mut keep_vals = Vec::with_capacity(tuples.len());
    for tup in tuples {
        let kv_e = v_subst(
            tup.get(&qs.keep_v)
                .ok_or(VerifyFailure::NonlinearTupleMismatch)?,
            &qs.param,
            &p_expr,
        );
        let ev_e = v_subst(
            tup.get(&qs.elim_v)
                .ok_or(VerifyFailure::NonlinearTupleMismatch)?,
            &qs.param,
            &p_expr,
        );
        let kv = constant_expr_value(&kv_e).ok_or(VerifyFailure::NonlinearTupleMismatch)?;
        let ev = constant_expr_value(&ev_e).ok_or(VerifyFailure::NonlinearTupleMismatch)?;
        let lin_at = v_subst(
            &v_subst(&qs.lin_expr, &qs.param, &p_expr),
            &qs.keep_v,
            &kv_e,
        );
        if !eval_diff_is_zero(&ev_e, &lin_at) {
            return Err(VerifyFailure::NonlinearTupleMismatch);
        }
        if !poly_zero_at(&qs.p0, &qs.keep_v, &kv, &qs.elim_v, &ev, &qs.param, p_val)
            || !poly_zero_at(&qs.p1, &qs.keep_v, &kv, &qs.elim_v, &ev, &qs.param, p_val)
        {
            return Err(VerifyFailure::NonlinearTupleMismatch);
        }
        if keep_vals.iter().any(|prev: &QuadSurd| prev == &kv) {
            return Err(VerifyFailure::NonlinearTupleMismatch);
        }
        keep_vals.push(kv);
    }
    Ok(())
}

pub(super) fn verify_numeric_quad_branch(
    ctx: &VerificationContext<'_>,
    eqs: &[Expr],
    vars: &[SymbolId; 2],
) -> Option<Result<Confidence, VerifyFailure>> {
    let Answer::SolutionTuples {
        vars: ans_vars,
        tuples,
        completeness: Completeness::Complete,
    } = ctx.answer?
    else {
        return None;
    };
    if *ans_vars != *vars || tuples.len() != 1 {
        return None;
    }
    let (Expr::Rel(RelOp::Eq, l0, r0), Expr::Rel(RelOp::Eq, l1, r1)) = (&eqs[0], &eqs[1]) else {
        return None;
    };
    let p0 = MultiPoly::from_expr(&v_diff_expr(l0, r0)).ok()??;
    let p1 = MultiPoly::from_expr(&v_diff_expr(l1, r1)).ok()??;
    let (lin, quad) = v_find_lin_quad(&p0, &p1, vars)?;
    let (ei, ki, lin_expr) = v_solve_const_lin(&lin, vars)?;
    let sub_mp = MultiPoly::from_expr(&v_subst(&quad.to_expr(), &vars[ei], &lin_expr)).ok()??;
    let uni = v_mp_to_uni(&sub_mp, &vars[ki])?;
    if uni.degree() != Some(2) {
        return None;
    }
    let roots = v_certified_roots(&uni)?;
    if roots.len() != 1 {
        return Some(Err(VerifyFailure::NonlinearTupleMismatch));
    }
    let kv = constant_expr_value(tuples[0].get(&vars[ki])?)?;
    let ev = constant_expr_value(tuples[0].get(&vars[ei])?)?;
    let dummy = SymbolId::new("__d");
    let z = QuadSurd::from_rat(&Rat::zero());
    let ok = kv == roots[0]
        && poly_zero_at(&p0, &vars[ki], &kv, &vars[ei], &ev, &dummy, &z)
        && poly_zero_at(&p1, &vars[ki], &kv, &vars[ei], &ev, &dummy, &z);
    Some(if ok {
        Ok(Confidence::Proved)
    } else {
        Err(VerifyFailure::NonlinearTupleMismatch)
    })
}

fn poly_zero_at(
    p: &MultiPoly,
    k: &SymbolId,
    kv: &QuadSurd,
    e: &SymbolId,
    ev: &QuadSurd,
    param: &SymbolId,
    pv: &QuadSurd,
) -> bool {
    let e0 = v_subst(&p.to_expr(), param, &pv.to_expr());
    let e1 = v_subst(&e0, k, &kv.to_expr());
    let e2 = v_subst(&e1, e, &ev.to_expr());
    eval_diff_is_zero(&e2, &Expr::int(0))
}

fn v_find_lin_quad(
    p0: &MultiPoly,
    p1: &MultiPoly,
    vars: &[SymbolId; 2],
) -> Option<(MultiPoly, MultiPoly)> {
    let is_lin = |p: &MultiPoly| {
        p.degree_in(&vars[0]) <= 1 && p.degree_in(&vars[1]) <= 1 && !v_has_xy(p, vars)
    };
    let is_quad = |p: &MultiPoly| {
        p.terms()
            .keys()
            .map(|m| m.get(&vars[0]).copied().unwrap_or(0) + m.get(&vars[1]).copied().unwrap_or(0))
            .max()
            .unwrap_or(0)
            == 2
    };
    if is_lin(p0) && is_quad(p1) {
        return Some((p0.clone(), p1.clone()));
    }
    if is_lin(p1) && is_quad(p0) {
        return Some((p1.clone(), p0.clone()));
    }
    if v_has_xy(p0, vars) || v_has_xy(p1, vars) {
        return None;
    }
    let c0x = p0.coeffs_in(&vars[0]).get(&2)?.as_constant()?.clone();
    let c0y = p0.coeffs_in(&vars[1]).get(&2)?.as_constant()?.clone();
    let c1x = p1.coeffs_in(&vars[0]).get(&2)?.as_constant()?.clone();
    let c1y = p1.coeffs_in(&vars[1]).get(&2)?.as_constant()?.clone();
    let ratio = c0x.checked_div(&c1x).ok()?;
    if c0y.checked_div(&c1y).ok()? != ratio {
        return None;
    }
    let diff = p0.checked_sub(&p1.checked_scale(&ratio).ok()?).ok()?;
    (is_lin(&diff) && is_quad(p0)).then_some((diff, p0.clone()))
}

pub(super) fn v_has_xy(p: &MultiPoly, vars: &[SymbolId; 2]) -> bool {
    p.terms().keys().any(|m| {
        m.get(&vars[0]).copied().unwrap_or(0) > 0 && m.get(&vars[1]).copied().unwrap_or(0) > 0
    })
}

fn v_solve_const_lin(lin: &MultiPoly, vars: &[SymbolId; 2]) -> Option<(usize, usize, Expr)> {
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
        return Some((ei, ki, rest.checked_scale(&scale).ok()?.to_expr()));
    }
    None
}
