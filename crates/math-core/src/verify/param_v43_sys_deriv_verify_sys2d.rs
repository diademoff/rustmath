//! Independent TCB verifier for Part C1 core: quantified 2x2 linear elimination
//! and conic unique-point Sylvester criterion.
//!
//! Strict TCB boundary: independent polynomial, surd, and exact-eval verification only.
#![forbid(unsafe_code)]

use std::collections::BTreeSet;

use crate::ast::{Confidence, Expr, RelOp, Step, SymbolId, VerifyFailure};
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::rational::extract_multivar_rational;
use crate::poly::unipoly::UniPoly;

use super::super::obligations::VerificationContext;
use super::cad::{VPred1D, VQuery1D, v_verify_query_1d};
use super::num::{VBiPoly, certified_tcb_roots, v_const_rat, v_flip_op};
use super::parse::{VVarDom, v_collect_syms, v_func_args, v_parse_binder, v_parse_tuple_vars};
use super::pred::{v_parse_rat_pred, v_unwrap_param_wrapper};
use super::subst::{v_eq_multipoly, v_solve_linear_var, v_subst};

pub(super) fn try_verify(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Option<Result<Confidence, VerifyFailure>> {
    let (wrapped, core) = v_unwrap_param_wrapper(ctx.original_problem);
    let (explicit_p, param_dom) = match wrapped {
        Some((p, d)) => (Some(p), d),
        None => (None, VVarDom::all_reals()),
    };
    try_v_quant_2x2(ctx, step, core, explicit_p.as_ref())
        .or_else(|| try_v_conic_uniq(ctx, step, core, explicit_p.as_ref()))
        .or_else(|| {
            super::sys2d_elim::try_v_2d_elim(ctx, step, core, &param_dom, explicit_p.as_ref())
        })
        .or_else(|| super::sys2d_ext::try_verify_ext(ctx, step))
}

fn try_v_quant_2x2(
    ctx: &VerificationContext<'_>,
    step: &Step,
    expr: &Expr,
    exp_p: Option<&SymbolId>,
) -> Option<Result<Confidence, VerifyFailure>> {
    let [fb, inner] = v_func_args(expr, "forall_rel", 2)? else {
        return None;
    };
    let (b_sym, _) = v_parse_binder(fb, None)?;
    let [eb, sys_e] = v_func_args(inner, "exists_rel", 2)? else {
        return None;
    };
    let tuple = v_extract_tuple(eb)?;
    let Expr::System(eqs) = sys_e else {
        return None;
    };
    if eqs.len() != 2 || !(2..=3).contains(&tuple.len()) {
        return None;
    }
    let (p1, p2) = (v_eq_multipoly(&eqs[0])?, v_eq_multipoly(&eqs[1])?);
    let (x, y, z_opt) = v_partition_lin(&tuple, &p1, &p2)?;
    let param = v_find_param(sys_e, &tuple, &b_sym, exp_p, ctx.target_var)?;
    let (m, rhs) = v_extract_lin_b(&p1, &p2, &x, &y, &b_sym)?;
    let det = m[0][0]
        .checked_mul(&m[1][1])
        .ok()?
        .checked_sub(&m[0][1].checked_mul(&m[1][0]).ok()?)
        .ok()?;
    let qs = build_v_quant_queries(&m, &rhs, &det, &b_sym, z_opt.as_ref(), &param)?;
    let q = if qs.is_empty() {
        VQuery1D::ForAll {
            dom: VVarDom::all_reals(),
            pred: VPred1D::True,
        }
    } else {
        VQuery1D::And(qs)
    };
    Some(v_verify_query_1d(
        ctx,
        step,
        &param,
        &VVarDom::all_reals(),
        &q,
    ))
}

fn build_v_quant_queries(
    m: &[[UniPoly; 2]; 2],
    rhs: &[MultiPoly; 2],
    det: &UniPoly,
    b_sym: &SymbolId,
    z_opt: Option<&SymbolId>,
    param: &SymbolId,
) -> Option<Vec<VQuery1D>> {
    let mut queries = Vec::new();
    for br in certified_tcb_roots(det)? {
        if !br.b().is_zero() {
            return None;
        }
        let compat = v_build_compat(m, rhs, b_sym, br.a())?;
        if let Some(z) = z_opt {
            queries.push(VQuery1D::Exists {
                dom: VVarDom::all_reals(),
                pred: v_parse_rat_pred(RelOp::Eq, &compat, &Expr::int(0), z, param)?,
            });
        } else {
            queries.push(VQuery1D::ForAll {
                dom: VVarDom::const_iv(Some((Rat::zero(), true)), Some((Rat::zero(), true))),
                pred: v_parse_rat_pred(
                    RelOp::Eq,
                    &compat,
                    &Expr::int(0),
                    &SymbolId::new("__vdz"),
                    param,
                )?,
            });
        }
    }
    Some(queries)
}

fn v_partition_lin(
    vars: &[SymbolId],
    p1: &MultiPoly,
    p2: &MultiPoly,
) -> Option<(SymbolId, SymbolId, Option<SymbolId>)> {
    let cross = |p: &MultiPoly, v: &SymbolId| {
        p.terms().keys().any(|m| {
            m.get(v).copied().unwrap_or(0) > 0
                && vars
                    .iter()
                    .any(|o| o != v && m.get(o).copied().unwrap_or(0) > 0)
        })
    };
    let (mut lin, mut nl) = (Vec::new(), Vec::new());
    for v in vars {
        if p1.degree_in(v) <= 1 && p2.degree_in(v) <= 1 && !cross(p1, v) && !cross(p2, v) {
            lin.push(v.clone());
        } else {
            nl.push(v.clone());
        }
    }
    if vars.len() == 2 && lin.len() == 2 {
        return Some((lin.remove(0), lin.remove(0), None));
    }
    if vars.len() == 3 && lin.len() >= 2 {
        let z = if nl.len() == 1 {
            nl.remove(0)
        } else {
            lin.pop()?
        };
        return Some((lin.remove(0), lin.remove(0), Some(z)));
    }
    None
}

fn v_extract_lin_b(
    p1: &MultiPoly,
    p2: &MultiPoly,
    x: &SymbolId,
    y: &SymbolId,
    b: &SymbolId,
) -> Option<([[UniPoly; 2]; 2], [MultiPoly; 2])> {
    let (mut rows, mut rhs) = (Vec::with_capacity(2), Vec::with_capacity(2));
    for p in [p1, p2] {
        let cx = p
            .coeffs_in(x)
            .get(&1)
            .cloned()
            .unwrap_or_else(MultiPoly::zero);
        let cy = p
            .coeffs_in(y)
            .get(&1)
            .cloned()
            .unwrap_or_else(MultiPoly::zero);
        let rem = p
            .coeffs_in(x)
            .get(&0)
            .cloned()
            .unwrap_or_else(MultiPoly::zero)
            .coeffs_in(y)
            .get(&0)
            .cloned()
            .unwrap_or_else(MultiPoly::zero)
            .checked_neg()
            .ok()?;
        rows.push([
            UniPoly::from_expr(&cx.to_expr(), b).ok()??,
            UniPoly::from_expr(&cy.to_expr(), b).ok()??,
        ]);
        rhs.push(rem);
    }
    Some((
        [rows.remove(0), rows.remove(0)],
        [rhs.remove(0), rhs.remove(0)],
    ))
}

fn v_build_compat(
    m: &[[UniPoly; 2]; 2],
    rhs: &[MultiPoly; 2],
    b: &SymbolId,
    bv: &Rat,
) -> Option<Expr> {
    let (a00, a01, a10, a11) = (
        m[0][0].eval_rat(bv).ok()?,
        m[0][1].eval_rat(bv).ok()?,
        m[1][0].eval_rat(bv).ok()?,
        m[1][1].eval_rat(bv).ok()?,
    );
    let cb = MultiPoly::constant(bv.clone());
    let (r0, r1) = (
        rhs[0].substitute_var(b, &cb).ok()?,
        rhs[1].substitute_var(b, &cb).ok()?,
    );
    let c = if !a00.is_zero() {
        r1.checked_scale(&a00)
            .ok()?
            .checked_sub(&r0.checked_scale(&a10).ok()?)
            .ok()?
    } else if !a01.is_zero() {
        r1.checked_scale(&a01)
            .ok()?
            .checked_sub(&r0.checked_scale(&a11).ok()?)
            .ok()?
    } else {
        r0
    };
    Some(c.to_expr())
}

fn try_v_conic_uniq(
    ctx: &VerificationContext<'_>,
    step: &Step,
    expr: &Expr,
    exp_p: Option<&SymbolId>,
) -> Option<Result<Confidence, VerifyFailure>> {
    let [binder, body] = v_func_args(expr, "exists_uniq_rel", 2)? else {
        return None;
    };
    let (x, y, poly) = extract_v_conic_poly(&v_extract_tuple(binder)?, body)?;
    let param = v_find_param(
        &poly.to_expr(),
        &[x.clone(), y.clone()],
        &SymbolId::new("__vn"),
        exp_p,
        ctx.target_var,
    )?;
    let (det2, det3) = super::sys2d_ext::v_conic_dets(&poly, &x, &y, &param)?;
    let q = VQuery1D::ForAll {
        dom: VVarDom::const_iv(Some((Rat::zero(), true)), Some((Rat::zero(), true))),
        pred: VPred1D::And(vec![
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

fn extract_v_conic_poly(
    tuple: &[SymbolId],
    body: &Expr,
) -> Option<(SymbolId, SymbolId, MultiPoly)> {
    match (tuple, body) {
        ([x, y], rel @ Expr::Rel(RelOp::Eq, _, _)) => {
            Some((x.clone(), y.clone(), v_eq_multipoly(rel)?))
        }
        ([x, y, z], Expr::System(eqs)) if eqs.len() == 2 => {
            let (p0, p1) = (v_eq_multipoly(&eqs[0])?, v_eq_multipoly(&eqs[1])?);
            let (ep, se) =
                if p1.degree_in(z) == 1 && p1.coeffs_in(z).get(&1)?.as_constant().is_some() {
                    (p0, p1)
                } else if p0.degree_in(z) == 1 && p0.coeffs_in(z).get(&1)?.as_constant().is_some() {
                    (p1, p0)
                } else {
                    return None;
                };
            let (ze, _) = v_solve_linear_var(&se, z)?;
            Some((
                x.clone(),
                y.clone(),
                extract_multivar_rational(&v_subst(&ep.to_expr(), z, &ze))
                    .ok()??
                    .0,
            ))
        }
        _ => None,
    }
}

pub(super) fn v_extract_tuple(expr: &Expr) -> Option<Vec<SymbolId>> {
    if let Some(vs) = v_parse_tuple_vars(expr) {
        return Some(vs);
    }
    let [tup, _] = v_func_args(expr, "set_in", 2)? else {
        return None;
    };
    v_parse_tuple_vars(tup)
}

pub(super) fn v_find_param(
    expr: &Expr,
    tuple: &[SymbolId],
    extra: &SymbolId,
    exp_p: Option<&SymbolId>,
    target: Option<&SymbolId>,
) -> Option<SymbolId> {
    let mut syms = BTreeSet::new();
    v_collect_syms(expr, &mut syms);
    for v in tuple {
        syms.remove(v);
    }
    syms.remove(extra);
    if syms.len() != 1 {
        return None;
    }
    let p = syms.into_iter().next()?;
    (exp_p.is_none_or(|e| e == &p) && target.is_none_or(|t| t == &p)).then_some(p)
}

pub(super) fn v_parse_2d_card(expr: &Expr) -> Option<(Vec<SymbolId>, &Expr, RelOp, usize, bool)> {
    if let Some([b, body]) = v_func_args(expr, "exists_rel", 2) {
        return Some((v_extract_tuple(b)?, body, RelOp::Ge, 1, true));
    }
    if let Some([b, body]) = v_func_args(expr, "exists_uniq_rel", 2) {
        return Some((v_extract_tuple(b)?, body, RelOp::Eq, 1, false));
    }
    let Expr::Rel(op, l, r) = expr else {
        return None;
    };
    let (sb, eff_op, k) = match (v_func_args(l, "card_set", 1), v_const_rat(r)) {
        (Some([sb]), Some(v)) if v.is_integer() => {
            (sb, *op, usize::try_from(v.numer().to_i64()?).ok()?)
        }
        _ => match (v_const_rat(l), v_func_args(r, "card_set", 1)) {
            (Some(v), Some([sb])) if v.is_integer() => (
                sb,
                v_flip_op(*op),
                usize::try_from(v.numer().to_i64()?).ok()?,
            ),
            _ => return None,
        },
    };
    let [b, body] = v_func_args(sb, "set_builder", 2)? else {
        return None;
    };
    Some((v_extract_tuple(b)?, body, eff_op, k, false))
}
