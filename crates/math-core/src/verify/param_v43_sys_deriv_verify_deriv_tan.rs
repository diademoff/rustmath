//! Independent TCB verifier for Part A tangent-line and critical-value GP parameter sets.
//!
//! Strict TCB boundary: independent polynomial, surd, and exact-eval verification only.
#![forbid(unsafe_code)]

use std::collections::BTreeSet;

use crate::ast::{Confidence, Expr, RelOp, Step, SymbolId, VerifyFailure};
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::rational::extract_multivar_rational;
use crate::poly::unipoly::UniPoly;

use super::super::diff;
use super::super::obligations::VerificationContext;
use super::cad::{VPred1D, VQuery1D, v_verify_query_1d};
use super::claim::verify_oracle_against_claimed;
use super::num::{certified_tcb_roots, push_crit};
use super::parse::{VVarDom, v_collect_syms, v_has_deriv, v_pick_param};
use super::pred::v_parse_rat_pred;
use super::subst::{
    v_eq_multipoly, v_expand_derivs_and_eval, v_extract_fn_def, v_inline_fn, v_solve_linear_var,
    v_subst,
};

pub(super) fn try_verify_tan(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Option<Result<Confidence, VerifyFailure>> {
    try_verify_deriv_gp(ctx, step)
        .or_else(|| try_verify_rational_tan(ctx, step))
        .or_else(|| try_verify_parabola_tan(ctx, step))
}

fn try_verify_deriv_gp(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Option<Result<Confidence, VerifyFailure>> {
    let Expr::System(items) = ctx.original_problem else {
        return None;
    };
    if items.len() != 5 {
        return None;
    }
    let (fname, fvar, fbody) = v_extract_fn_def(&items[0])?;
    let param = v_pick_param(&fbody, &fvar, None, ctx.target_var)?;
    let d1 = diff::differentiate(&fbody, &fvar).ok()?;
    let crit = certified_tcb_roots(&UniPoly::from_expr(&d1, &fvar).ok()??)?;
    if crit.len() != 2 {
        return None;
    }
    let diff_e = eq_diff_v(&v_inline_fn(&items[4], &fname, &fvar, &fbody))?;
    let sub = v_subst(
        &v_subst(&diff_e, &SymbolId::new("x_1"), &crit[0].to_expr()),
        &SymbolId::new("x_2"),
        &crit[1].to_expr(),
    );
    let poly_a = UniPoly::from_expr(&sub, &param).ok()??;
    let mut crit_p = Vec::new();
    push_crit(&mut crit_p, poly_a.clone());
    Some(verify_oracle_against_claimed(
        ctx,
        step,
        &param,
        false,
        &crit_p,
        |pv| Some(poly_a.eval_surd(pv).ok()?.is_zero()),
    ))
}

fn try_verify_rational_tan(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Option<Result<Confidence, VerifyFailure>> {
    let Expr::System(items) = ctx.original_problem else {
        return None;
    };
    if items.len() != 5 || !v_has_deriv(ctx.original_problem) {
        return None;
    }
    let Expr::System(eqs) = v_expand_derivs_and_eval(ctx.original_problem)? else {
        return None;
    };
    let (y_s, x0_s, r_s) = (SymbolId::new("y"), SymbolId::new("x_0"), SymbolId::new("r"));
    let param = single_param_excl(&eqs, &[&y_s, &x0_s, &r_s], ctx.target_var)?;
    let (r_num, _) = extract_multivar_rational(&eq_diff_v(&eqs[2])?).ok()??;
    let (r_e, r_den) = v_solve_linear_var(&r_num, &r_s)?;
    let (y1r, y2r) = (eq_rhs_v(&eqs[0], &y_s)?, eq_rhs_v(&eqs[1], &y_s)?);
    let (x0_num, _) = extract_multivar_rational(&v_subst(
        &Expr::add(vec![y1r, Expr::mul(vec![Expr::int(-1), y2r])]),
        &r_s,
        &r_e,
    ))
    .ok()??;
    let (x0_e, _) = v_solve_linear_var(&x0_num, &x0_s)?;
    let (Expr::Rel(o3, l3, r3), Expr::Rel(o4, l4, r4)) =
        (v_subst(&eqs[3], &r_s, &r_e), v_subst(&eqs[4], &x0_s, &x0_e))
    else {
        return None;
    };
    let dx = SymbolId::new("__vdx");
    let q = VQuery1D::ForAll {
        dom: VVarDom::const_iv(Some((Rat::zero(), true)), Some((Rat::zero(), true))),
        pred: VPred1D::And(vec![
            v_parse_rat_pred(o3, &l3, &r3, &dx, &param)?,
            v_parse_rat_pred(o4, &l4, &r4, &dx, &param)?,
            v_parse_rat_pred(RelOp::Neq, &r_den.to_expr(), &Expr::int(0), &dx, &param)?,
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

fn try_verify_parabola_tan(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Option<Result<Confidence, VerifyFailure>> {
    let Expr::System(items) = ctx.original_problem else {
        return None;
    };
    if items.len() != 6 || !v_has_deriv(ctx.original_problem) {
        return None;
    }
    let Expr::System(eqs) = v_expand_derivs_and_eval(ctx.original_problem)? else {
        return None;
    };
    let (m_s, n_s, q_s, x2_s) = (
        SymbolId::new("m"),
        SymbolId::new("n"),
        SymbolId::new("q"),
        SymbolId::new("x_2"),
    );
    let a_s = single_param_excl(&eqs, &[&m_s, &n_s, &q_s, &x2_s], ctx.target_var)?;
    let (n_e, q_e, m_e, m_den) = v_elim_parabola(&eqs, &m_s, &n_s, &q_s)?;
    let sub_all = |e: &Expr| v_subst(&v_subst(&v_subst(e, &n_s, &n_e), &q_s, &q_e), &m_s, &m_e);
    let (num3, _) = extract_multivar_rational(&sub_all(&eq_diff_v(&eqs[3])?)).ok()??;
    let x2_a = MultiPoly::var(x2_s.clone())
        .checked_sub(&MultiPoly::var(a_s.clone()))
        .ok()?;
    let (x2_e, _) = v_solve_linear_var(&num3.exact_div_by(&x2_a).ok()??, &x2_s)?;
    let Expr::Rel(cop, cl, cr) = v_subst(&eqs[4], &x2_s, &x2_e) else {
        return None;
    };
    let dx = SymbolId::new("__vdx");
    let q = VQuery1D::ForAll {
        dom: VVarDom::const_iv(Some((Rat::zero(), true)), Some((Rat::zero(), true))),
        pred: VPred1D::And(vec![
            v_parse_rat_pred(cop, &cl, &cr, &dx, &a_s)?,
            v_parse_rat_pred(RelOp::Neq, &m_e, &Expr::int(0), &dx, &a_s)?,
            v_parse_rat_pred(RelOp::Neq, &m_den.to_expr(), &Expr::int(0), &dx, &a_s)?,
        ]),
    };
    Some(v_verify_query_1d(
        ctx,
        step,
        &a_s,
        &VVarDom::all_reals(),
        &q,
    ))
}

fn v_elim_parabola(
    eqs: &[Expr],
    m_s: &SymbolId,
    n_s: &SymbolId,
    q_s: &SymbolId,
) -> Option<(Expr, Expr, Expr, MultiPoly)> {
    let (e0, e1) = (v_eq_multipoly(&eqs[0])?, v_eq_multipoly(&eqs[1])?);
    if e1.degree_in(q_s) != 0 {
        return None;
    }
    let (n_e, _) = v_solve_linear_var(&e1, n_s)?;
    let (q_e, _) = v_solve_linear_var(
        &MultiPoly::from_expr(&v_subst(&e0.to_expr(), n_s, &n_e)).ok()??,
        q_s,
    )?;
    let (num2, _) = extract_multivar_rational(&v_subst(
        &v_subst(&eq_diff_v(&eqs[2])?, n_s, &n_e),
        q_s,
        &q_e,
    ))
    .ok()??;
    let (m_e, m_den) = v_solve_linear_var(&num2, m_s)?;
    Some((n_e, q_e, m_e, m_den))
}

fn eq_diff_v(expr: &Expr) -> Option<Expr> {
    let Expr::Rel(RelOp::Eq, l, r) = expr else {
        return None;
    };
    Some(Expr::add(vec![
        l.as_ref().clone(),
        Expr::mul(vec![Expr::int(-1), r.as_ref().clone()]),
    ]))
}

fn eq_rhs_v(expr: &Expr, lhs: &SymbolId) -> Option<Expr> {
    let Expr::Rel(RelOp::Eq, l, r) = expr else {
        return None;
    };
    (l.as_ref() == &Expr::Symbol(lhs.clone())).then(|| r.as_ref().clone())
}

fn single_param_excl(
    eqs: &[Expr],
    excl: &[&SymbolId],
    target: Option<&SymbolId>,
) -> Option<SymbolId> {
    let mut syms = BTreeSet::new();
    v_collect_syms(&Expr::system(eqs.to_vec()), &mut syms);
    for s in excl {
        syms.remove(*s);
    }
    if syms.len() != 1 {
        return None;
    }
    let p = syms.into_iter().next()?;
    target.is_none_or(|t| t == &p).then_some(p)
}
