//! Independent TCB verifier for Part A extended: homogeneous-scaled monotonicity,
//! bare radical-coefficient monotonicity, and named-extremum systems.
//!
//! Strict TCB boundary: independent polynomial, surd, and exact-eval verification only.
#![forbid(unsafe_code)]

use std::collections::BTreeSet;

use crate::ast::{Confidence, Expr, FuncKind, RelOp, Step, SymbolId, VerifyFailure};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::rational::extract_multivar_rational;
use crate::poly::unipoly::UniPoly;

use super::super::diff;
use super::super::obligations::VerificationContext;
use super::cad::{VPred1D, VQuery1D, v_verify_query_1d};
use super::claim::verify_oracle_against_claimed;
use super::num::{VBiPoly, push_crit, sign_one_sqrt, v_const_rat, v_rel_holds};
use super::parse::{
    VEndSpec, VVarDom, v_collect_syms, v_func_args, v_has_deriv, v_parse_binder, v_parse_var_dom,
    v_pick_param,
};
use super::pred::{find_v_sqrt, v_parse_rat_pred};
use super::subst::{v_expand_derivs_and_eval, v_extract_fn_def, v_replace_exact, v_subst};

pub(super) fn try_verify_ext(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Option<Result<Confidence, VerifyFailure>> {
    try_verify_homog_scaled(ctx, step)
        .or_else(|| try_verify_bare_rad_deriv(ctx, step))
        .or_else(|| try_verify_named_extrema(ctx, step))
        .or_else(|| super::deriv_tan::try_verify_tan(ctx, step))
}

fn try_verify_homog_scaled(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Option<Result<Confidence, VerifyFailure>> {
    let (p_sym, x, u_hi, lo_i, hi_i, body) = parse_homog_quantifiers(ctx.original_problem)?;
    let Expr::Rel(op, l, r) = v_expand_derivs_and_eval(body)? else {
        return None;
    };
    let mut syms = BTreeSet::new();
    v_collect_syms(
        &Expr::rel(op, l.as_ref().clone(), r.as_ref().clone()),
        &mut syms,
    );
    syms.remove(&x);
    syms.remove(&p_sym);
    if syms.len() != 1 {
        return None;
    }
    let q_sym = syms.into_iter().next()?;
    let u_sym = SymbolId::new("__vu");
    let diff_e = v_subst(
        &Expr::add(vec![
            l.as_ref().clone(),
            Expr::mul(vec![Expr::int(-1), r.as_ref().clone()]),
        ]),
        &x,
        &Expr::mul(vec![
            Expr::Symbol(p_sym.clone()),
            Expr::Symbol(u_sym.clone()),
        ]),
    );
    let mp = MultiPoly::from_expr(&diff_e).ok()??;
    let p_groups = mp.coeffs_in(&p_sym);
    if p_groups.len() != 1 {
        return None;
    }
    let (_, red) = p_groups.iter().next()?;
    let pred = v_parse_rat_pred(op, &red.to_expr(), &Expr::int(0), &u_sym, &q_sym)?;
    let u_dom = VVarDom::const_iv(Some((Rat::zero(), lo_i)), Some((u_hi, hi_i)));
    Some(v_verify_query_1d(
        ctx,
        step,
        &q_sym,
        &VVarDom::all_reals(),
        &VQuery1D::ForAll { dom: u_dom, pred },
    ))
}

fn parse_homog_quantifiers(expr: &Expr) -> Option<(SymbolId, SymbolId, Rat, bool, bool, &Expr)> {
    let [outer_b, inner] = v_func_args(expr, "forall_rel", 2)? else {
        return None;
    };
    let (p_sym, p_dom) = v_parse_binder(outer_b, None)?;
    if p_dom.ivs.len() != 1
        || p_dom.ivs[0].lo_incl
        || !matches!(p_dom.ivs[0].hi, VEndSpec::PosInf)
        || !matches!(&p_dom.ivs[0].lo, VEndSpec::Poly(p) if p.is_zero())
    {
        return None;
    }
    let [inner_b, body] = v_func_args(inner, "forall_rel", 2)? else {
        return None;
    };
    let (x, x_dom) = v_parse_binder(inner_b, Some(&p_sym))?;
    let iv = (x_dom.ivs.len() == 1).then(|| &x_dom.ivs[0])?;
    let (VEndSpec::Poly(xlo), VEndSpec::Poly(xhi)) = (&iv.lo, &iv.hi) else {
        return None;
    };
    if !xlo.is_zero()
        || xhi.degree() != Some(1)
        || !xhi.coeff(0).is_zero()
        || !xhi.coeff(1).is_positive()
    {
        return None;
    }
    Some((p_sym, x, xhi.coeff(1), iv.lo_incl, iv.hi_incl, body))
}

fn try_verify_bare_rad_deriv(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Option<Result<Confidence, VerifyFailure>> {
    let Expr::Rel(op, l, r) = ctx.original_problem else {
        return None;
    };
    if !v_has_deriv(ctx.original_problem)
        || !matches!(op, RelOp::Le | RelOp::Lt | RelOp::Ge | RelOp::Gt)
    {
        return None;
    }
    let exp = v_expand_derivs_and_eval(&Expr::add(vec![
        l.as_ref().clone(),
        Expr::mul(vec![Expr::int(-1), r.as_ref().clone()]),
    ]))?;
    let x = SymbolId::new("x");
    let param = v_pick_param(&exp, &x, None, ctx.target_var)?;
    let (rad_p, n_bp, d_bp, lead_op) = extract_bare_rad_parts(&exp, *op, &x, &param)?;
    let crit_polys = build_rad_ineq_crit(&rad_p, &n_bp, &d_bp)?;
    Some(verify_oracle_against_claimed(
        ctx,
        step,
        &param,
        false,
        &crit_polys,
        |pv| eval_single_sqrt_rat_at(&rad_p, &n_bp, &d_bp, lead_op, pv),
    ))
}

fn extract_bare_rad_parts(
    exp: &Expr,
    op: RelOp,
    x: &SymbolId,
    param: &SymbolId,
) -> Option<(UniPoly, VBiPoly, VBiPoly, RelOp)> {
    let rad = find_v_sqrt(exp)?;
    let rad_p = UniPoly::from_expr(&rad, param).ok()??;
    if rad_p.degree() != Some(1) {
        return None;
    }
    let s_sym = SymbolId::new("__vs");
    let repl = v_replace_exact(
        exp,
        &Expr::func(FuncKind::Sqrt, vec![rad]),
        &Expr::Symbol(s_sym.clone()),
    );
    let (num_mp, den_mp) = extract_multivar_rational(&repl).ok()??;
    if den_mp.degree_in(x) != 0 || den_mp.degree_in(&s_sym) != 0 {
        return None;
    }
    let groups = num_mp.coeffs_in(x);
    let max_d = groups.keys().next_back().copied()?;
    if max_d == 0 || max_d % 2 != 0 || groups.keys().any(|&k| k != 0 && k != max_d) {
        return None;
    }
    let c0_over_d = groups
        .get(&0)?
        .exact_div_by(&den_mp)
        .ok()??
        .as_constant()?
        .clone();
    let lead_op = if matches!(op, RelOp::Le | RelOp::Lt) && c0_over_d.is_negative() {
        RelOp::Le
    } else if matches!(op, RelOp::Ge | RelOp::Gt) && c0_over_d.is_positive() {
        RelOp::Ge
    } else {
        return None;
    };
    let (n_bp, d_bp) = (
        VBiPoly::from_multi(groups.get(&max_d)?, &s_sym, param)?,
        VBiPoly::from_multi(&den_mp, &s_sym, param)?,
    );
    (n_bp.deg_x() == Some(1) && d_bp.deg_x().unwrap_or(0) == 0)
        .then_some((rad_p, n_bp, d_bp, lead_op))
}

fn build_rad_ineq_crit(rad_p: &UniPoly, n_bp: &VBiPoly, d_bp: &VBiPoly) -> Option<Vec<UniPoly>> {
    let mut out = Vec::new();
    push_crit(&mut out, rad_p.clone());
    push_crit(&mut out, d_bp.coeff(0));
    let (c1, c0) = (n_bp.coeff(1), n_bp.coeff(0));
    let sq_diff = c1
        .checked_mul(&c1)
        .ok()?
        .checked_mul(rad_p)
        .ok()?
        .checked_sub(&c0.checked_mul(&c0).ok()?)
        .ok()?;
    push_crit(&mut out, sq_diff);
    Some(out)
}

fn eval_single_sqrt_rat_at(
    rad_p: &UniPoly,
    n_bp: &VBiPoly,
    d_bp: &VBiPoly,
    op: RelOp,
    pv: &QuadSurd,
) -> Option<bool> {
    let rv = rad_p.eval_surd(pv).ok()?;
    if rv.sign_real().ok()? == core::cmp::Ordering::Less {
        return Some(false);
    }
    let dv = d_bp.coeff(0).eval_surd(pv).ok()?;
    if dv.is_zero() {
        return Some(false);
    }
    let num_s = sign_one_sqrt(
        &n_bp.coeff(0).eval_surd(pv).ok()?,
        &n_bp.coeff(1).eval_surd(pv).ok()?,
        &rv,
    )?;
    let q_s = if dv.sign_real().ok()? == core::cmp::Ordering::Less {
        num_s.reverse()
    } else {
        num_s
    };
    Some(v_rel_holds(op, q_s))
}

fn try_verify_named_extrema(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Option<Result<Confidence, VerifyFailure>> {
    let Expr::System(items) = ctx.original_problem else {
        return None;
    };
    let (_, x, body) = v_extract_fn_def(items.first()?)?;
    let d1 = diff::differentiate(&body, &x).ok()?;
    let d2 = diff::differentiate(&d1, &x).ok()?;
    let (mut p_dom, mut spec) = (VVarDom::all_reals(), None);
    for it in &items[1..] {
        if let Some((p, dom)) = v_parse_binder(it, None)
            && !matches!(p.as_str(), "x_M" | "x_m" | "X_0" | "X_1")
        {
            p_dom = dom;
        } else if spec.is_none() {
            spec = Some(it);
        } else {
            return None;
        }
    }
    let param = v_pick_param(&body, &x, None, ctx.target_var)?;
    let query = v_named_extrema_query(spec?, &d1, &d2, &x, &param)?;
    Some(v_verify_query_1d(ctx, step, &param, &p_dom, &query))
}

fn v_named_extrema_query(
    spec: &Expr,
    d1: &Expr,
    d2: &Expr,
    x: &SymbolId,
    param: &SymbolId,
) -> Option<VQuery1D> {
    if let Expr::Rel(op, l, r) = spec
        && let Expr::Symbol(tag) = l.as_ref()
        && matches!(tag.as_str(), "x_M" | "x_m")
    {
        let sec = if tag.as_str() == "x_M" {
            RelOp::Lt
        } else {
            RelOp::Gt
        };
        return Some(VQuery1D::Exists {
            dom: VVarDom::all_reals(),
            pred: VPred1D::And(vec![
                v_parse_rat_pred(RelOp::Eq, d1, &Expr::int(0), x, param)?,
                v_parse_rat_pred(sec, d2, &Expr::int(0), x, param)?,
                v_parse_rat_pred(*op, &Expr::Symbol(x.clone()), r, x, param)?,
            ]),
        });
    }
    v_named_set_query(spec, d1, d2, x, param)
}

fn v_named_set_query(
    spec: &Expr,
    d1: &Expr,
    d2: &Expr,
    x: &SymbolId,
    param: &SymbolId,
) -> Option<VQuery1D> {
    if let Some([lhs, rhs]) = v_func_args(spec, "set_subset", 2)
        && matches!(lhs, Expr::Symbol(s) if s.as_str() == "X_0")
    {
        return Some(VQuery1D::SetSubset {
            dom1: VVarDom::all_reals(),
            pred1: VPred1D::And(vec![
                v_parse_rat_pred(RelOp::Eq, d1, &Expr::int(0), x, param)?,
                v_parse_rat_pred(RelOp::Neq, d2, &Expr::int(0), x, param)?,
            ]),
            nonempty: true,
            dom2: v_parse_var_dom(rhs, Some(param))?,
            pred2: VPred1D::True,
        });
    }
    let Expr::Rel(op, l, r) = spec else {
        return None;
    };
    let [inner] = v_func_args(l, "card_set", 1)? else {
        return None;
    };
    let [item] = v_func_args(inner, "set_list", 1)? else {
        return None;
    };
    let [Expr::Symbol(tag), dom_e] = v_func_args(item, "set_in", 2)? else {
        return None;
    };
    let k = (tag.as_str() == "x_0").then(|| v_const_rat(r).filter(Rat::is_integer))??;
    Some(VQuery1D::CardCmp {
        dom: v_parse_var_dom(dom_e, Some(param))?,
        pred: v_parse_rat_pred(RelOp::Eq, d1, &Expr::int(0), x, param)?,
        op: *op,
        target: usize::try_from(k.numer().to_i64()?).ok()?,
    })
}
