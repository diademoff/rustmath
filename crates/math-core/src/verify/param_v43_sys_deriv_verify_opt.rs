//! Independent TCB verifier for Part C2 parameter-set queries: parametric 1D
//! `opt_min`/`opt_max` inequalities and coercive piecewise-abs / radical quadratics.
//!
//! Strict TCB boundary: independent polynomial, surd, and exact-eval verification only.
#![forbid(unsafe_code)]

use crate::ast::{Confidence, Expr, FuncKind, RelOp, Step, SymbolId, VerifyFailure};
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;

use super::super::obligations::VerificationContext;
use super::cad::{VPred1D, VQuery1D, v_verify_query_1d};
use super::num::{v_const_rat, v_flip_op};
use super::parse::{VEndSpec, VVarDom, v_func_args, v_parse_binder, v_pick_param};
use super::pred::v_parse_rat_pred;
use super::subst::v_replace_exact;
use super::trans::v_rewrite_exp_poly;

pub(super) fn try_verify(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Option<Result<Confidence, VerifyFailure>> {
    try_v_opt_ineq(ctx, step)
        .or_else(|| super::opt_ext::try_v_max2_min2(ctx, step))
        .or_else(|| super::opt_ext::try_v_argmin_in(ctx, step))
}

fn try_v_opt_ineq(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Option<Result<Confidence, VerifyFailure>> {
    let Expr::Rel(op, l, r) = ctx.original_problem else {
        return None;
    };
    let (is_min, binder, body, eff_op, bound_e) = v_extract_opt_rel(*op, l, r)?;
    let (x, dom) = v_parse_binder(binder, None)?;
    let param = v_pick_param(body, &x, None, ctx.target_var)?;
    if !is_min
        && v_is_unbounded_reals(&dom)
        && let Some(q) = v_quad_rad_opt_max_q(body, eff_op, bound_e, &x, &param)
    {
        return Some(v_verify_query_1d(
            ctx,
            step,
            &param,
            &VVarDom::all_reals(),
            &q,
        ));
    }
    let is_compact = v_compact_endpoints(&dom).is_some();
    if !is_compact && !(v_is_unbounded_reals(&dom) && v_is_coercive(body, &x, is_min)) {
        return None;
    }
    let use_forall = match (is_min, eff_op) {
        (true, RelOp::Gt | RelOp::Ge) | (false, RelOp::Lt | RelOp::Le) => true,
        (true, RelOp::Lt | RelOp::Le) | (false, RelOp::Gt | RelOp::Ge) => false,
        _ => return None,
    };
    let (eff_dom, pred) = v_build_opt_pred(body, eff_op, bound_e, &x, &dom, &param)?;
    let q = if use_forall {
        VQuery1D::ForAll { dom: eff_dom, pred }
    } else {
        VQuery1D::Exists { dom: eff_dom, pred }
    };
    Some(v_verify_query_1d(
        ctx,
        step,
        &param,
        &VVarDom::all_reals(),
        &q,
    ))
}

fn v_extract_opt_rel<'a>(
    op: RelOp,
    l: &'a Expr,
    r: &'a Expr,
) -> Option<(bool, &'a Expr, &'a Expr, RelOp, &'a Expr)> {
    if let Some([b, f]) = v_func_args(l, "opt_min", 2) {
        return Some((true, b, f, op, r));
    }
    if let Some([b, f]) = v_func_args(l, "opt_max", 2) {
        return Some((false, b, f, op, r));
    }
    if let Some([b, f]) = v_func_args(r, "opt_min", 2) {
        return Some((true, b, f, v_flip_op(op), l));
    }
    if let Some([b, f]) = v_func_args(r, "opt_max", 2) {
        return Some((false, b, f, v_flip_op(op), l));
    }
    None
}

fn v_build_opt_pred(
    body: &Expr,
    op: RelOp,
    bound_e: &Expr,
    x: &SymbolId,
    dom: &VVarDom,
    param: &SymbolId,
) -> Option<(VVarDom, VPred1D)> {
    if let Some(p) = v_parse_rat_pred(op, body, bound_e, x, param) {
        return Some((dom.clone(), p));
    }
    let (lo_r, hi_r) = v_compact_endpoints(dom)?;
    if !lo_r.is_integer() || !hi_r.is_integer() {
        return None;
    }
    let (lo_i, hi_i) = (
        i32::try_from(lo_r.numer().to_i64()?).ok()?,
        i32::try_from(hi_r.numer().to_i64()?).ok()?,
    );
    let diff = Expr::add(vec![
        body.clone(),
        Expr::mul(vec![Expr::int(-1), bound_e.clone()]),
    ]);
    let t_sym = SymbolId::new("__vet");
    for base in [2i64, 3, 5] {
        let Some(rw) = v_rewrite_exp_poly(&diff, x, &t_sym, Some(base), false) else {
            continue;
        };
        if let Some(p) = v_parse_rat_pred(op, &rw, &Expr::int(0), &t_sym, param) {
            let b_r = Rat::from_i64(base);
            return Some((
                VVarDom::const_iv(
                    Some((b_r.checked_pow(lo_i).ok()?, true)),
                    Some((b_r.checked_pow(hi_i).ok()?, true)),
                ),
                p,
            ));
        }
    }
    None
}

fn v_is_coercive(expr: &Expr, x: &SymbolId, is_min: bool) -> bool {
    let want = if is_min { 1 } else { -1 };
    let terms = match expr {
        Expr::Add(xs) => xs.as_slice(),
        other => core::slice::from_ref(other),
    };
    let mut has_q = false;
    for t in terms {
        let Some((deg, sign)) = v_term_asym(t, x) else {
            return false;
        };
        if deg == 2 {
            if sign != want {
                return false;
            }
            has_q = true;
        } else if deg > 2 {
            return false;
        }
    }
    has_q
}

fn v_term_asym(term: &Expr, x: &SymbolId) -> Option<(u32, i8)> {
    if !term.free_symbols().contains(x) {
        return Some((0, 0));
    }
    if let Ok(Some(mp)) = MultiPoly::from_expr(term) {
        let d = mp.degree_in(x);
        if d <= 1 {
            return Some((d, 0));
        }
        return (d == 2).then(|| {
            let cs = mp.coeffs_in(x);
            let c2 = cs.get(&2)?.as_constant()?;
            Some((2, if c2.is_positive() { 1 } else { -1 }))
        })?;
    }
    let (scale, inner) = match term {
        Expr::Func(FuncKind::Abs, a) if a.len() == 1 => (Rat::one(), &a[0]),
        Expr::Mul(xs) if xs.len() == 2 => {
            match (v_const_rat(&xs[0]), &xs[1], &xs[0], v_const_rat(&xs[1])) {
                (Some(c), Expr::Func(FuncKind::Abs, a), _, _)
                | (_, _, Expr::Func(FuncKind::Abs, a), Some(c))
                    if a.len() == 1 =>
                {
                    (c, &a[0])
                }
                _ => return None,
            }
        }
        _ => return None,
    };
    let mp = MultiPoly::from_expr(inner).ok()??;
    let d = mp.degree_in(x);
    if d <= 1 {
        return Some((d, 0));
    }
    (d == 2
        && mp
            .coeffs_in(x)
            .get(&2)?
            .as_constant()
            .is_some_and(|c| !c.is_zero()))
    .then_some((2, if scale.is_positive() { 1 } else { -1 }))
}

fn v_quad_rad_opt_max_q(
    body: &Expr,
    op: RelOp,
    bound_e: &Expr,
    x: &SymbolId,
    param: &SymbolId,
) -> Option<VQuery1D> {
    let rad = v_find_param_sqrt(body, x)?;
    let s_sym = SymbolId::new("__vsr");
    let mp = MultiPoly::from_expr(&v_replace_exact(
        body,
        &Expr::func(FuncKind::Sqrt, vec![rad.clone()]),
        &Expr::Symbol(s_sym.clone()),
    ))
    .ok()??;
    if mp.degree_in(x) != 2 || mp.degree_in(&s_sym) != 1 {
        return None;
    }
    let cs = mp.coeffs_in(x);
    let (a_mp, b_mp) = (cs.get(&2)?, cs.get(&1)?);
    let c_mp = cs.get(&0).cloned().unwrap_or_else(MultiPoly::zero);
    if a_mp.degree_in(&s_sym) != 0
        || c_mp.degree_in(&s_sym) != 0
        || b_mp.degree_in(&s_sym) != 1
        || !b_mp
            .coeffs_in(&s_sym)
            .get(&0)
            .is_none_or(MultiPoly::is_zero)
    {
        return None;
    }
    let bs = b_mp.coeffs_in(&s_sym);
    let b_s = bs.get(&1)?;
    let max_e = Expr::add(vec![
        c_mp.to_expr(),
        Expr::mul(vec![
            Expr::rat(-1, 4),
            Expr::pow(b_s.to_expr(), Expr::int(2)),
            rad.clone(),
            Expr::pow(a_mp.to_expr(), Expr::int(-1)),
        ]),
    ]);
    let dx = SymbolId::new("__vdm");
    Some(VQuery1D::ForAll {
        dom: VVarDom::const_iv(Some((Rat::zero(), true)), Some((Rat::zero(), true))),
        pred: VPred1D::And(vec![
            v_parse_rat_pred(RelOp::Lt, &a_mp.to_expr(), &Expr::int(0), &dx, param)?,
            v_parse_rat_pred(RelOp::Ge, &rad, &Expr::int(0), &dx, param)?,
            v_parse_rat_pred(op, &max_e, bound_e, &dx, param)?,
        ]),
    })
}

fn v_find_param_sqrt(expr: &Expr, x: &SymbolId) -> Option<Expr> {
    match expr {
        Expr::Func(FuncKind::Sqrt, a) if a.len() == 1 && !a[0].free_symbols().contains(x) => {
            Some(a[0].clone())
        }
        Expr::Add(xs) | Expr::Mul(xs) => xs.iter().find_map(|i| v_find_param_sqrt(i, x)),
        Expr::Pow(b, e) => v_find_param_sqrt(b, x).or_else(|| v_find_param_sqrt(e, x)),
        _ => None,
    }
}

fn v_is_unbounded_reals(dom: &VVarDom) -> bool {
    !dom.is_int
        && dom.excl.is_empty()
        && dom.ivs.len() == 1
        && matches!(dom.ivs[0].lo, VEndSpec::NegInf)
        && matches!(dom.ivs[0].hi, VEndSpec::PosInf)
}

pub(super) fn v_compact_endpoints(dom: &VVarDom) -> Option<(Rat, Rat)> {
    if dom.is_int || !dom.excl.is_empty() || dom.ivs.len() != 1 {
        return None;
    }
    let iv = &dom.ivs[0];
    if !iv.lo_incl || !iv.hi_incl {
        return None;
    }
    let (VEndSpec::Poly(lo), VEndSpec::Poly(hi)) = (&iv.lo, &iv.hi) else {
        return None;
    };
    if lo.degree().unwrap_or(0) > 0 || hi.degree().unwrap_or(0) > 0 {
        return None;
    }
    let (l, r) = (lo.coeff(0), hi.coeff(0));
    (l <= r).then_some((l, r))
}
