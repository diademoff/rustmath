//! Independent TCB verifier for `max2`/`min2` equations and `x_0 in opt_argmin`.
//!
//! Strict TCB boundary: independent polynomial, surd, and exact-eval verification only.
#![forbid(unsafe_code)]

use std::collections::BTreeSet;

use crate::ast::{Confidence, Expr, FuncKind, RelOp, Step, SymbolId, VerifyFailure};
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;

use super::super::obligations::VerificationContext;
use super::cad::{VPred1D, VQuery1D, v_verify_query_1d};
use super::num::{v_const_rat, v_flip_op};
use super::opt::v_compact_endpoints;
use super::parse::{VVarDom, v_collect_syms, v_func_args, v_parse_binder, v_pick_param};
use super::pred::{v_parse_rat_pred, v_unwrap_param_wrapper};
use super::subst::v_subst;

pub(super) fn try_v_max2_min2(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Option<Result<Confidence, VerifyFailure>> {
    let Expr::Rel(op, l, r) = ctx.original_problem else {
        return None;
    };
    if !v_has_minmax2(ctx.original_problem) {
        return None;
    }
    let mut syms = BTreeSet::new();
    v_collect_syms(ctx.original_problem, &mut syms);
    if syms.len() != 1 {
        return None;
    }
    let param = syms.into_iter().next()?;
    let pred = v_parse_rat_pred(
        *op,
        &v_rw_mm2(l),
        &v_rw_mm2(r),
        &SymbolId::new("__vmm"),
        &param,
    )?;
    let q = VQuery1D::ForAll {
        dom: VVarDom::const_iv(Some((Rat::zero(), true)), Some((Rat::zero(), true))),
        pred,
    };
    Some(v_verify_query_1d(
        ctx,
        step,
        &param,
        &VVarDom::all_reals(),
        &q,
    ))
}

pub(super) fn v_has_minmax2(expr: &Expr) -> bool {
    v_func_args(expr, "max2", 2).is_some()
        || v_func_args(expr, "min2", 2).is_some()
        || expr.any_child(v_has_minmax2)
}

fn v_rw_mm2(expr: &Expr) -> Expr {
    let mk = |a: Expr, b: Expr, is_min: bool| {
        let abs_d = Expr::func(
            FuncKind::Abs,
            vec![Expr::add(vec![
                a.clone(),
                Expr::mul(vec![Expr::int(-1), b.clone()]),
            ])],
        );
        let s = if is_min {
            Expr::mul(vec![Expr::int(-1), abs_d])
        } else {
            abs_d
        };
        Expr::mul(vec![Expr::rat(1, 2), Expr::add(vec![a, b, s])])
    };
    if let Some([a, b]) = v_func_args(expr, "max2", 2) {
        return mk(v_rw_mm2(a), v_rw_mm2(b), false);
    }
    if let Some([a, b]) = v_func_args(expr, "min2", 2) {
        return mk(v_rw_mm2(a), v_rw_mm2(b), true);
    }
    match expr {
        Expr::Add(xs) => Expr::add(xs.iter().map(v_rw_mm2).collect()),
        Expr::Mul(xs) => Expr::mul(xs.iter().map(v_rw_mm2).collect()),
        Expr::Pow(a, b) => Expr::pow(v_rw_mm2(a), v_rw_mm2(b)),
        Expr::Func(k, xs) => Expr::func(*k, xs.iter().map(v_rw_mm2).collect()),
        _ => expr.clone(),
    }
}

pub(super) fn try_v_argmin_in(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Option<Result<Confidence, VerifyFailure>> {
    let (wrapped, core) = v_unwrap_param_wrapper(ctx.original_problem);
    let (exp_p, p_dom) = match wrapped {
        Some((p, d)) => (Some(p), d),
        None => (None, VVarDom::all_reals()),
    };
    let [x0_e, argm] = v_func_args(core, "set_in", 2)? else {
        return None;
    };
    let (is_min, args) = match (
        v_func_args(argm, "opt_argmin", 2),
        v_func_args(argm, "opt_argmax", 2),
    ) {
        (Some(a), None) => (true, a),
        (None, Some(a)) => (false, a),
        _ => return None,
    };
    let [xb, body] = args else { return None };
    let (x, x_dom) = v_parse_binder(xb, exp_p.as_ref())?;
    let param = v_pick_param(body, &x, exp_p.as_ref(), ctx.target_var)?;
    let pred = v_argmin_pred(body, x0_e, is_min, &x, &x_dom, &param)?;
    Some(v_verify_query_1d(
        ctx,
        step,
        &param,
        &p_dom,
        &VQuery1D::ForAll { dom: x_dom, pred },
    ))
}

fn v_argmin_pred(
    body: &Expr,
    x0_e: &Expr,
    is_min: bool,
    x: &SymbolId,
    x_dom: &VVarDom,
    param: &SymbolId,
) -> Option<VPred1D> {
    let diff = Expr::add(vec![
        body.clone(),
        Expr::mul(vec![Expr::int(-1), v_subst(body, x, x0_e)]),
    ]);
    let op = if is_min { RelOp::Ge } else { RelOp::Le };
    let mp = MultiPoly::from_expr(&diff).ok()??;
    if mp.degree_in(x) <= 2 {
        return v_parse_rat_pred(op, &diff, &Expr::int(0), x, param);
    }
    if mp.degree_in(x) != 3 {
        return None;
    }
    let x0_r = v_const_rat(x0_e)?;
    let quot = mp
        .exact_div_by(
            &MultiPoly::var(x.clone())
                .checked_sub(&MultiPoly::constant(x0_r.clone()))
                .ok()?,
        )
        .ok()??;
    let (lo, hi) = v_compact_endpoints(x_dom)?;
    let qop = if x0_r == hi {
        v_flip_op(op)
    } else if x0_r == lo {
        op
    } else {
        return None;
    };
    v_parse_rat_pred(qop, &quot.to_expr(), &Expr::int(0), x, param)
}
