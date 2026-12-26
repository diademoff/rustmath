//! Independent TCB verifier for Part B1 & B2: 1D interval systems (`R`/`Z`),
//! interval equality, and `set_subset` / `set_supset` / `set_inter = set_empty`.
//!
//! Strict TCB boundary: independent polynomial, surd, and exact-eval verification only.
#![forbid(unsafe_code)]

use std::collections::BTreeSet;

use crate::ast::{Confidence, Expr, RelOp, Step, SymbolId, VerifyFailure};

use super::super::obligations::VerificationContext;
use super::cad::{VPred1D, VQuery1D, v_verify_query_1d};
use super::num::{v_const_rat, v_flip_op};
use super::parse::{
    VEndSpec, VVarDom, v_collect_syms, v_func_args, v_parse_binder, v_parse_var_dom, v_pick_param,
};
use super::pred::{v_parse_body_pred, v_unwrap_param_wrapper};

pub(super) fn try_verify(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Option<Result<Confidence, VerifyFailure>> {
    if let Some((param, domain, q)) =
        super::set_range::parse_int_param_query(ctx.original_problem, ctx.target_var)
    {
        return Some(v_verify_query_1d(ctx, step, &param, &domain, &q));
    }
    let (wrapped, core) = v_unwrap_param_wrapper(ctx.original_problem);
    let (explicit_p, param_dom) = match wrapped {
        Some((p, d)) => (Some(p), d),
        None => (None, VVarDom::all_reals()),
    };
    let (param, q) = parse_v_set_query(core, explicit_p.as_ref(), ctx.target_var)?;
    Some(v_verify_query_1d(ctx, step, &param, &param_dom, &q))
}

fn parse_v_set_query(
    expr: &Expr,
    exp_p: Option<&SymbolId>,
    target: Option<&SymbolId>,
) -> Option<(SymbolId, VQuery1D)> {
    if let Some([l, r]) = v_func_args(expr, "and_rel", 2) {
        let (p1, q1) = parse_v_set_query(l, exp_p, target)?;
        let (p2, q2) = parse_v_set_query(r, Some(&p1), target)?;
        return (p1 == p2).then_some((p1, VQuery1D::And(vec![q1, q2])));
    }
    if let Some([l, r]) = v_func_args(expr, "set_subset", 2) {
        return parse_v_subset(l, r, exp_p, target);
    }
    if let Some([l, r]) = v_func_args(expr, "set_supset", 2) {
        return parse_v_subset(r, l, exp_p, target);
    }
    if let Some(res) = parse_v_inter_empty(expr, exp_p, target)
        .or_else(|| parse_v_builder_eq(expr, exp_p, target))
        .or_else(|| parse_v_card_rel(expr, exp_p, target))
    {
        return Some(res);
    }
    let universal = v_func_args(expr, "forall_rel", 2);
    let [binder, body] = universal.or_else(|| v_func_args(expr, "exists_rel", 2))? else {
        return None;
    };
    let (x, dom) = v_parse_binder(binder, exp_p)?;
    let param = v_pick_param(body, &x, exp_p, target)?;
    let pred = v_parse_body_pred(body, &x, &param)?;
    let query = if universal.is_some() {
        VQuery1D::ForAll { dom, pred }
    } else {
        VQuery1D::Exists { dom, pred }
    };
    Some((param, query))
}

fn parse_v_subset(
    lhs: &Expr,
    rhs: &Expr,
    exp_p: Option<&SymbolId>,
    target: Option<&SymbolId>,
) -> Option<(SymbolId, VQuery1D)> {
    if let Some(res) = super::set_range::parse_v_range_incl(lhs, rhs, exp_p, target) {
        return Some(res);
    }
    let (lhs_c, nonempty) = match lhs {
        Expr::Rel(RelOp::Neq, l, r) if v_func_args(l, "set_empty", 1).is_some() => {
            (r.as_ref(), true)
        }
        Expr::Rel(RelOp::Neq, l, r) if v_func_args(r, "set_empty", 1).is_some() => {
            (l.as_ref(), true)
        }
        _ => (lhs, false),
    };
    let (p1, x1, d1, pr1) = parse_v_spec(lhs_c, None, exp_p, target)?;
    let (p2, x2, d2, pr2) = parse_v_spec(rhs, x1.as_ref(), Some(&p1), target)?;
    if p1 != p2 || (x1.is_some() && x2.is_some() && x1 != x2) {
        return None;
    }
    Some((
        p1,
        VQuery1D::SetSubset {
            dom1: d1,
            pred1: pr1,
            nonempty,
            dom2: d2,
            pred2: pr2,
        },
    ))
}

fn parse_v_inter_empty(
    expr: &Expr,
    exp_p: Option<&SymbolId>,
    target: Option<&SymbolId>,
) -> Option<(SymbolId, VQuery1D)> {
    let (a, b) = extract_v_inter_pair(expr)?;
    let (p1, x1, d1, pr1) = parse_v_spec(a, None, exp_p, target)?;
    let (p2, x2, d2, pr2) = parse_v_spec(b, x1.as_ref(), Some(&p1), target)?;
    if p1 != p2 || (x1.is_some() && x2.is_some() && x1 != x2) || d1.is_int != d2.is_int {
        return None;
    }
    let is_all = |d: &VVarDom| {
        d.ivs.len() == 1
            && d.excl.is_empty()
            && matches!(d.ivs[0].lo, VEndSpec::NegInf)
            && matches!(d.ivs[0].hi, VEndSpec::PosInf)
    };
    let dom = if is_all(&d1) {
        d2
    } else if is_all(&d2) {
        d1
    } else {
        return None;
    };
    Some((
        p1,
        VQuery1D::CardCmp {
            dom,
            pred: VPred1D::And(vec![pr1, pr2]),
            op: RelOp::Eq,
            target: 0,
        },
    ))
}

fn extract_v_inter_pair(expr: &Expr) -> Option<(&Expr, &Expr)> {
    if let Expr::Rel(RelOp::Eq, l, r) = expr {
        if let Some([a, b]) = v_func_args(l, "set_inter", 2)
            && v_func_args(r, "set_empty", 1).is_some()
        {
            return Some((a, b));
        }
        if let Some([a, b]) = v_func_args(r, "set_inter", 2)
            && v_func_args(l, "set_empty", 1).is_some()
        {
            return Some((a, b));
        }
        return None;
    }
    let [a, b_rel] = v_func_args(expr, "set_inter", 2)? else {
        return None;
    };
    let Expr::Rel(RelOp::Eq, b, emp) = b_rel else {
        return None;
    };
    v_func_args(emp, "set_empty", 1)?;
    Some((a, b.as_ref()))
}

fn parse_v_builder_eq(
    expr: &Expr,
    exp_p: Option<&SymbolId>,
    target: Option<&SymbolId>,
) -> Option<(SymbolId, VQuery1D)> {
    let Expr::Rel(RelOp::Eq, l, r) = expr else {
        return None;
    };
    if v_func_args(l, "set_builder", 2).is_none() && v_func_args(r, "set_builder", 2).is_none() {
        return None;
    }
    let (p1, x1, d1, pr1) = parse_v_spec(l, None, exp_p, target)?;
    let (p2, x2, d2, pr2) = parse_v_spec(r, x1.as_ref(), Some(&p1), target)?;
    if p1 != p2 || (x1.is_some() && x2.is_some() && x1 != x2) {
        return None;
    }
    Some((
        p1,
        VQuery1D::SetEq {
            dom1: d1,
            pred1: pr1,
            dom2: d2,
            pred2: pr2,
        },
    ))
}

fn parse_v_card_rel(
    expr: &Expr,
    exp_p: Option<&SymbolId>,
    target: Option<&SymbolId>,
) -> Option<(SymbolId, VQuery1D)> {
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
    let [binder, body] = v_func_args(sb, "set_builder", 2)? else {
        return None;
    };
    let (x, dom) = v_parse_binder(binder, exp_p)?;
    let param = v_pick_param(body, &x, exp_p, target)?;
    Some((
        param.clone(),
        VQuery1D::CardCmp {
            dom,
            pred: v_parse_body_pred(body, &x, &param)?,
            op: eff_op,
            target: k,
        },
    ))
}

fn parse_v_spec(
    expr: &Expr,
    known_x: Option<&SymbolId>,
    exp_p: Option<&SymbolId>,
    target: Option<&SymbolId>,
) -> Option<(SymbolId, Option<SymbolId>, VVarDom, VPred1D)> {
    if let Some([binder, body]) = v_func_args(expr, "set_builder", 2) {
        let (x, dom) = v_parse_binder(binder, exp_p)?;
        let param = v_pick_param(body, &x, exp_p, target).or_else(|| exp_p.cloned())?;
        return Some((
            param.clone(),
            Some(x.clone()),
            dom,
            v_parse_body_pred(body, &x, &param)?,
        ));
    }
    if let Some(p) = exp_p
        && let Some(dom) = v_parse_var_dom(expr, Some(p))
    {
        return Some((p.clone(), known_x.cloned(), dom, VPred1D::True));
    }
    let dom = v_parse_var_dom(expr, None)?;
    let mut syms = BTreeSet::new();
    v_collect_syms(expr, &mut syms);
    let p = exp_p
        .cloned()
        .or_else(|| (syms.len() == 1).then(|| syms.into_iter().next()).flatten())?;
    Some((p, known_x.cloned(), dom, VPred1D::True))
}
