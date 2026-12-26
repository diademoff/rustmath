//! Part B1 & B2: 1D parametric interval systems (`R` and `Z`), interval equality,
//! `set_subset` / `set_supset` / `set_inter = set_empty`.
#![forbid(unsafe_code)]

use std::collections::BTreeSet;

use crate::ast::{Expr, Interval, RelOp, Report, Solution, SymbolId, Unsupported};

use super::cad::{Pred1D, Query1D, solve_query_1d};
use super::deriv::pick_param;
use super::finalize_param_set;
use super::num::{const_rat, flip_op};
use super::parse::{
    EndSpec, VarDom, collect_math_symbols, func_call_args, parse_binder, parse_var_dom,
};
use super::pred::{parse_body_pred, unwrap_param_wrapper};

pub(super) fn try_solve(
    input: &Expr,
    opt_target: Option<&SymbolId>,
) -> Result<Option<(Solution, Report)>, Unsupported> {
    if let Some((param, ivs)) = try_solve_set_query(input, opt_target) {
        return Ok(finalize_param_set(input, &param, ivs));
    }
    Ok(None)
}

fn try_solve_set_query(
    input: &Expr,
    opt_target: Option<&SymbolId>,
) -> Option<(SymbolId, Vec<Interval>)> {
    if let Some(res) = super::set_range::try_int_param_exp_or_trig(input, opt_target) {
        return Some(res);
    }
    let (wrapped, core) = unwrap_param_wrapper(input);
    let (explicit_p, param_dom) = match wrapped {
        Some((p, d)) => (Some(p), d),
        None => (None, VarDom::all_reals()),
    };
    let (param, query) = parse_set_query(core, explicit_p.as_ref(), opt_target)?;
    Some((param, solve_query_1d(&param_dom, &query)?))
}

fn parse_set_query(
    expr: &Expr,
    explicit_p: Option<&SymbolId>,
    opt_target: Option<&SymbolId>,
) -> Option<(SymbolId, Query1D)> {
    if let Some([l, r]) = func_call_args(expr, "and_rel", 2) {
        let (p1, q1) = parse_set_query(l, explicit_p, opt_target)?;
        let (p2, q2) = parse_set_query(r, Some(&p1), opt_target)?;
        return (p1 == p2).then_some((p1, Query1D::And(vec![q1, q2])));
    }
    if let Some([l, r]) = func_call_args(expr, "set_subset", 2) {
        return parse_subset(l, r, explicit_p, opt_target);
    }
    if let Some([l, r]) = func_call_args(expr, "set_supset", 2) {
        return parse_subset(r, l, explicit_p, opt_target);
    }
    if let Some(res) = parse_set_inter_empty(expr, explicit_p, opt_target)
        .or_else(|| parse_set_builder_eq(expr, explicit_p, opt_target))
        .or_else(|| parse_card_set_rel(expr, explicit_p, opt_target))
    {
        return Some(res);
    }
    let universal = func_call_args(expr, "forall_rel", 2);
    let [binder, body] = universal.or_else(|| func_call_args(expr, "exists_rel", 2))? else {
        return None;
    };
    let (x, dom) = parse_binder(binder, explicit_p)?;
    let param = pick_param(body, &x, explicit_p, opt_target)?;
    let pred = parse_body_pred(body, &x, &param)?;
    let query = if universal.is_some() {
        Query1D::ForAll { dom, pred }
    } else {
        Query1D::Exists { dom, pred }
    };
    Some((param, query))
}

fn parse_subset(
    lhs: &Expr,
    rhs: &Expr,
    explicit_p: Option<&SymbolId>,
    opt_target: Option<&SymbolId>,
) -> Option<(SymbolId, Query1D)> {
    if let Some(res) = super::set_range::try_range_inclusion(lhs, rhs, explicit_p, opt_target) {
        return Some(res);
    }
    let (lhs_clean, nonempty) = strip_nonempty_guard(lhs);
    let (p1, x1, dom1, pred1) = parse_set_spec(lhs_clean, None, explicit_p, opt_target)?;
    let (p2, x2, dom2, pred2) = parse_set_spec(rhs, x1.as_ref(), Some(&p1), opt_target)?;
    if p1 != p2 || (x1.is_some() && x2.is_some() && x1 != x2) {
        return None;
    }
    Some((
        p1,
        Query1D::SetSubset {
            dom1,
            pred1,
            nonempty,
            dom2,
            pred2,
        },
    ))
}

fn strip_nonempty_guard(expr: &Expr) -> (&Expr, bool) {
    if let Expr::Rel(RelOp::Neq, l, r) = expr {
        if func_call_args(l, "set_empty", 1).is_some() {
            return (r, true);
        }
        if func_call_args(r, "set_empty", 1).is_some() {
            return (l, true);
        }
    }
    (expr, false)
}

fn parse_set_inter_empty(
    expr: &Expr,
    explicit_p: Option<&SymbolId>,
    opt_target: Option<&SymbolId>,
) -> Option<(SymbolId, Query1D)> {
    let (a_expr, b_expr) = extract_inter_empty_pair(expr)?;
    let (p1, x1, d1, pr1) = parse_set_spec(a_expr, None, explicit_p, opt_target)?;
    let (p2, x2, d2, pr2) = parse_set_spec(b_expr, x1.as_ref(), Some(&p1), opt_target)?;
    if p1 != p2 || (x1.is_some() && x2.is_some() && x1 != x2) {
        return None;
    }
    let (dom, pred) = intersect_dom_pred(d1, pr1, d2, pr2)?;
    Some((
        p1,
        Query1D::CardCmp {
            dom,
            pred,
            op: RelOp::Eq,
            target: 0,
        },
    ))
}

fn extract_inter_empty_pair(expr: &Expr) -> Option<(&Expr, &Expr)> {
    if let Expr::Rel(RelOp::Eq, l, r) = expr {
        if let Some([a, b]) = func_call_args(l, "set_inter", 2)
            && func_call_args(r, "set_empty", 1).is_some()
        {
            return Some((a, b));
        }
        if let Some([a, b]) = func_call_args(r, "set_inter", 2)
            && func_call_args(l, "set_empty", 1).is_some()
        {
            return Some((a, b));
        }
        return None;
    }
    let [a, b_rel] = func_call_args(expr, "set_inter", 2)? else {
        return None;
    };
    let Expr::Rel(RelOp::Eq, b, emp) = b_rel else {
        return None;
    };
    func_call_args(emp, "set_empty", 1)?;
    Some((a, b.as_ref()))
}

fn intersect_dom_pred(d1: VarDom, p1: Pred1D, d2: VarDom, p2: Pred1D) -> Option<(VarDom, Pred1D)> {
    if d1.is_int != d2.is_int {
        return None;
    }
    let is_all = |d: &VarDom| {
        d.ivs.len() == 1
            && d.excl.is_empty()
            && matches!(d.ivs[0].lo, EndSpec::NegInf)
            && matches!(d.ivs[0].hi, EndSpec::PosInf)
    };
    if is_all(&d1) {
        return Some((d2, Pred1D::And(vec![p1, p2])));
    }
    is_all(&d2).then(|| (d1, Pred1D::And(vec![p1, p2])))
}

fn parse_set_builder_eq(
    expr: &Expr,
    explicit_p: Option<&SymbolId>,
    opt_target: Option<&SymbolId>,
) -> Option<(SymbolId, Query1D)> {
    let Expr::Rel(RelOp::Eq, l, r) = expr else {
        return None;
    };
    if func_call_args(l, "set_builder", 2).is_none()
        && func_call_args(r, "set_builder", 2).is_none()
    {
        return None;
    }
    let (p1, x1, d1, pr1) = parse_set_spec(l, None, explicit_p, opt_target)?;
    let (p2, x2, d2, pr2) = parse_set_spec(r, x1.as_ref(), Some(&p1), opt_target)?;
    if p1 != p2 || (x1.is_some() && x2.is_some() && x1 != x2) {
        return None;
    }
    Some((
        p1,
        Query1D::SetEq {
            dom1: d1,
            pred1: pr1,
            dom2: d2,
            pred2: pr2,
        },
    ))
}

fn parse_card_set_rel(
    expr: &Expr,
    explicit_p: Option<&SymbolId>,
    opt_target: Option<&SymbolId>,
) -> Option<(SymbolId, Query1D)> {
    let Expr::Rel(op, l, r) = expr else {
        return None;
    };
    let (sb, eff_op, target) = match (func_call_args(l, "card_set", 1), const_rat(r)) {
        (Some([sb]), Some(k)) if k.is_integer() => {
            (sb, *op, usize::try_from(k.numer().to_i64()?).ok()?)
        }
        _ => match (const_rat(l), func_call_args(r, "card_set", 1)) {
            (Some(k), Some([sb])) if k.is_integer() => {
                (sb, flip_op(*op), usize::try_from(k.numer().to_i64()?).ok()?)
            }
            _ => return None,
        },
    };
    let [binder, body] = func_call_args(sb, "set_builder", 2)? else {
        return None;
    };
    let (x, dom) = parse_binder(binder, explicit_p)?;
    let param = pick_param(body, &x, explicit_p, opt_target)?;
    let pred = parse_body_pred(body, &x, &param)?;
    Some((
        param,
        Query1D::CardCmp {
            dom,
            pred,
            op: eff_op,
            target,
        },
    ))
}

fn parse_set_spec(
    expr: &Expr,
    known_x: Option<&SymbolId>,
    explicit_p: Option<&SymbolId>,
    opt_target: Option<&SymbolId>,
) -> Option<(SymbolId, Option<SymbolId>, VarDom, Pred1D)> {
    if let Some([binder, body]) = func_call_args(expr, "set_builder", 2) {
        let (x, dom) = parse_binder(binder, explicit_p)?;
        let param = pick_param(body, &x, explicit_p, opt_target).or_else(|| explicit_p.cloned())?;
        return Some((
            param.clone(),
            Some(x.clone()),
            dom,
            parse_body_pred(body, &x, &param)?,
        ));
    }
    if let Some(p) = explicit_p
        && let Some(dom) = parse_var_dom(expr, Some(p))
    {
        return Some((p.clone(), known_x.cloned(), dom, Pred1D::True));
    }
    let dom = parse_var_dom(expr, None)?;
    let mut syms = BTreeSet::new();
    collect_math_symbols(expr, &mut syms);
    let p = explicit_p
        .cloned()
        .or_else(|| (syms.len() == 1).then(|| syms.into_iter().next()).flatten())?;
    Some((p, known_x.cloned(), dom, Pred1D::True))
}
