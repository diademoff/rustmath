//! Independent TCB top-level parser for Part A parametric quantifier queries.
#![forbid(unsafe_code)]

use std::collections::BTreeSet;

use crate::ast::{Expr, RelOp, SymbolId};

use super::super::domain_check;
use super::ir::{VDom, VNode, VQuant, VTask};
use super::parse_2var::{try_parse_2var_tcb, try_parse_forall_exists_range_tcb};
use super::parse_body::{collect_math_symbols_tcb, func_call_args, parse_vpred_tcb};
use super::parse_dom::parse_binder_tcb;
use super::parse_sets::{
    looks_like_root_loc_tcb, parse_card_or_set_tcb, parse_root_loc_tcb, parse_set_subset_tcb,
};
use super::subst::try_substitute_tcb;

pub(super) fn is_part_a_problem(expr: &Expr) -> bool {
    match expr {
        Expr::FuncCall { name, order: 0, .. } => matches!(
            name.as_str(),
            "forall_rel"
                | "exists_rel"
                | "exists_uniq_rel"
                | "nexists_rel"
                | "set_subset"
                | "implies_rel"
                | "set_builder"
                | "and_rel"
                | "or_rel"
        ),
        Expr::Rel(_, l, r) => is_card_or_set(l) || is_card_or_set(r),
        Expr::System(items) if items.len() >= 2 => {
            items.iter().any(is_part_a_problem) || looks_like_root_loc_tcb(items)
        }
        _ => false,
    }
}

fn is_card_or_set(expr: &Expr) -> bool {
    matches!(
        expr,
        Expr::FuncCall { name, order: 0, .. }
            if matches!(name.as_str(), "card_set" | "set_builder")
    )
}

pub(super) fn parse_vtask_tcb(input: &Expr) -> Option<VTask> {
    if let Some((param, p_dom, inner)) = unwrap_outer_param_tcb(input) {
        let node = parse_vnode_tcb(&inner, &param)?;
        return Some(VTask {
            param,
            param_dom: p_dom,
            node,
        });
    }
    let free = free_params_tcb(input)?;
    if free.len() != 1 {
        return None;
    }
    let param = free.into_iter().next()?;
    let node = parse_vnode_tcb(input, &param)?;
    Some(VTask {
        param,
        param_dom: VDom::all_reals(),
        node,
    })
}

fn unwrap_outer_param_tcb(input: &Expr) -> Option<(SymbolId, VDom, Expr)> {
    if let Some([binder, body]) = func_call_args(input, "set_builder", 2)
        && let Some((param, dom)) = parse_binder_tcb(binder, None)
        && is_part_a_problem(body)
    {
        return Some((param, dom, body.clone()));
    }
    if let Some([a, b]) = func_call_args(input, "and_rel", 2) {
        if let Some((p, d)) = parse_binder_tcb(a, None)
            && is_part_a_problem(b)
            && !is_part_a_problem(a)
        {
            return Some((p, d, b.clone()));
        }
        if let Some((p, d)) = parse_binder_tcb(b, None)
            && is_part_a_problem(a)
            && !is_part_a_problem(b)
        {
            return Some((p, d, a.clone()));
        }
    }
    if let Expr::System(items) = input
        && items.len() == 2
        && let Some((p, d)) = parse_binder_tcb(&items[0], None)
        && is_part_a_problem(&items[1])
        && !is_part_a_problem(&items[0])
    {
        return Some((p, d, items[1].clone()));
    }
    None
}

fn free_params_tcb(expr: &Expr) -> Option<BTreeSet<SymbolId>> {
    if let Expr::System(items) = expr
        && looks_like_root_loc_tcb(items)
    {
        let mut all = BTreeSet::new();
        for it in items {
            collect_math_symbols_tcb(it, &mut all);
        }
        all.remove(&SymbolId::new("x"));
        all.remove(&SymbolId::new("x_1"));
        all.remove(&SymbolId::new("x_2"));
        return Some(all);
    }
    let (mut all, mut bound) = (BTreeSet::new(), BTreeSet::new());
    collect_free_bound(expr, &mut all, &mut bound);
    if bound.is_empty() && func_call_args(expr, "implies_rel", 2).is_some() {
        let x = SymbolId::new("x");
        if all.contains(&x) {
            bound.insert(x);
        }
    }
    Some(all.difference(&bound).cloned().collect())
}

fn collect_free_bound(expr: &Expr, all: &mut BTreeSet<SymbolId>, bound: &mut BTreeSet<SymbolId>) {
    if let Some((vars, body)) = extract_scope(expr) {
        for v in vars {
            bound.insert(v);
        }
        collect_free_bound(body, all, bound);
        return;
    }
    match expr {
        Expr::Symbol(s) => {
            all.insert(s.clone());
        }
        Expr::Add(xs) | Expr::Mul(xs) | Expr::System(xs) | Expr::Func(_, xs) => {
            for item in xs {
                collect_free_bound(item, all, bound);
            }
        }
        Expr::Pow(a, b) | Expr::Rel(_, a, b) => {
            collect_free_bound(a, all, bound);
            collect_free_bound(b, all, bound);
        }
        Expr::FuncCall { args, .. } => {
            for arg in args {
                collect_free_bound(arg, all, bound);
            }
        }
        _ => {}
    }
}

fn extract_scope(expr: &Expr) -> Option<(Vec<SymbolId>, &Expr)> {
    let Expr::FuncCall {
        name,
        order: 0,
        args,
    } = expr
    else {
        return None;
    };
    if args.len() != 2 {
        return None;
    }
    match name.as_str() {
        "forall_rel" | "exists_rel" | "exists_uniq_rel" | "nexists_rel" => {
            Some((binder_vars_tcb(&args[0])?, &args[1]))
        }
        "set_builder" => {
            if let Some(vars) = binder_vars_tcb(&args[0]) {
                Some((vars, &args[1]))
            } else {
                Some((binder_vars_tcb(&args[1])?, &args[0]))
            }
        }
        _ => None,
    }
}

fn binder_vars_tcb(binder: &Expr) -> Option<Vec<SymbolId>> {
    if let Expr::System(items) = binder {
        let mut out = Vec::with_capacity(items.len());
        for it in items {
            out.extend(binder_vars_tcb(it)?);
        }
        return (!out.is_empty()).then_some(out);
    }
    if let Expr::Symbol(s) = binder {
        return Some(vec![s.clone()]);
    }
    if let Some([Expr::Symbol(s), _]) = func_call_args(binder, "set_in", 2) {
        return Some(vec![s.clone()]);
    }
    if matches!(binder, Expr::Rel(..)) {
        let mut syms = BTreeSet::new();
        collect_math_symbols_tcb(binder, &mut syms);
        if syms.len() == 1 {
            return Some(syms.into_iter().collect());
        }
    }
    None
}

fn parse_vnode_tcb(expr: &Expr, param: &SymbolId) -> Option<VNode> {
    if let Some([a, b]) = func_call_args(expr, "and_rel", 2) {
        return Some(VNode::And(vec![
            parse_vnode_tcb(a, param)?,
            parse_vnode_tcb(b, param)?,
        ]));
    }
    if let Some([a, b]) = func_call_args(expr, "or_rel", 2) {
        return Some(VNode::Or(vec![
            parse_vnode_tcb(a, param)?,
            parse_vnode_tcb(b, param)?,
        ]));
    }
    if let Expr::System(items) = expr {
        if looks_like_root_loc_tcb(items) {
            return parse_root_loc_tcb(items, param);
        }
        let mut parts = Vec::with_capacity(items.len());
        for it in items {
            parts.push(parse_vnode_tcb(it, param)?);
        }
        return Some(VNode::And(parts));
    }
    if let Some(q) = parse_quant_vnode(expr, param) {
        return Some(q);
    }
    if let Some(c) = parse_card_or_set_tcb(expr, param) {
        return Some(c);
    }
    if let Some(s) = parse_set_subset_tcb(expr, param) {
        return Some(s);
    }
    if let Some([a, b]) = func_call_args(expr, "implies_rel", 2) {
        let x = SymbolId::new("x");
        let imp = Expr::func_call(SymbolId::new("implies_rel"), 0, vec![a.clone(), b.clone()]);
        return parse_quant_1d_tcb(VQuant::ForAll, &x, VDom::all_reals(), &imp, param);
    }
    None
}

fn parse_quant_vnode(expr: &Expr, param: &SymbolId) -> Option<VNode> {
    let (kind, binder, body) = match expr {
        Expr::FuncCall {
            name,
            order: 0,
            args,
        } if args.len() == 2 => {
            let k = match name.as_str() {
                "forall_rel" => VQuant::ForAll,
                "exists_rel" => VQuant::Exists,
                "nexists_rel" => VQuant::NotExists,
                "exists_uniq_rel" => VQuant::ExistsUnique,
                _ => return None,
            };
            (k, &args[0], &args[1])
        }
        _ => return None,
    };
    if let Some(range_node) = try_parse_forall_exists_range_tcb(kind, binder, body, param) {
        return Some(range_node);
    }
    if let Some(two_var) = try_parse_2var_tcb(kind, binder, body, param) {
        return Some(two_var);
    }
    let (var, dom) = parse_binder_tcb(binder, Some(param))?;
    parse_quant_1d_tcb(kind, &var, dom, body, param)
}

pub(super) fn parse_quant_1d_tcb(
    kind: VQuant,
    var: &SymbolId,
    dom: VDom,
    body: &Expr,
    param: &SymbolId,
) -> Option<VNode> {
    let simplified = elim_aux_eq_tcb(body, var, param).unwrap_or_else(|| body.clone());
    let need_bij = kind == VQuant::ExistsUnique;
    let t_sym = SymbolId::new("__t");
    if let Some(sub) = try_substitute_tcb(&simplified, var, &dom, &t_sym, need_bij)
        && (!need_bij || sub.bijective)
        && let Some(pred) = parse_vpred_tcb(&sub.expr, &t_sym, param)
    {
        return Some(VNode::Quant1D {
            kind,
            dom: sub.range,
            body: pred,
        });
    }
    let pred = parse_vpred_tcb(&simplified, var, param)?;
    Some(VNode::Quant1D {
        kind,
        dom,
        body: pred,
    })
}

pub(super) fn elim_aux_eq_tcb(body: &Expr, var: &SymbolId, param: &SymbolId) -> Option<Expr> {
    let Expr::System(items) = body else {
        return None;
    };
    for (idx, it) in items.iter().enumerate() {
        let Expr::Rel(RelOp::Eq, l, r) = it else {
            continue;
        };
        let (aux, val) = match (l.as_ref(), r.as_ref()) {
            (Expr::Symbol(s), v) if s != var && s != param && !v.free_symbols().contains(s) => {
                (s, v)
            }
            (v, Expr::Symbol(s)) if s != var && s != param && !v.free_symbols().contains(s) => {
                (s, v)
            }
            _ => continue,
        };
        let mut rest = Vec::with_capacity(items.len() - 1);
        for (j, other) in items.iter().enumerate() {
            if j != idx {
                rest.push(domain_check::substitute_expr(other, aux, val));
            }
        }
        return Some(if rest.len() == 1 {
            rest.remove(0)
        } else {
            Expr::system(rest)
        });
    }
    None
}
