//! Top-level protocol AST parser for Part A 1D parametric quantifier queries.
#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};

use crate::ast::{Expr, RelOp, SymbolId};

use super::ir::{QuantKind, QueryNode, QueryTask, VarDom};
use super::parse_2var::{try_parse_2var_quant, try_parse_forall_exists_range};
use super::parse_body::{collect_math_symbols, func_call_args, parse_body_pred};
use super::parse_dom::parse_binder;
use super::parse_sets::{
    looks_like_root_loc, parse_card_or_set_rel, parse_root_loc, parse_set_subset_node,
};
use super::subst::try_substitute_expr;

/// Returns true when `expr` looks like a Part A parametric query.
pub(super) fn is_part_a_candidate(expr: &Expr) -> bool {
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
        Expr::Rel(_, l, r) => is_card_or_set_expr(l) || is_card_or_set_expr(r),
        Expr::System(items) if items.len() >= 2 => {
            items.iter().any(is_part_a_candidate) || looks_like_root_loc(items)
        }
        _ => false,
    }
}

fn is_card_or_set_expr(expr: &Expr) -> bool {
    matches!(
        expr,
        Expr::FuncCall { name, order: 0, .. }
            if matches!(name.as_str(), "card_set" | "set_builder")
    )
}

/// Parses a Part A parametric query into a single-parameter `QueryTask`.
pub(super) fn parse_query_task(input: &Expr, opt_target: Option<&SymbolId>) -> Option<QueryTask> {
    if let Some((param, p_dom, inner)) = unwrap_outer_param(input) {
        if opt_target.is_some_and(|t| t != &param) {
            return None;
        }
        let node = parse_query_node(&inner, &param)?;
        return Some(QueryTask {
            param,
            param_dom: p_dom,
            node,
        });
    }
    let free = free_param_candidates(input)?;
    if free.len() != 1 {
        return None;
    }
    let param = free.into_iter().next()?;
    if opt_target.is_some_and(|t| t != &param) {
        return None;
    }
    let node = parse_query_node(input, &param)?;
    Some(QueryTask {
        param,
        param_dom: VarDom::all_reals(),
        node,
    })
}

fn unwrap_outer_param(input: &Expr) -> Option<(SymbolId, VarDom, Expr)> {
    if let Some([binder, body]) = func_call_args(input, "set_builder", 2)
        && let Some((param, dom)) = parse_binder(binder, None)
        && is_part_a_candidate(body)
    {
        return Some((param, dom, body.clone()));
    }
    if let Some([a, b]) = func_call_args(input, "and_rel", 2) {
        if let Some((p, d)) = parse_binder(a, None)
            && is_part_a_candidate(b)
            && !is_part_a_candidate(a)
        {
            return Some((p, d, b.clone()));
        }
        if let Some((p, d)) = parse_binder(b, None)
            && is_part_a_candidate(a)
            && !is_part_a_candidate(b)
        {
            return Some((p, d, a.clone()));
        }
    }
    if let Expr::System(items) = input
        && items.len() == 2
        && let Some((p, d)) = parse_binder(&items[0], None)
        && is_part_a_candidate(&items[1])
        && !is_part_a_candidate(&items[0])
    {
        return Some((p, d, items[1].clone()));
    }
    None
}

fn free_param_candidates(expr: &Expr) -> Option<BTreeSet<SymbolId>> {
    if let Expr::System(items) = expr
        && looks_like_root_loc(items)
    {
        let mut all = BTreeSet::new();
        for it in items {
            collect_math_symbols(it, &mut all);
        }
        all.remove(&SymbolId::new("x"));
        all.remove(&SymbolId::new("x_1"));
        all.remove(&SymbolId::new("x_2"));
        return Some(all);
    }
    let mut all = BTreeSet::new();
    let mut bound = BTreeSet::new();
    collect_free_and_bound(expr, &mut all, &mut bound);
    if bound.is_empty() && func_call_args(expr, "implies_rel", 2).is_some() {
        let x = SymbolId::new("x");
        if all.contains(&x) {
            bound.insert(x);
        }
    }
    Some(all.difference(&bound).cloned().collect())
}

fn collect_free_and_bound(
    expr: &Expr,
    all: &mut BTreeSet<SymbolId>,
    bound: &mut BTreeSet<SymbolId>,
) {
    if let Some((b_vars, body)) = extract_binder_scope(expr) {
        for v in b_vars {
            bound.insert(v);
        }
        collect_free_and_bound(body, all, bound);
        return;
    }
    match expr {
        Expr::Symbol(s) => {
            all.insert(s.clone());
        }
        Expr::Add(xs) | Expr::Mul(xs) | Expr::System(xs) | Expr::Func(_, xs) => {
            for item in xs {
                collect_free_and_bound(item, all, bound);
            }
        }
        Expr::Pow(a, b) | Expr::Rel(_, a, b) => {
            collect_free_and_bound(a, all, bound);
            collect_free_and_bound(b, all, bound);
        }
        Expr::FuncCall { args, .. } => {
            for arg in args {
                collect_free_and_bound(arg, all, bound);
            }
        }
        _ => {}
    }
}

fn extract_binder_scope(expr: &Expr) -> Option<(Vec<SymbolId>, &Expr)> {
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
            Some((binder_vars(&args[0])?, &args[1]))
        }
        "set_builder" => {
            if let Some(vars) = binder_vars(&args[0]) {
                Some((vars, &args[1]))
            } else {
                Some((binder_vars(&args[1])?, &args[0]))
            }
        }
        _ => None,
    }
}

fn binder_vars(binder: &Expr) -> Option<Vec<SymbolId>> {
    if let Expr::System(items) = binder {
        let mut out = Vec::with_capacity(items.len());
        for it in items {
            out.extend(binder_vars(it)?);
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
        collect_math_symbols(binder, &mut syms);
        if syms.len() == 1 {
            return Some(syms.into_iter().collect());
        }
    }
    None
}

pub(super) fn parse_query_node(expr: &Expr, param: &SymbolId) -> Option<QueryNode> {
    if let Some([a, b]) = func_call_args(expr, "and_rel", 2) {
        return Some(QueryNode::And(vec![
            parse_query_node(a, param)?,
            parse_query_node(b, param)?,
        ]));
    }
    if let Some([a, b]) = func_call_args(expr, "or_rel", 2) {
        return Some(QueryNode::Or(vec![
            parse_query_node(a, param)?,
            parse_query_node(b, param)?,
        ]));
    }
    if let Expr::System(items) = expr {
        if looks_like_root_loc(items) {
            return parse_root_loc(items, param);
        }
        let mut parts = Vec::with_capacity(items.len());
        for it in items {
            parts.push(parse_query_node(it, param)?);
        }
        return Some(QueryNode::And(parts));
    }
    if let Some(q) = parse_quantifier_node(expr, param) {
        return Some(q);
    }
    if let Some(c) = parse_card_or_set_rel(expr, param) {
        return Some(c);
    }
    if let Some(s) = parse_set_subset_node(expr, param) {
        return Some(s);
    }
    if let Some([a, b]) = func_call_args(expr, "implies_rel", 2) {
        let x = SymbolId::new("x");
        let imp = Expr::func_call(SymbolId::new("implies_rel"), 0, vec![a.clone(), b.clone()]);
        return parse_quant_1d(QuantKind::ForAll, &x, VarDom::all_reals(), &imp, param);
    }
    None
}

fn parse_quantifier_node(expr: &Expr, param: &SymbolId) -> Option<QueryNode> {
    let (kind, binder, body) = match expr {
        Expr::FuncCall {
            name,
            order: 0,
            args,
        } if args.len() == 2 => {
            let k = match name.as_str() {
                "forall_rel" => QuantKind::ForAll,
                "exists_rel" => QuantKind::Exists,
                "nexists_rel" => QuantKind::NotExists,
                "exists_uniq_rel" => QuantKind::ExistsUnique,
                _ => return None,
            };
            (k, &args[0], &args[1])
        }
        _ => return None,
    };
    if let Some(range_node) = try_parse_forall_exists_range(kind, binder, body, param) {
        return Some(range_node);
    }
    if let Some(two_var) = try_parse_2var_quant(kind, binder, body, param) {
        return Some(two_var);
    }
    let (var, dom) = parse_binder(binder, Some(param))?;
    parse_quant_1d(kind, &var, dom, body, param)
}

pub(super) fn parse_quant_1d(
    kind: QuantKind,
    var: &SymbolId,
    dom: VarDom,
    body: &Expr,
    param: &SymbolId,
) -> Option<QueryNode> {
    let simplified = eliminate_aux_equality(body, var, param).unwrap_or_else(|| body.clone());
    let need_bij = kind == QuantKind::ExistsUnique;
    let t_sym = SymbolId::new("__t");
    if let Some(sub) = try_substitute_expr(&simplified, var, &dom, &t_sym, need_bij)
        && (!need_bij || sub.bijective)
        && let Some(pred) = parse_body_pred(&sub.expr, &t_sym, param)
    {
        return Some(QueryNode::Quant1D {
            kind,
            dom: sub.range,
            body: pred,
        });
    }
    let pred = parse_body_pred(&simplified, var, param)?;
    Some(QueryNode::Quant1D {
        kind,
        dom,
        body: pred,
    })
}

pub(super) fn eliminate_aux_equality(
    body: &Expr,
    var: &SymbolId,
    param: &SymbolId,
) -> Option<Expr> {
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
        let env = BTreeMap::from([(aux.clone(), val.clone())]);
        let mut rest = Vec::with_capacity(items.len() - 1);
        for (j, other) in items.iter().enumerate() {
            if j != idx {
                rest.push(super::super::parametric_helpers::substitute_into(
                    other, &env,
                ));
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
