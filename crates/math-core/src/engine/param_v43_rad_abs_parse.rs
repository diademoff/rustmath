//! Top-level Part B query parser and AST symbol/operator classifiers.
#![forbid(unsafe_code)]

use std::collections::BTreeSet;

use crate::ast::{Expr, FuncKind, MathConst, RelOp, SymbolId};

use super::ir::{Pred, QueryKind, QueryTask, RelAtom, VarDom};
use super::parse_2d::try_parse_2d_query;
use super::parse_expr::{parse_pred, parse_rad_abs_expr, substitute_var};
use super::parse_set::{
    as_usize, binder_var, flip_op, parse_binder, try_parse_set_query, unwrap_card_set,
    unwrap_set_builder,
};

const MAX_DEPTH: usize = 64;

/// Collects true mathematical free symbols (ignoring `FuncCall` operator names).
pub(super) fn math_free_symbols(expr: &Expr) -> BTreeSet<SymbolId> {
    let mut out = BTreeSet::new();
    collect_math_syms(expr, &mut out, 0);
    out
}

fn collect_math_syms(expr: &Expr, out: &mut BTreeSet<SymbolId>, depth: usize) {
    if depth > MAX_DEPTH {
        return;
    }
    let next = depth + 1;
    match expr {
        Expr::Symbol(s) => {
            out.insert(s.clone());
        }
        Expr::Pow(a, b) | Expr::Rel(_, a, b) => {
            collect_math_syms(a, out, next);
            collect_math_syms(b, out, next);
        }
        Expr::Add(v) | Expr::Mul(v) | Expr::System(v) | Expr::Func(_, v) => {
            v.iter().for_each(|c| collect_math_syms(c, out, next));
        }
        Expr::FuncCall { name, args, .. } => {
            if !is_protocol_op(name.as_str()) {
                out.insert(name.clone());
            }
            args.iter().for_each(|c| collect_math_syms(c, out, next));
        }
        _ => {}
    }
}

pub(super) fn is_protocol_op(name: &str) -> bool {
    matches!(
        name,
        "forall_rel"
            | "exists_rel"
            | "nexists_rel"
            | "exists_uniq_rel"
            | "card_set"
            | "set_builder"
            | "set_in"
            | "set_R"
            | "set_R2"
            | "set_Z"
            | "set_Z2"
            | "set_empty"
            | "set_list"
            | "set_diff"
            | "set_union"
            | "set_inter"
            | "set_subset"
            | "set_supset"
            | "implies_rel"
            | "iff_rel"
            | "and_rel"
            | "or_rel"
            | "tuple_expr"
            | "interval_cc"
            | "interval_oo"
            | "interval_co"
            | "interval_oc"
            | "min2"
            | "max2"
    )
}

/// True when `expr` contains any `Abs`, `Sqrt`, or `Root`.
pub(super) fn contains_rad_or_abs(expr: &Expr) -> bool {
    matches!(
        expr,
        Expr::Func(FuncKind::Abs | FuncKind::Sqrt | FuncKind::Root, _)
    ) || expr.any_child(contains_rad_or_abs)
}

fn is_forbidden_func(kind: FuncKind) -> bool {
    matches!(
        kind,
        FuncKind::Ln
            | FuncKind::Log10
            | FuncKind::Log
            | FuncKind::Sin
            | FuncKind::Cos
            | FuncKind::Tan
            | FuncKind::Cot
            | FuncKind::Sec
            | FuncKind::Csc
            | FuncKind::Asin
            | FuncKind::Acos
            | FuncKind::Atan
            | FuncKind::Acot
            | FuncKind::Sinh
            | FuncKind::Cosh
            | FuncKind::Tanh
    )
}

/// True when `expr` contains transcendental/unsupported operators for this module.
pub(super) fn has_forbidden_ops(expr: &Expr) -> bool {
    match expr {
        Expr::Func(k, _) if is_forbidden_func(*k) => true,
        Expr::Const(MathConst::Pi | MathConst::E | MathConst::I)
        | Expr::Deriv { .. }
        | Expr::Integral { .. }
        | Expr::Limit { .. }
        | Expr::Sum { .. }
        | Expr::Opaque(_) => true,
        Expr::Pow(b, e) => {
            !e.free_symbols().is_empty() || has_forbidden_ops(b) || has_forbidden_ops(e)
        }
        Expr::FuncCall { name, .. }
            if matches!(
                name.as_str(),
                "set_Z"
                    | "set_Z2"
                    | "opt_min"
                    | "opt_max"
                    | "opt_argmin"
                    | "opt_argmax"
                    | "mod_equiv"
            ) =>
        {
            true
        }
        _ => expr.any_child(has_forbidden_ops),
    }
}

/// Parses a Part B query solving FOR parameter `a`/`b`.
pub(super) fn parse_query(input: &Expr, explicit_target: Option<&SymbolId>) -> Option<QueryTask> {
    if !contains_rad_or_abs(input) || has_forbidden_ops(input) {
        return None;
    }
    if let Some((param, pdom, inner)) = unwrap_outer_set_builder(input) {
        if explicit_target.is_some_and(|t| t != &param) {
            return None;
        }
        let mut task = parse_query_inner(&inner, Some(&param))?;
        task.param_dom = pdom;
        return Some(task);
    }
    parse_query_inner(input, explicit_target)
}

fn unwrap_outer_set_builder(expr: &Expr) -> Option<(SymbolId, VarDom, Expr)> {
    let (binder, body) = unwrap_set_builder(expr)?;
    let dummy = SymbolId::new("__unused_param__");
    let (param, dom) = parse_binder(binder, &dummy)?;
    let is_inner_query = matches!(
        body,
        Expr::FuncCall { name: n, .. }
            if matches!(
                n.as_str(),
                "forall_rel"
                    | "exists_rel"
                    | "nexists_rel"
                    | "exists_uniq_rel"
                    | "set_subset"
                    | "set_supset"
                    | "and_rel"
            )
    ) || matches!(body, Expr::Rel(..));
    is_inner_query.then_some((param, dom, body.clone()))
}

fn parse_query_inner(expr: &Expr, expected_param: Option<&SymbolId>) -> Option<QueryTask> {
    if let Some(task) = try_parse_evenness(expr, expected_param) {
        return Some(task);
    }
    if let Some(task) = try_parse_2d_query(expr, expected_param) {
        return Some(task);
    }
    if let Some(task) = try_parse_quant1d(expr, expected_param) {
        return Some(task);
    }
    if let Some(task) = try_parse_card1d(expr, expected_param) {
        return Some(task);
    }
    if let Some(task) = try_parse_set_query(expr, expected_param) {
        return Some(task);
    }
    try_parse_iff(expr, expected_param)
}

pub(super) fn pick_param(
    expr: &Expr,
    bound: &[SymbolId],
    expected: Option<&SymbolId>,
) -> Option<SymbolId> {
    let mut syms = math_free_symbols(expr);
    for b in bound {
        syms.remove(b);
    }
    if syms.len() != 1 {
        return None;
    }
    let param = syms.into_iter().next()?;
    if expected.is_some_and(|e| e != &param) {
        return None;
    }
    Some(param)
}

/// Parses `{f*(x) = E(x, a), forall x in R, f*(-x) = +/- f*(x)}`.
fn try_parse_evenness(expr: &Expr, expected_param: Option<&SymbolId>) -> Option<QueryTask> {
    let Expr::System(items) = expr else {
        return None;
    };
    if items.len() != 2 {
        return None;
    }
    let (fname, x_var, body_expr) = parse_fn_def(&items[0])?;
    let Expr::FuncCall {
        name,
        order: 0,
        args,
    } = &items[1]
    else {
        return None;
    };
    if name.as_str() != "forall_rel" || args.len() != 2 {
        return None;
    }
    let param = pick_param(body_expr, std::slice::from_ref(&x_var), expected_param)?;
    let (bx, x_dom) = parse_binder(&args[0], &param)?;
    if bx != x_var {
        return None;
    }
    let odd = parse_symmetry_eq(&args[1], &fname, &x_var)?;
    let neg_x = Expr::mul(vec![Expr::int(-1), Expr::Symbol(x_var.clone())]);
    let f_neg = substitute_var(body_expr, &x_var, &neg_x, 0);
    let rhs = if odd {
        Expr::mul(vec![Expr::int(-1), body_expr.clone()])
    } else {
        body_expr.clone()
    };
    let lhs_ra = parse_rad_abs_expr(&f_neg, &x_var, &param, 0)?;
    let rhs_ra = parse_rad_abs_expr(&rhs, &x_var, &param, 0)?;
    Some(QueryTask {
        param,
        param_dom: VarDom::all_reals(),
        x_dom,
        body: Pred::Atom(RelAtom {
            op: RelOp::Eq,
            lhs: lhs_ra,
            rhs: rhs_ra,
        }),
        kind: QueryKind::ForAll,
    })
}

fn parse_fn_def(expr: &Expr) -> Option<(SymbolId, SymbolId, &Expr)> {
    let Expr::Rel(RelOp::Eq, def_l, def_r) = expr else {
        return None;
    };
    match (extract_fn_app(def_l), extract_fn_app(def_r)) {
        (Some((f, Expr::Symbol(x))), None) => Some((f, x, def_r.as_ref())),
        (None, Some((f, Expr::Symbol(x)))) => Some((f, x, def_l.as_ref())),
        _ => None,
    }
}

fn extract_fn_app(expr: &Expr) -> Option<(SymbolId, Expr)> {
    match expr {
        Expr::FuncCall {
            name,
            order: 0,
            args,
        } if args.len() == 1 && !is_protocol_op(name.as_str()) => {
            Some((name.clone(), args[0].clone()))
        }
        Expr::Mul(items) if items.len() == 2 => match (&items[0], &items[1]) {
            (Expr::Symbol(f), arg) => Some((f.clone(), arg.clone())),
            _ => None,
        },
        _ => None,
    }
}

fn is_neg_var(expr: &Expr, var: &SymbolId) -> bool {
    match expr {
        Expr::Mul(items) if items.len() == 2 => {
            (items[0] == Expr::int(-1) && items[1] == Expr::Symbol(var.clone()))
                || (items[1] == Expr::int(-1) && items[0] == Expr::Symbol(var.clone()))
        }
        _ => false,
    }
}

fn parse_symmetry_eq(eq: &Expr, fname: &SymbolId, x_var: &SymbolId) -> Option<bool> {
    let Expr::Rel(RelOp::Eq, l, r) = eq else {
        return None;
    };
    let is_fx = |e: &Expr| {
        extract_fn_app(e).is_some_and(|(f, a)| f == *fname && a == Expr::Symbol(x_var.clone()))
    };
    let is_fneg =
        |e: &Expr| extract_fn_app(e).is_some_and(|(f, a)| f == *fname && is_neg_var(&a, x_var));
    let is_neg_fx = |e: &Expr| match e {
        Expr::Mul(items) if items.len() == 2 => {
            (items[0] == Expr::int(-1) && is_fx(&items[1]))
                || (items[1] == Expr::int(-1) && is_fx(&items[0]))
        }
        _ => false,
    };
    if (is_fneg(l) && is_fx(r)) || (is_fx(l) && is_fneg(r)) {
        return Some(false);
    }
    if (is_fneg(l) && is_neg_fx(r)) || (is_neg_fx(l) && is_fneg(r)) {
        return Some(true);
    }
    None
}

fn try_parse_quant1d(expr: &Expr, expected_param: Option<&SymbolId>) -> Option<QueryTask> {
    let Expr::FuncCall {
        name,
        order: 0,
        args,
    } = expr
    else {
        return None;
    };
    let kind = match name.as_str() {
        "forall_rel" => QueryKind::ForAll,
        "exists_rel" => QueryKind::Exists,
        "nexists_rel" => QueryKind::NotExists,
        "exists_uniq_rel" => QueryKind::ExistsUnique,
        _ => return None,
    };
    if args.len() != 2 {
        return None;
    }
    let x_var = binder_var(&args[0])?;
    let param = pick_param(expr, std::slice::from_ref(&x_var), expected_param)?;
    let (bx, x_dom) = parse_binder(&args[0], &param)?;
    if bx != x_var {
        return None;
    }
    let body = parse_pred(&args[1], &x_var, &param, 0)?;
    Some(QueryTask {
        param,
        param_dom: VarDom::all_reals(),
        x_dom,
        body,
        kind,
    })
}

fn try_parse_card1d(expr: &Expr, expected_param: Option<&SymbolId>) -> Option<QueryTask> {
    let Expr::Rel(op, l, r) = expr else {
        return None;
    };
    let (card_arg, eff_op, target) = match (unwrap_card_set(l), as_usize(r)) {
        (Some(inner), Some(k)) => (inner, *op, k),
        _ => match (as_usize(l), unwrap_card_set(r)) {
            (Some(k), Some(inner)) => (inner, flip_op(*op), k),
            _ => return None,
        },
    };
    let (x_binder, body_expr) = unwrap_set_builder(card_arg)?;
    let x_var = binder_var(x_binder)?;
    let param = pick_param(expr, std::slice::from_ref(&x_var), expected_param)?;
    let (bx, x_dom) = parse_binder(x_binder, &param)?;
    if bx != x_var {
        return None;
    }
    let body = parse_pred(body_expr, &x_var, &param, 0)?;
    Some(QueryTask {
        param,
        param_dom: VarDom::all_reals(),
        x_dom,
        body,
        kind: QueryKind::CardCmp(eff_op, target),
    })
}

fn try_parse_iff(expr: &Expr, expected_param: Option<&SymbolId>) -> Option<QueryTask> {
    let Expr::FuncCall {
        name,
        order: 0,
        args,
    } = expr
    else {
        return None;
    };
    if name.as_str() != "iff_rel" || args.len() != 2 {
        return None;
    }
    let syms = math_free_symbols(expr);
    if syms.len() != 2 {
        return None;
    }
    let x_var = SymbolId::new("x");
    if !syms.contains(&x_var) {
        return None;
    }
    let param = pick_param(expr, std::slice::from_ref(&x_var), expected_param)?;
    let lhs = parse_pred(&args[0], &x_var, &param, 0)?;
    let rhs = parse_pred(&args[1], &x_var, &param, 0)?;
    Some(QueryTask {
        param,
        param_dom: VarDom::all_reals(),
        x_dom: VarDom::all_reals(),
        body: Pred::Iff(Box::new(lhs), Box::new(rhs)),
        kind: QueryKind::ForAll,
    })
}
