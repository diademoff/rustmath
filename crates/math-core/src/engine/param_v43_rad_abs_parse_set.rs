//! Set-theoretic Part B query parser, binder/domain parsers, and relation helpers.
#![forbid(unsafe_code)]

use crate::ast::{Expr, MathConst, RelOp, SymbolId};
use crate::poly::unipoly::UniPoly;

use super::ir::{EndSpec, QueryKind, QueryTask, VarDom};
use super::parse::pick_param;
use super::parse_expr::{flatten_chained_rel, parse_pred};

/// Parses set-inclusion, set-intersection, and set-equality Part B queries.
pub(super) fn try_parse_set_query(
    expr: &Expr,
    expected_param: Option<&SymbolId>,
) -> Option<QueryTask> {
    if let Expr::Rel(op, l, r) = expr {
        return try_parse_set_rel(expr, *op, l, r, expected_param);
    }
    try_parse_set_inclusion(expr, expected_param)
}

fn try_parse_set_rel(
    whole: &Expr,
    op: RelOp,
    l: &Expr,
    r: &Expr,
    expected_param: Option<&SymbolId>,
) -> Option<QueryTask> {
    if let (Some((xb, b)), true) = (unwrap_set_builder(l), is_set_empty(r)) {
        return build_empty_query(whole, op, xb, b, expected_param);
    }
    if let (true, Some((xb, b))) = (is_set_empty(l), unwrap_set_builder(r)) {
        return build_empty_query(whole, op, xb, b, expected_param);
    }
    if op == RelOp::Eq
        && let Some(t) = try_parse_set_inter_empty(whole, l, r, expected_param)
            .or_else(|| try_parse_set_inter_empty(whole, r, l, expected_param))
    {
        return Some(t);
    }
    if op == RelOp::Eq
        && let Some((xb, b)) = unwrap_set_builder(l)
        && let Some(x_var) = binder_var(xb)
        && let Some(param) = pick_param(whole, std::slice::from_ref(&x_var), expected_param)
        && let Some(target_dom) = parse_set_domain(r, &param)
    {
        let (_, x_dom) = parse_binder(xb, &param)?;
        let body = parse_pred(b, &x_var, &param, 0)?;
        return Some(QueryTask {
            param,
            param_dom: VarDom::all_reals(),
            x_dom,
            body,
            kind: QueryKind::SetEqDom(target_dom),
        });
    }
    None
}

fn try_parse_set_inclusion(expr: &Expr, expected_param: Option<&SymbolId>) -> Option<QueryTask> {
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
    let (sub, sup) = match name.as_str() {
        "set_subset" => (&args[0], &args[1]),
        "set_supset" => (&args[1], &args[0]),
        _ => return None,
    };
    if let Some((xb, b)) = unwrap_set_builder(sup) {
        let x_var = binder_var(xb)?;
        let param = pick_param(expr, std::slice::from_ref(&x_var), expected_param)?;
        let iv_dom = parse_set_domain(sub, &param)?;
        let body = parse_pred(b, &x_var, &param, 0)?;
        return Some(QueryTask {
            param,
            param_dom: VarDom::all_reals(),
            x_dom: iv_dom,
            body,
            kind: QueryKind::ForAll,
        });
    }
    let (nonempty, xb, b) = unwrap_nonempty_set_builder(sub)?;
    let x_var = binder_var(xb)?;
    let param = pick_param(expr, std::slice::from_ref(&x_var), expected_param)?;
    let (_, x_dom) = parse_binder(xb, &param)?;
    let target = parse_set_domain(sup, &param)?;
    let body = parse_pred(b, &x_var, &param, 0)?;
    nonempty.then_some(QueryTask {
        param,
        param_dom: VarDom::all_reals(),
        x_dom,
        body,
        kind: QueryKind::NonEmptySubset(target),
    })
}

fn try_parse_set_inter_empty(
    whole: &Expr,
    inter: &Expr,
    empty: &Expr,
    expected_param: Option<&SymbolId>,
) -> Option<QueryTask> {
    if !is_set_empty(empty) {
        return None;
    }
    let Expr::FuncCall {
        name,
        order: 0,
        args,
    } = inter
    else {
        return None;
    };
    if name.as_str() != "set_inter" || args.len() != 2 {
        return None;
    }
    let (iv_expr, xb, b) = match (unwrap_set_builder(&args[0]), unwrap_set_builder(&args[1])) {
        (Some((xb, b)), None) => (&args[1], xb, b),
        (None, Some((xb, b))) => (&args[0], xb, b),
        _ => return None,
    };
    let x_var = binder_var(xb)?;
    let param = pick_param(whole, std::slice::from_ref(&x_var), expected_param)?;
    let x_dom = parse_set_domain(iv_expr, &param)?;
    let body = parse_pred(b, &x_var, &param, 0)?;
    Some(QueryTask {
        param,
        param_dom: VarDom::all_reals(),
        x_dom,
        body,
        kind: QueryKind::NotExists,
    })
}

fn build_empty_query(
    whole: &Expr,
    op: RelOp,
    xb: &Expr,
    body_expr: &Expr,
    expected_param: Option<&SymbolId>,
) -> Option<QueryTask> {
    let kind = match op {
        RelOp::Neq => QueryKind::Exists,
        RelOp::Eq => QueryKind::NotExists,
        _ => return None,
    };
    let x_var = binder_var(xb)?;
    let param = pick_param(whole, std::slice::from_ref(&x_var), expected_param)?;
    let (_, x_dom) = parse_binder(xb, &param)?;
    let body = parse_pred(body_expr, &x_var, &param, 0)?;
    Some(QueryTask {
        param,
        param_dom: VarDom::all_reals(),
        x_dom,
        body,
        kind,
    })
}

/// Extracts the bound variable symbol from a quantifier or set-builder binder.
pub(super) fn binder_var(binder: &Expr) -> Option<SymbolId> {
    match binder {
        Expr::Symbol(s) => Some(s.clone()),
        Expr::FuncCall {
            name,
            order: 0,
            args,
        } if name.as_str() == "set_in" && args.len() == 2 => {
            let Expr::Symbol(s) = &args[0] else {
                return None;
            };
            Some(s.clone())
        }
        Expr::Rel(_, l, r) => match (l.as_ref(), r.as_ref()) {
            (Expr::Symbol(s), _) | (_, Expr::Symbol(s)) => Some(s.clone()),
            (_, Expr::Rel(_, mid, _)) | (Expr::Rel(_, _, mid), _) => {
                let Expr::Symbol(s) = mid.as_ref() else {
                    return None;
                };
                Some(s.clone())
            }
            _ => None,
        },
        _ => None,
    }
}

/// Parses a binder (`x`, `x in S`, or chained inequality `a <= x <= b`) into `(var, VarDom)`.
pub(super) fn parse_binder(binder: &Expr, param: &SymbolId) -> Option<(SymbolId, VarDom)> {
    match binder {
        Expr::Symbol(s) => Some((s.clone(), VarDom::all_reals())),
        Expr::FuncCall {
            name,
            order: 0,
            args,
        } if name.as_str() == "set_in" && args.len() == 2 => {
            let Expr::Symbol(s) = &args[0] else {
                return None;
            };
            let dom = parse_set_domain(&args[1], param)?;
            Some((s.clone(), dom))
        }
        Expr::Rel(..) => parse_rel_binder(binder, param),
        _ => None,
    }
}

fn parse_rel_binder(expr: &Expr, param: &SymbolId) -> Option<(SymbolId, VarDom)> {
    let mut parts = Vec::new();
    flatten_chained_rel(expr, &mut parts);
    let var = binder_var(expr)?;
    let (mut lo, mut lo_i, mut hi, mut hi_i) = (EndSpec::NegInf, false, EndSpec::PosInf, false);
    for (op, l, r) in parts {
        let (eff_op, bound_e) = if l == Expr::Symbol(var.clone()) {
            (op, r)
        } else if r == Expr::Symbol(var.clone()) {
            (flip_op(op), l)
        } else {
            return None;
        };
        let p = UniPoly::from_expr(&bound_e, param).ok()??;
        match eff_op {
            RelOp::Gt => {
                lo = EndSpec::Poly(p);
                lo_i = false;
            }
            RelOp::Ge => {
                lo = EndSpec::Poly(p);
                lo_i = true;
            }
            RelOp::Lt => {
                hi = EndSpec::Poly(p);
                hi_i = false;
            }
            RelOp::Le => {
                hi = EndSpec::Poly(p);
                hi_i = true;
            }
            _ => return None,
        }
    }
    Some((var, VarDom::single(lo, lo_i, hi, hi_i)))
}

/// Parses a set expression (`set_R`, `interval_*`, `set_diff`, `set_union`) into `VarDom`.
pub(super) fn parse_set_domain(expr: &Expr, param: &SymbolId) -> Option<VarDom> {
    let Expr::FuncCall {
        name,
        order: 0,
        args,
    } = expr
    else {
        return None;
    };
    match name.as_str() {
        "set_R" => Some(VarDom::all_reals()),
        "interval_cc" | "interval_oo" | "interval_co" | "interval_oc" if args.len() == 2 => {
            let lo_i = matches!(name.as_str(), "interval_cc" | "interval_co");
            let hi_i = matches!(name.as_str(), "interval_cc" | "interval_oc");
            let lo = parse_end_spec(&args[0], param)?;
            let hi = parse_end_spec(&args[1], param)?;
            Some(VarDom::single(lo, lo_i, hi, hi_i))
        }
        "set_diff" if args.len() == 2 => parse_set_diff_dom(&args[0], &args[1], param),
        "set_union" if args.len() == 2 => {
            let mut a = parse_set_domain(&args[0], param)?;
            let b = parse_set_domain(&args[1], param)?;
            if !a.excl.is_empty() || !b.excl.is_empty() {
                return None;
            }
            a.ivs.extend(b.ivs);
            Some(a)
        }
        _ => None,
    }
}

fn parse_set_diff_dom(base_e: &Expr, excl_e: &Expr, param: &SymbolId) -> Option<VarDom> {
    let mut base = parse_set_domain(base_e, param)?;
    let Expr::FuncCall {
        name,
        order: 0,
        args,
    } = excl_e
    else {
        return None;
    };
    if name.as_str() != "set_list" {
        return None;
    }
    for pt in args {
        base.excl.push(UniPoly::from_expr(pt, param).ok()??);
    }
    Some(base)
}

fn parse_end_spec(expr: &Expr, param: &SymbolId) -> Option<EndSpec> {
    if is_neg_inf(expr) {
        return Some(EndSpec::NegInf);
    }
    if matches!(expr, Expr::Const(MathConst::Infinity)) {
        return Some(EndSpec::PosInf);
    }
    Some(EndSpec::Poly(UniPoly::from_expr(expr, param).ok()??))
}

fn is_neg_inf(expr: &Expr) -> bool {
    match expr {
        Expr::Mul(xs) if xs.len() == 2 => {
            (xs[0] == Expr::int(-1) && matches!(xs[1], Expr::Const(MathConst::Infinity)))
                || (xs[1] == Expr::int(-1) && matches!(xs[0], Expr::Const(MathConst::Infinity)))
        }
        _ => false,
    }
}

pub(super) fn unwrap_card_set(expr: &Expr) -> Option<&Expr> {
    match expr {
        Expr::FuncCall {
            name,
            order: 0,
            args,
        } if name.as_str() == "card_set" && args.len() == 1 => Some(&args[0]),
        _ => None,
    }
}

pub(super) fn unwrap_set_builder(expr: &Expr) -> Option<(&Expr, &Expr)> {
    match expr {
        Expr::FuncCall {
            name,
            order: 0,
            args,
        } if name.as_str() == "set_builder" && args.len() == 2 => Some((&args[0], &args[1])),
        _ => None,
    }
}

fn unwrap_nonempty_set_builder(expr: &Expr) -> Option<(bool, &Expr, &Expr)> {
    if let Expr::Rel(RelOp::Neq, l, r) = expr {
        if is_set_empty(l)
            && let Some((xb, b)) = unwrap_set_builder(r)
        {
            return Some((true, xb, b));
        }
        if is_set_empty(r)
            && let Some((xb, b)) = unwrap_set_builder(l)
        {
            return Some((true, xb, b));
        }
    }
    None
}

fn is_set_empty(expr: &Expr) -> bool {
    matches!(expr, Expr::FuncCall { name, order: 0, .. } if name.as_str() == "set_empty")
}

pub(super) fn as_usize(expr: &Expr) -> Option<usize> {
    let Expr::Int(v) = expr else {
        return None;
    };
    let n = v.to_i64()?;
    usize::try_from(n).ok()
}

pub(super) fn flip_op(op: RelOp) -> RelOp {
    match op {
        RelOp::Lt => RelOp::Gt,
        RelOp::Gt => RelOp::Lt,
        RelOp::Le => RelOp::Ge,
        RelOp::Ge => RelOp::Le,
        other => other,
    }
}
