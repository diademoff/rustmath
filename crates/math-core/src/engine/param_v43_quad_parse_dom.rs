//! Parsers for 1D variable binders, set/interval domains, and chained relations.
#![forbid(unsafe_code)]

use std::collections::BTreeSet;

use crate::ast::{Expr, MathConst, RelOp, SymbolId};
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;

use super::ir::{DomIv, EndSpec, VarDom};
use super::parse_body::{collect_math_symbols, func_call_args};
use super::subst::{const_rat, flip_op};

/// Parses a variable binder (`x`, `set_in(x, D)`, `x > c`, `a < x < b`) into `(var, VarDom)`.
pub(super) fn parse_binder(expr: &Expr, param: Option<&SymbolId>) -> Option<(SymbolId, VarDom)> {
    if let Expr::Symbol(s) = expr {
        return Some((s.clone(), VarDom::all_reals()));
    }
    if let Some([var_e, dom_e]) = func_call_args(expr, "set_in", 2)
        && let Expr::Symbol(s) = var_e
    {
        return Some((s.clone(), parse_var_dom(dom_e, param)?));
    }
    if matches!(expr, Expr::Rel(..)) {
        let mut syms = BTreeSet::new();
        collect_math_symbols(expr, &mut syms);
        let candidates: Vec<SymbolId> = syms.into_iter().filter(|s| param != Some(s)).collect();
        if candidates.len() == 1 {
            let var = candidates[0].clone();
            let dom = parse_rel_dom(expr, &var, param)?;
            return Some((var, dom));
        }
    }
    None
}

/// Parses a set expression (`set_R`, `interval_*`, `set_diff`, `set_union`) into `VarDom`.
pub(super) fn parse_var_dom(expr: &Expr, param: Option<&SymbolId>) -> Option<VarDom> {
    if func_call_args(expr, "set_R", 1).is_some() {
        return Some(VarDom::all_reals());
    }
    for (tag, li, hi) in [
        ("interval_oo", false, false),
        ("interval_cc", true, true),
        ("interval_co", true, false),
        ("interval_oc", false, true),
    ] {
        if let Some([l, r]) = func_call_args(expr, tag, 2) {
            let lo = parse_end_spec(l, param)?;
            let hi_e = parse_end_spec(r, param)?;
            return Some(VarDom::single(lo, li, hi_e, hi));
        }
    }
    if let Some([base, drop]) = func_call_args(expr, "set_diff", 2) {
        let mut dom = parse_var_dom(base, param)?;
        dom.excl.extend(parse_point_list(drop, param)?);
        return Some(dom);
    }
    if let Some([left, right]) = func_call_args(expr, "set_union", 2) {
        let mut d1 = parse_var_dom(left, param)?;
        let d2 = parse_var_dom(right, param)?;
        if !d1.excl.is_empty() || !d2.excl.is_empty() {
            return None;
        }
        d1.ivs.extend(d2.ivs);
        return Some(d1);
    }
    None
}

fn parse_point_list(expr: &Expr, param: Option<&SymbolId>) -> Option<Vec<UniPoly>> {
    let Expr::FuncCall {
        name,
        order: 0,
        args,
    } = expr
    else {
        return None;
    };
    if name.as_str() != "set_list" {
        return None;
    }
    let mut out = Vec::with_capacity(args.len());
    for arg in args {
        out.push(expr_to_param_poly(arg, param)?);
    }
    Some(out)
}

pub(super) fn parse_end_spec(expr: &Expr, param: Option<&SymbolId>) -> Option<EndSpec> {
    if is_pos_inf(expr) {
        return Some(EndSpec::PosInf);
    }
    if is_neg_inf(expr) {
        return Some(EndSpec::NegInf);
    }
    Some(EndSpec::Poly(expr_to_param_poly(expr, param)?))
}

pub(super) fn expr_to_param_poly(expr: &Expr, param: Option<&SymbolId>) -> Option<UniPoly> {
    if let Some(r) = const_rat(expr) {
        return Some(UniPoly::constant(r));
    }
    let p = param?;
    UniPoly::from_expr(expr, p).ok()?
}

pub(super) fn is_pos_inf(expr: &Expr) -> bool {
    matches!(expr, Expr::Const(MathConst::Infinity))
}

pub(super) fn is_neg_inf(expr: &Expr) -> bool {
    if expr.is_neg_infinity() {
        return true;
    }
    matches!(
        expr,
        Expr::Mul(items) if items.len() == 2
            && const_rat(&items[0]).is_some_and(|r| r.is_negative())
            && is_pos_inf(&items[1])
    )
}

fn parse_rel_dom(expr: &Expr, var: &SymbolId, param: Option<&SymbolId>) -> Option<VarDom> {
    let mut rels = Vec::new();
    flatten_rels(expr, &mut rels);
    if rels.is_empty() {
        return None;
    }
    let mut lo = (EndSpec::NegInf, false);
    let mut hi = (EndSpec::PosInf, false);
    let mut excl = Vec::new();
    for (op, l, r) in rels {
        let diff = Expr::add(vec![l, Expr::mul(vec![Expr::int(-1), r])]);
        let mp = MultiPoly::from_expr(&diff).ok()??;
        if mp.degree_in(var) != 1 {
            return None;
        }
        let c = mp.coeffs_in(var);
        let a_rat = c.get(&1)?.as_constant()?.clone();
        let b_mp = c.get(&0).cloned().unwrap_or_else(MultiPoly::zero);
        let root_mp = b_mp
            .checked_neg()
            .ok()?
            .checked_scale(&a_rat.checked_recip().ok()?)
            .ok()?;
        let root_uni = expr_to_param_poly(&root_mp.to_expr(), param)?;
        let eff = if a_rat.is_negative() { flip_op(op) } else { op };
        match eff {
            RelOp::Gt => lo = (EndSpec::Poly(root_uni), false),
            RelOp::Ge => lo = (EndSpec::Poly(root_uni), true),
            RelOp::Lt => hi = (EndSpec::Poly(root_uni), false),
            RelOp::Le => hi = (EndSpec::Poly(root_uni), true),
            RelOp::Neq => excl.push(root_uni),
            RelOp::Eq => return None,
        }
    }
    Some(VarDom {
        ivs: vec![DomIv {
            lo: lo.0,
            lo_incl: lo.1,
            hi: hi.0,
            hi_incl: hi.1,
        }],
        excl,
        is_int: false,
    })
}

/// Flattens chained relations (`0 < x < 2`) into atomic `(RelOp, lhs, rhs)` triples.
pub(super) fn flatten_rels(expr: &Expr, out: &mut Vec<(RelOp, Expr, Expr)>) {
    let Expr::Rel(op, l, r) = expr else {
        return;
    };
    match (l.as_ref(), r.as_ref()) {
        (_, Expr::Rel(op2, mid, hi)) => {
            out.push((*op, l.as_ref().clone(), mid.as_ref().clone()));
            flatten_rels(
                &Expr::rel(*op2, mid.as_ref().clone(), hi.as_ref().clone()),
                out,
            );
        }
        (Expr::Rel(op1, lo, mid), _) => {
            flatten_rels(
                &Expr::rel(*op1, lo.as_ref().clone(), mid.as_ref().clone()),
                out,
            );
            out.push((*op, mid.as_ref().clone(), r.as_ref().clone()));
        }
        _ => out.push((*op, l.as_ref().clone(), r.as_ref().clone())),
    }
}
