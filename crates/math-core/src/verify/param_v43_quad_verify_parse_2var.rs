//! Independent TCB range-inclusion and 2-variable quadratic quantifier parsers.
#![forbid(unsafe_code)]

use std::collections::BTreeSet;

use crate::ast::{Expr, RelOp, SymbolId};
use crate::poly::multivar::MultiPoly;
use crate::poly::rational::extract_multivar_rational;

use super::ir::{VBiPoly, VDom, VDomIv, VNode, VQuant};
use super::parse::{elim_aux_eq_tcb, parse_quant_1d_tcb};
use super::parse_body::{collect_math_symbols_tcb, func_call_args};
use super::parse_dom::parse_binder_tcb;
use super::subst::{is_all_reals_vdom, try_substitute_tcb};
use super::subst_qe::elim_inner_quad_tcb;

pub(super) fn try_parse_forall_exists_range_tcb(
    kind: VQuant,
    binder: &Expr,
    body: &Expr,
    param: &SymbolId,
) -> Option<VNode> {
    if kind != VQuant::ForAll {
        return None;
    }
    let (y_var, y_dom) = parse_binder_tcb(binder, Some(param))?;
    if !y_dom.excl.is_empty() || y_dom.ivs.len() != 1 {
        return None;
    }
    let [x_binder, inner_body] = func_call_args(body, "exists_rel", 2)? else {
        return None;
    };
    let (x_var, x_dom) = parse_binder_tcb(x_binder, Some(param))?;
    let eq_expr = extract_y_eq_tcb(inner_body, &y_var)?;
    build_range_vnode(&y_dom.ivs[0], &x_var, &x_dom, &eq_expr, param)
}

fn extract_y_eq_tcb(expr: &Expr, y: &SymbolId) -> Option<Expr> {
    if let Expr::Rel(RelOp::Eq, l, r) = expr {
        if l.as_ref() == &Expr::Symbol(y.clone()) && !r.free_symbols().contains(y) {
            return Some(r.as_ref().clone());
        }
        if r.as_ref() == &Expr::Symbol(y.clone()) && !l.free_symbols().contains(y) {
            return Some(l.as_ref().clone());
        }
    }
    if let Some([a, b]) = func_call_args(expr, "and_rel", 2) {
        return extract_y_eq_tcb(a, y).or_else(|| extract_y_eq_tcb(b, y));
    }
    None
}

pub(super) fn build_range_vnode(
    target_iv: &VDomIv,
    x_var: &SymbolId,
    x_dom: &VDom,
    value_expr: &Expr,
    param: &SymbolId,
) -> Option<VNode> {
    let t_sym = SymbolId::new("__t");
    let (eff_expr, eff_var, eff_dom) =
        if let Some(sub) = try_substitute_tcb(value_expr, x_var, x_dom, &t_sym, false) {
            (sub.expr, t_sym, sub.range)
        } else {
            (value_expr.clone(), x_var.clone(), x_dom.clone())
        };
    let (num_mp, den_mp) = extract_multivar_rational(&eff_expr).ok()??;
    if num_mp.degree_in(&eff_var) > 2 || den_mp.degree_in(&eff_var) > 2 {
        return None;
    }
    Some(VNode::RangeSubset {
        target: target_iv.clone(),
        dom: eff_dom,
        num: VBiPoly::from_multi(&num_mp, &eff_var, param)?,
        den: VBiPoly::from_multi(&den_mp, &eff_var, param)?,
    })
}

pub(super) fn try_parse_2var_tcb(
    outer_kind: VQuant,
    binder: &Expr,
    body: &Expr,
    param: &SymbolId,
) -> Option<VNode> {
    if let Expr::System(items) = binder
        && items.len() == 2
    {
        let (v1, d1) = parse_binder_tcb(&items[0], Some(param))?;
        let (v2, d2) = parse_binder_tcb(&items[1], Some(param))?;
        if let Some(el) = elim_2var_tcb(outer_kind, (&v2, &d2), outer_kind, (&v1, &d1), body, param)
        {
            return Some(el);
        }
        return elim_2var_tcb(outer_kind, (&v1, &d1), outer_kind, (&v2, &d2), body, param);
    }
    let (v_out, d_out) = parse_binder_tcb(binder, Some(param))?;
    let (inner_kind, inner_binder, inner_body) = match body {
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
    let (v_in, d_in) = parse_binder_tcb(inner_binder, Some(param))?;
    elim_2var_tcb(
        outer_kind,
        (&v_out, &d_out),
        inner_kind,
        (&v_in, &d_in),
        inner_body,
        param,
    )
}

fn elim_2var_tcb(
    outer_kind: VQuant,
    outer: (&SymbolId, &VDom),
    inner_kind: VQuant,
    inner: (&SymbolId, &VDom),
    body: &Expr,
    param: &SymbolId,
) -> Option<VNode> {
    let (v_out, d_out) = outer;
    let (v_in, d_in) = inner;
    if !is_all_reals_vdom(d_in) {
        return None;
    }
    if let Some(elim_body) = elim_aux_eq_tcb(body, v_out, param) {
        let mut syms = BTreeSet::new();
        collect_math_symbols_tcb(&elim_body, &mut syms);
        if !syms.contains(v_in) {
            return parse_quant_1d_tcb(outer_kind, v_out, d_out.clone(), &elim_body, param);
        }
    }
    let Expr::Rel(op, l, r) = body else {
        return None;
    };
    let diff = Expr::add(vec![
        l.as_ref().clone(),
        Expr::mul(vec![Expr::int(-1), r.as_ref().clone()]),
    ]);
    let poly = MultiPoly::from_expr(&diff).ok()??;
    let reduced = elim_inner_quad_tcb(inner_kind, &poly, v_in, v_out, param, *op)?;
    Some(VNode::Quant1D {
        kind: outer_kind,
        dom: d_out.clone(),
        body: reduced,
    })
}
