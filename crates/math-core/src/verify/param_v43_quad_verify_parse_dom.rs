//! Independent TCB variable binder, set/interval domain, and chained relation parsers.
#![forbid(unsafe_code)]

use std::collections::BTreeSet;

use crate::ast::{Expr, MathConst, RelOp, SymbolId};
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;

use super::ir::{VDom, VDomIv, VEnd};
use super::parse_body::{collect_math_symbols_tcb, func_call_args};
use super::subst::{const_rat_tcb, flip_op};

pub(super) fn parse_binder_tcb(expr: &Expr, param: Option<&SymbolId>) -> Option<(SymbolId, VDom)> {
    if let Expr::Symbol(s) = expr {
        return Some((s.clone(), VDom::all_reals()));
    }
    if let Some([var_e, dom_e]) = func_call_args(expr, "set_in", 2)
        && let Expr::Symbol(s) = var_e
    {
        return Some((s.clone(), parse_vdom_tcb(dom_e, param)?));
    }
    if matches!(expr, Expr::Rel(..)) {
        let mut syms = BTreeSet::new();
        collect_math_symbols_tcb(expr, &mut syms);
        let cands: Vec<SymbolId> = syms.into_iter().filter(|s| param != Some(s)).collect();
        if cands.len() == 1 {
            let var = cands[0].clone();
            return Some((var.clone(), parse_rel_dom_tcb(expr, &var, param)?));
        }
    }
    None
}

pub(super) fn parse_vdom_tcb(expr: &Expr, param: Option<&SymbolId>) -> Option<VDom> {
    if func_call_args(expr, "set_R", 1).is_some() {
        return Some(VDom::all_reals());
    }
    for (tag, li, hi) in [
        ("interval_oo", false, false),
        ("interval_cc", true, true),
        ("interval_co", true, false),
        ("interval_oc", false, true),
    ] {
        if let Some([l, r]) = func_call_args(expr, tag, 2) {
            return Some(VDom::single(
                parse_end_tcb(l, param)?,
                li,
                parse_end_tcb(r, param)?,
                hi,
            ));
        }
    }
    if let Some([base, drop]) = func_call_args(expr, "set_diff", 2) {
        let mut dom = parse_vdom_tcb(base, param)?;
        dom.excl.extend(parse_point_list_tcb(drop, param)?);
        return Some(dom);
    }
    if let Some([left, right]) = func_call_args(expr, "set_union", 2) {
        let mut d1 = parse_vdom_tcb(left, param)?;
        let d2 = parse_vdom_tcb(right, param)?;
        if !d1.excl.is_empty() || !d2.excl.is_empty() {
            return None;
        }
        d1.ivs.extend(d2.ivs);
        return Some(d1);
    }
    None
}

fn parse_point_list_tcb(expr: &Expr, param: Option<&SymbolId>) -> Option<Vec<UniPoly>> {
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
        out.push(expr_to_param_poly_tcb(arg, param)?);
    }
    Some(out)
}

pub(super) fn parse_end_tcb(expr: &Expr, param: Option<&SymbolId>) -> Option<VEnd> {
    if matches!(expr, Expr::Const(MathConst::Infinity)) {
        return Some(VEnd::PosInf);
    }
    if expr.is_neg_infinity()
        || matches!(
            expr,
            Expr::Mul(xs) if xs.len() == 2
                && const_rat_tcb(&xs[0]).is_some_and(|r| r.is_negative())
                && matches!(&xs[1], Expr::Const(MathConst::Infinity))
        )
    {
        return Some(VEnd::NegInf);
    }
    Some(VEnd::Poly(expr_to_param_poly_tcb(expr, param)?))
}

pub(super) fn expr_to_param_poly_tcb(expr: &Expr, param: Option<&SymbolId>) -> Option<UniPoly> {
    if let Some(r) = const_rat_tcb(expr) {
        return Some(UniPoly::constant(r));
    }
    UniPoly::from_expr(expr, param?).ok()?
}

fn parse_rel_dom_tcb(expr: &Expr, var: &SymbolId, param: Option<&SymbolId>) -> Option<VDom> {
    let mut rels = Vec::new();
    flatten_rels_tcb(expr, &mut rels);
    if rels.is_empty() {
        return None;
    }
    let (mut lo, mut hi, mut excl) = ((VEnd::NegInf, false), (VEnd::PosInf, false), Vec::new());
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
        let root_uni = expr_to_param_poly_tcb(&root_mp.to_expr(), param)?;
        let eff = if a_rat.is_negative() { flip_op(op) } else { op };
        match eff {
            RelOp::Gt => lo = (VEnd::Poly(root_uni), false),
            RelOp::Ge => lo = (VEnd::Poly(root_uni), true),
            RelOp::Lt => hi = (VEnd::Poly(root_uni), false),
            RelOp::Le => hi = (VEnd::Poly(root_uni), true),
            RelOp::Neq => excl.push(root_uni),
            RelOp::Eq => return None,
        }
    }
    Some(VDom {
        ivs: vec![VDomIv {
            lo: lo.0,
            lo_incl: lo.1,
            hi: hi.0,
            hi_incl: hi.1,
        }],
        excl,
        is_int: false,
    })
}

pub(super) fn flatten_rels_tcb(expr: &Expr, out: &mut Vec<(RelOp, Expr, Expr)>) {
    let Expr::Rel(op, l, r) = expr else {
        return;
    };
    match (l.as_ref(), r.as_ref()) {
        (_, Expr::Rel(op2, mid, hi)) => {
            out.push((*op, l.as_ref().clone(), mid.as_ref().clone()));
            flatten_rels_tcb(
                &Expr::rel(*op2, mid.as_ref().clone(), hi.as_ref().clone()),
                out,
            );
        }
        (Expr::Rel(op1, lo, mid), _) => {
            flatten_rels_tcb(
                &Expr::rel(*op1, lo.as_ref().clone(), mid.as_ref().clone()),
                out,
            );
            out.push((*op, mid.as_ref().clone(), r.as_ref().clone()));
        }
        _ => out.push((*op, l.as_ref().clone(), r.as_ref().clone())),
    }
}
