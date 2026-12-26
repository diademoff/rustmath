//! Independent TCB parsers for `card_set`, `set_subset`, `set_builder = I`,
//! shifted biquadratic root counts, and quadratic root-location systems.
#![forbid(unsafe_code)]

use std::collections::BTreeSet;

use crate::ast::{Expr, RelOp, SymbolId};
use crate::poly::multivar::MultiPoly;

use super::ir::{VBiPoly, VDom, VNode, VPred, VRootCons};
use super::parse_2var::build_range_vnode;
use super::parse_body::{collect_math_symbols_tcb, func_call_args, parse_vpred_tcb};
use super::parse_dom::{
    expr_to_param_poly_tcb, flatten_rels_tcb, parse_binder_tcb, parse_vdom_tcb,
};
use super::subst::{
    const_i64_tcb, const_rat_tcb, detect_antipalindromic_tcb, detect_shifted_biquad_tcb, flip_op,
    is_all_reals_vdom, try_substitute_tcb,
};

pub(super) fn looks_like_root_loc_tcb(items: &[Expr]) -> bool {
    let mut syms = BTreeSet::new();
    for it in items {
        collect_math_symbols_tcb(it, &mut syms);
    }
    syms.contains(&SymbolId::new("x_1")) && syms.contains(&SymbolId::new("x_2"))
}

pub(super) fn parse_card_or_set_tcb(expr: &Expr, param: &SymbolId) -> Option<VNode> {
    let Expr::Rel(op, l, r) = expr else {
        return None;
    };
    if let Some([sb1]) = func_call_args(l, "card_set", 1) {
        if let Some(k) = const_i64_tcb(r).and_then(|v| usize::try_from(v).ok()) {
            return parse_card_const_tcb(sb1, *op, k, param);
        }
        if let Some([sb2]) = func_call_args(r, "card_set", 1) {
            return parse_card_cmp_tcb(sb1, *op, sb2, param);
        }
    }
    if let Some([sb1]) = func_call_args(r, "card_set", 1)
        && let Some(k) = const_i64_tcb(l).and_then(|v| usize::try_from(v).ok())
    {
        return parse_card_const_tcb(sb1, flip_op(*op), k, param);
    }
    if *op == RelOp::Eq
        && let Some([binder, body]) = func_call_args(l, "set_builder", 2)
        && let Some((x, x_dom)) = parse_binder_tcb(binder, Some(param))
        && let Some(rhs_dom) = parse_vdom_tcb(r, Some(param))
    {
        return Some(VNode::SetEq {
            lhs_dom: x_dom,
            lhs_body: parse_vpred_tcb(body, &x, param)?,
            rhs_dom,
            rhs_body: VPred::True,
        });
    }
    None
}

fn parse_card_const_tcb(sb: &Expr, op: RelOp, target: usize, param: &SymbolId) -> Option<VNode> {
    let [binder, body] = func_call_args(sb, "set_builder", 2)? else {
        return None;
    };
    let (x, x_dom) = parse_binder_tcb(binder, Some(param))?;
    if let Some(quartic) = try_quartic_card_tcb(body, &x, &x_dom, op, target, param) {
        return Some(quartic);
    }
    if let Some([a, b]) = func_call_args(body, "and_rel", 2)
        && let Some(ev) = try_even_card_and_tcb(&x, &x_dom, (a, b), op, target, param)
    {
        return Some(ev);
    }
    let t_sym = SymbolId::new("__t");
    if let Some(sub) = try_substitute_tcb(body, &x, &x_dom, &t_sym, true)
        && sub.bijective
        && let Some(pred) = parse_vpred_tcb(&sub.expr, &t_sym, param)
    {
        return Some(VNode::CardConst {
            dom: sub.range,
            body: pred,
            op,
            target,
        });
    }
    Some(VNode::CardConst {
        dom: x_dom,
        body: parse_vpred_tcb(body, &x, param)?,
        op,
        target,
    })
}

fn try_quartic_card_tcb(
    body: &Expr,
    x: &SymbolId,
    x_dom: &VDom,
    op: RelOp,
    target: usize,
    param: &SymbolId,
) -> Option<VNode> {
    let Expr::Rel(RelOp::Eq, l, r) = body else {
        return None;
    };
    let diff = Expr::add(vec![
        l.as_ref().clone(),
        Expr::mul(vec![Expr::int(-1), r.as_ref().clone()]),
    ]);
    let mp = MultiPoly::from_expr(&diff).ok()??;
    if let Some((shift, u_poly)) = detect_shifted_biquad_tcb(&mp, x, param) {
        return Some(VNode::EvenCardConst {
            shift,
            x_dom: x_dom.clone(),
            u_poly,
            op,
            target,
        });
    }
    let (u_poly, t_dom) = detect_antipalindromic_tcb(&mp, x, param, x_dom)?;
    Some(VNode::CardConst {
        dom: t_dom,
        body: VPred::RatRel {
            op: RelOp::Eq,
            num: u_poly,
            den: VBiPoly::one(),
        },
        op,
        target,
    })
}

fn try_even_card_and_tcb(
    x: &SymbolId,
    base_dom: &VDom,
    pair: (&Expr, &Expr),
    op: RelOp,
    target: usize,
    param: &SymbolId,
) -> Option<VNode> {
    if !is_all_reals_vdom(base_dom) {
        return None;
    }
    for (eq_e, dom_e) in [pair, (pair.1, pair.0)] {
        let Expr::Rel(RelOp::Eq, l, r) = eq_e else {
            continue;
        };
        let Some((v, sub_dom)) = parse_binder_tcb(dom_e, Some(param)) else {
            continue;
        };
        if &v != x {
            continue;
        }
        let diff = Expr::add(vec![
            l.as_ref().clone(),
            Expr::mul(vec![Expr::int(-1), r.as_ref().clone()]),
        ]);
        if let Ok(Some(mp)) = MultiPoly::from_expr(&diff)
            && let Some((shift, u_poly)) = detect_shifted_biquad_tcb(&mp, x, param)
        {
            return Some(VNode::EvenCardConst {
                shift,
                x_dom: sub_dom,
                u_poly,
                op,
                target,
            });
        }
    }
    None
}

fn parse_card_cmp_tcb(sb1: &Expr, op: RelOp, sb2: &Expr, param: &SymbolId) -> Option<VNode> {
    let [b1, body1] = func_call_args(sb1, "set_builder", 2)? else {
        return None;
    };
    let [b2, body2] = func_call_args(sb2, "set_builder", 2)? else {
        return None;
    };
    let (x1, d1) = parse_binder_tcb(b1, Some(param))?;
    let (x2, d2) = parse_binder_tcb(b2, Some(param))?;
    if x1 == x2
        && body1 == body2
        && let Expr::Rel(RelOp::Eq, l, r) = body1
    {
        let diff = Expr::add(vec![
            l.as_ref().clone(),
            Expr::mul(vec![Expr::int(-1), r.as_ref().clone()]),
        ]);
        if let Ok(Some(mp)) = MultiPoly::from_expr(&diff)
            && let Some((shift, u_poly)) = detect_shifted_biquad_tcb(&mp, &x1, param)
        {
            return Some(VNode::EvenCardCmp {
                shift,
                x_dom1: d1,
                x_dom2: d2,
                u_poly,
                op,
            });
        }
    }
    Some(VNode::CardCmp {
        dom1: d1,
        body1: parse_vpred_tcb(body1, &x1, param)?,
        op,
        dom2: d2,
        body2: parse_vpred_tcb(body2, &x2, param)?,
    })
}

pub(super) fn parse_set_subset_tcb(expr: &Expr, param: &SymbolId) -> Option<VNode> {
    let [lhs, rhs] = func_call_args(expr, "set_subset", 2)? else {
        return None;
    };
    if let Some(iv_node) = try_iv_subset_vbuilder(lhs, rhs, param) {
        return Some(iv_node);
    }
    let (lhs_sb, nonempty) = unwrap_nonempty_vlhs(lhs);
    let [lb, lbody] = func_call_args(lhs_sb, "set_builder", 2)? else {
        return None;
    };
    let (x, ldom) = parse_binder_tcb(lb, Some(param))?;
    let lpred = parse_vpred_tcb(lbody, &x, param)?;
    if let Some(rdom) = parse_vdom_tcb(rhs, Some(param)) {
        return Some(VNode::SetSubset {
            lhs_dom: ldom,
            lhs_body: lpred,
            nonempty,
            rhs_dom: rdom,
            rhs_body: VPred::True,
        });
    }
    let [rb, rbody] = func_call_args(rhs, "set_builder", 2)? else {
        return None;
    };
    let (rx, rdom) = parse_binder_tcb(rb, Some(param))?;
    let rpred = parse_vpred_tcb(rbody, &rx, param)?;
    (rx == x).then_some(VNode::SetSubset {
        lhs_dom: ldom,
        lhs_body: lpred,
        nonempty,
        rhs_dom: rdom,
        rhs_body: rpred,
    })
}

fn try_iv_subset_vbuilder(lhs: &Expr, rhs: &Expr, param: &SymbolId) -> Option<VNode> {
    let iv_dom = parse_vdom_tcb(lhs, Some(param))?;
    let [e0, e1] = func_call_args(rhs, "set_builder", 2)? else {
        return None;
    };
    if let Some((x, x_dom)) = parse_binder_tcb(e1, Some(param))
        && iv_dom.excl.is_empty()
        && iv_dom.ivs.len() == 1
    {
        return build_range_vnode(&iv_dom.ivs[0], &x, &x_dom, e0, param);
    }
    let (x, x_dom) = parse_binder_tcb(e0, Some(param))?;
    Some(VNode::SetSubset {
        lhs_dom: iv_dom,
        lhs_body: VPred::True,
        nonempty: false,
        rhs_dom: x_dom,
        rhs_body: parse_vpred_tcb(e1, &x, param)?,
    })
}

fn unwrap_nonempty_vlhs(lhs: &Expr) -> (&Expr, bool) {
    match lhs {
        Expr::Rel(RelOp::Neq, a, b) if func_call_args(a, "set_empty", 1).is_some() => (b, true),
        Expr::Rel(RelOp::Neq, a, b) if func_call_args(b, "set_empty", 1).is_some() => (a, true),
        other => (other, false),
    }
}

pub(super) fn parse_root_loc_tcb(items: &[Expr], param: &SymbolId) -> Option<VNode> {
    let (x, x1, x2) = (
        SymbolId::new("x"),
        SymbolId::new("x_1"),
        SymbolId::new("x_2"),
    );
    let mut quad: Option<VBiPoly> = None;
    let mut constraints = Vec::new();
    for it in items {
        let mut syms = BTreeSet::new();
        collect_math_symbols_tcb(it, &mut syms);
        if syms.contains(&x) && !syms.contains(&x1) && !syms.contains(&x2) {
            let Expr::Rel(RelOp::Eq, l, r) = it else {
                return None;
            };
            let diff = Expr::add(vec![
                l.as_ref().clone(),
                Expr::mul(vec![Expr::int(-1), r.as_ref().clone()]),
            ]);
            let mp = MultiPoly::from_expr(&diff).ok()??;
            if mp.degree_in(&x) != 2 || quad.is_some() {
                return None;
            }
            quad = Some(VBiPoly::from_multi(&mp, &x, param)?);
            continue;
        }
        let mut rels = Vec::new();
        flatten_rels_tcb(it, &mut rels);
        if rels.is_empty() {
            return None;
        }
        for (op, l, r) in rels {
            parse_root_cons_tcb(op, &l, &r, (&x1, &x2), param, &mut constraints)?;
        }
    }
    Some(VNode::RootLoc {
        quad: quad?,
        constraints,
    })
}

fn parse_root_cons_tcb(
    op: RelOp,
    l: &Expr,
    r: &Expr,
    roots: (&SymbolId, &SymbolId),
    param: &SymbolId,
    out: &mut Vec<VRootCons>,
) -> Option<()> {
    let is_x1 = |e: &Expr| e == &Expr::Symbol(roots.0.clone());
    let is_x2 = |e: &Expr| e == &Expr::Symbol(roots.1.clone());
    if (is_x1(l) && is_x2(r)) || (is_x2(l) && is_x1(r)) {
        match op {
            RelOp::Lt | RelOp::Gt | RelOp::Neq => out.push(VRootCons::Distinct),
            RelOp::Le | RelOp::Ge => {}
            RelOp::Eq => return None,
        }
        return Some(());
    }
    if is_x1(l) {
        out.push(VRootCons::CmpBound {
            root_idx: 0,
            op,
            bound: expr_to_param_poly_tcb(r, Some(param))?,
        });
        return Some(());
    }
    if is_x2(l) {
        out.push(VRootCons::CmpBound {
            root_idx: 1,
            op,
            bound: expr_to_param_poly_tcb(r, Some(param))?,
        });
        return Some(());
    }
    if is_x1(r) {
        out.push(VRootCons::CmpBound {
            root_idx: 0,
            op: flip_op(op),
            bound: expr_to_param_poly_tcb(l, Some(param))?,
        });
        return Some(());
    }
    if is_x2(r) {
        out.push(VRootCons::CmpBound {
            root_idx: 1,
            op: flip_op(op),
            bound: expr_to_param_poly_tcb(l, Some(param))?,
        });
        return Some(());
    }
    let lr = const_rat_tcb(l)?;
    let rr = const_rat_tcb(r)?;
    super::alg::rel_holds(op, lr.cmp(&rr)).then_some(())
}
