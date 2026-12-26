//! Independent TCB Part A query node & body-predicate evaluator.
#![forbid(unsafe_code)]

use crate::canon::surd::QuadSurd;

use super::alg::{eval_bipoly_param, rel_holds};
use super::chart::factored_rat_set_tcb;
use super::eval_extra::{eval_even_card_tcb, eval_root_loc_tcb};
use super::eval_range::{eval_range_subset_tcb, eval_vdom_tcb};
use super::ir::{VCard, VDom, VNode, VPred, VQuant, VRadical, VSet, VTask};

pub(super) fn eval_vtask_at(task: &VTask, p_val: &QuadSurd) -> Option<bool> {
    let p_set = eval_vdom_tcb(&task.param_dom, p_val)?;
    if !p_set.contains(&VRadical::from_surd(p_val.clone()))? {
        return Some(false);
    }
    eval_vnode_at(&task.node, p_val)
}

fn eval_vnode_at(node: &VNode, p_val: &QuadSurd) -> Option<bool> {
    match node {
        VNode::Quant1D { kind, dom, body } => eval_vquant(*kind, dom, body, p_val),
        VNode::CardConst {
            dom,
            body,
            op,
            target,
        } => {
            let inter = eval_vdom_tcb(dom, p_val)?.intersect(&eval_vpred_at(body, p_val)?)?;
            Some(rel_holds(*op, inter.card()?.cmp(&VCard::Finite(*target))))
        }
        VNode::CardCmp {
            dom1,
            body1,
            op,
            dom2,
            body2,
        } => {
            let s1 = eval_vdom_tcb(dom1, p_val)?.intersect(&eval_vpred_at(body1, p_val)?)?;
            let s2 = eval_vdom_tcb(dom2, p_val)?.intersect(&eval_vpred_at(body2, p_val)?)?;
            Some(rel_holds(*op, s1.card()?.cmp(&s2.card()?)))
        }
        VNode::EvenCardConst {
            shift,
            x_dom,
            u_poly,
            op,
            target,
        } => {
            let c = eval_even_card_tcb(shift, x_dom, u_poly, p_val)?;
            Some(rel_holds(*op, c.cmp(&VCard::Finite(*target))))
        }
        VNode::EvenCardCmp {
            shift,
            x_dom1,
            x_dom2,
            u_poly,
            op,
        } => {
            let c1 = eval_even_card_tcb(shift, x_dom1, u_poly, p_val)?;
            let c2 = eval_even_card_tcb(shift, x_dom2, u_poly, p_val)?;
            Some(rel_holds(*op, c1.cmp(&c2)))
        }
        other => eval_vnode_ext_at(other, p_val),
    }
}

fn eval_vquant(kind: VQuant, dom: &VDom, body: &VPred, p_val: &QuadSurd) -> Option<bool> {
    let d = eval_vdom_tcb(dom, p_val)?;
    let b = eval_vpred_at(body, p_val)?;
    let inter = d.intersect(&b)?;
    Some(match kind {
        VQuant::ForAll => d.is_subset_of(&b)?,
        VQuant::Exists => !inter.is_empty(),
        VQuant::NotExists => inter.is_empty(),
        VQuant::ExistsUnique => inter.card()? == VCard::Finite(1),
    })
}

fn eval_vnode_ext_at(node: &VNode, p_val: &QuadSurd) -> Option<bool> {
    match node {
        VNode::SetSubset {
            lhs_dom,
            lhs_body,
            nonempty,
            rhs_dom,
            rhs_body,
        } => eval_vset_rel(
            (lhs_dom, lhs_body),
            (rhs_dom, rhs_body),
            Some(*nonempty),
            p_val,
        ),
        VNode::SetEq {
            lhs_dom,
            lhs_body,
            rhs_dom,
            rhs_body,
        } => eval_vset_rel((lhs_dom, lhs_body), (rhs_dom, rhs_body), None, p_val),
        VNode::RangeSubset {
            target,
            dom,
            num,
            den,
        } => eval_range_subset_tcb(target, dom, num, den, p_val),
        VNode::RootLoc { quad, constraints } => eval_root_loc_tcb(quad, constraints, p_val),
        VNode::And(xs) => eval_vall(xs, p_val),
        VNode::Or(xs) => eval_vany(xs, p_val),
        _ => None,
    }
}

fn eval_vset_rel(
    lhs: (&VDom, &VPred),
    rhs: (&VDom, &VPred),
    subset_nonempty: Option<bool>,
    p_val: &QuadSurd,
) -> Option<bool> {
    let ls = eval_vdom_tcb(lhs.0, p_val)?.intersect(&eval_vpred_at(lhs.1, p_val)?)?;
    let rs = eval_vdom_tcb(rhs.0, p_val)?.intersect(&eval_vpred_at(rhs.1, p_val)?)?;
    match subset_nonempty {
        Some(nonempty) => {
            if nonempty && ls.is_empty() {
                return Some(false);
            }
            ls.is_subset_of(&rs)
        }
        None => ls.equals(&rs),
    }
}

fn eval_vall(xs: &[VNode], p_val: &QuadSurd) -> Option<bool> {
    for item in xs {
        if !eval_vnode_at(item, p_val)? {
            return Some(false);
        }
    }
    Some(true)
}

fn eval_vany(xs: &[VNode], p_val: &QuadSurd) -> Option<bool> {
    for item in xs {
        if eval_vnode_at(item, p_val)? {
            return Some(true);
        }
    }
    Some(false)
}

fn eval_vpred_at(pred: &VPred, p_val: &QuadSurd) -> Option<VSet> {
    match pred {
        VPred::True => Some(VSet::all()),
        VPred::RatRel { op, num, den } => {
            let nc = eval_bipoly_param(num, p_val)?;
            let dc = eval_bipoly_param(den, p_val)?;
            factored_rat_set_tcb(*op, &[(nc, 1)], &[(dc, 1)])
        }
        VPred::FactoredRel {
            op,
            num_factors,
            den_factors,
        } => {
            let mut nums = Vec::with_capacity(num_factors.len());
            for (bp, e) in num_factors {
                nums.push((eval_bipoly_param(bp, p_val)?, *e));
            }
            let mut dens = Vec::with_capacity(den_factors.len());
            for (bp, e) in den_factors {
                dens.push((eval_bipoly_param(bp, p_val)?, *e));
            }
            factored_rat_set_tcb(*op, &nums, &dens)
        }
        VPred::And(xs) => {
            let mut acc = VSet::all();
            for it in xs {
                acc = acc.intersect(&eval_vpred_at(it, p_val)?)?;
            }
            Some(acc)
        }
        VPred::Or(xs) => {
            let mut acc = VSet::empty();
            for it in xs {
                acc = acc.union(&eval_vpred_at(it, p_val)?)?;
            }
            Some(acc)
        }
        VPred::Not(inner) => eval_vpred_at(inner, p_val)?.complement(),
        VPred::Implies(a, b) => eval_vpred_at(a, p_val)?
            .complement()?
            .union(&eval_vpred_at(b, p_val)?),
    }
}
