//! Exact 1D CAD cell scanning, query evaluation, and canonical interval assembly
//! for Part A parametric queries.
#![forbid(unsafe_code)]

use crate::ast::{Bound, Interval};
use crate::canon::surd::QuadSurd;

use super::alg::{certified_poly_roots, eval_bipoly_param, outer_samples, rel_holds};
use super::alg_chart::factored_rat_set;
use super::eval_crit::{collect_dom_crit, collect_query_crit};
use super::eval_extra::{eval_even_card, eval_root_loc};
use super::eval_range::{eval_range_subset, eval_var_dom};
use super::ir::{BodyPred, Card, QuantKind, QueryNode, QueryTask, RadicalNum, RealSet, VarDom};

/// Solves a single-parameter `QueryTask` into canonical coalesced intervals of `param`.
pub(super) fn solve_query_task(task: &QueryTask) -> Option<Vec<Interval>> {
    let mut crit_polys = Vec::new();
    collect_dom_crit(&task.param_dom, &mut crit_polys);
    collect_query_crit(&task.node, &mut crit_polys)?;
    let mut crit = Vec::new();
    for poly in &crit_polys {
        crit.extend(certified_poly_roots(poly)?);
    }
    let crit = super::super::ineq_extra::sorted_roots(crit).ok()?;
    if crit.len() > 64 {
        return None;
    }
    let samples = outer_samples(&crit)?;
    let mut open_holds = Vec::with_capacity(samples.len());
    for pt in &samples {
        open_holds.push(eval_task_at(task, pt)?);
    }
    let mut pt_holds = Vec::with_capacity(crit.len());
    for pt in &crit {
        pt_holds.push(eval_task_at(task, pt)?);
    }
    assemble_intervals(&crit, &open_holds, &pt_holds)
}

fn eval_task_at(task: &QueryTask, p_val: &QuadSurd) -> Option<bool> {
    let set = eval_var_dom(&task.param_dom, p_val)?;
    if !set.contains(&RadicalNum::from_surd(p_val.clone()))? {
        return Some(false);
    }
    eval_query_node(&task.node, p_val)
}

fn eval_query_node(node: &QueryNode, p_val: &QuadSurd) -> Option<bool> {
    match node {
        QueryNode::Quant1D { kind, dom, body } => eval_quant_node(*kind, dom, body, p_val),
        QueryNode::CardConst {
            dom,
            body,
            op,
            target,
        } => {
            let inter = eval_var_dom(dom, p_val)?.intersect(&eval_body_pred(body, p_val)?)?;
            Some(rel_holds(*op, inter.card()?.cmp(&Card::Finite(*target))))
        }
        QueryNode::CardCmp {
            dom1,
            body1,
            op,
            dom2,
            body2,
        } => {
            let s1 = eval_var_dom(dom1, p_val)?.intersect(&eval_body_pred(body1, p_val)?)?;
            let s2 = eval_var_dom(dom2, p_val)?.intersect(&eval_body_pred(body2, p_val)?)?;
            Some(rel_holds(*op, s1.card()?.cmp(&s2.card()?)))
        }
        QueryNode::EvenCardConst {
            shift,
            x_dom,
            u_poly,
            op,
            target,
        } => {
            let c = eval_even_card(shift, x_dom, u_poly, p_val)?;
            Some(rel_holds(*op, c.cmp(&Card::Finite(*target))))
        }
        QueryNode::EvenCardCmp {
            shift,
            x_dom1,
            x_dom2,
            u_poly,
            op,
        } => {
            let c1 = eval_even_card(shift, x_dom1, u_poly, p_val)?;
            let c2 = eval_even_card(shift, x_dom2, u_poly, p_val)?;
            Some(rel_holds(*op, c1.cmp(&c2)))
        }
        other => eval_query_node_ext(other, p_val),
    }
}

fn eval_quant_node(
    kind: QuantKind,
    dom: &VarDom,
    body: &BodyPred,
    p_val: &QuadSurd,
) -> Option<bool> {
    let d_set = eval_var_dom(dom, p_val)?;
    let b_set = eval_body_pred(body, p_val)?;
    let inter = d_set.intersect(&b_set)?;
    Some(match kind {
        QuantKind::ForAll => d_set.is_subset_of(&b_set)?,
        QuantKind::Exists => !inter.is_empty(),
        QuantKind::NotExists => inter.is_empty(),
        QuantKind::ExistsUnique => inter.card()? == Card::Finite(1),
    })
}

fn eval_query_node_ext(node: &QueryNode, p_val: &QuadSurd) -> Option<bool> {
    match node {
        QueryNode::SetSubset {
            lhs_dom,
            lhs_body,
            nonempty,
            rhs_dom,
            rhs_body,
        } => eval_set_rel(
            (lhs_dom, lhs_body),
            (rhs_dom, rhs_body),
            Some(*nonempty),
            p_val,
        ),
        QueryNode::SetEq {
            lhs_dom,
            lhs_body,
            rhs_dom,
            rhs_body,
        } => eval_set_rel((lhs_dom, lhs_body), (rhs_dom, rhs_body), None, p_val),
        QueryNode::RangeSubset {
            target,
            dom,
            num,
            den,
        } => eval_range_subset(target, dom, num, den, p_val),
        QueryNode::RootLoc { quad, constraints } => eval_root_loc(quad, constraints, p_val),
        QueryNode::And(xs) => eval_bool_all(xs, p_val),
        QueryNode::Or(xs) => eval_bool_any(xs, p_val),
        _ => None,
    }
}

fn eval_set_rel(
    lhs: (&VarDom, &BodyPred),
    rhs: (&VarDom, &BodyPred),
    subset_nonempty: Option<bool>,
    p_val: &QuadSurd,
) -> Option<bool> {
    let ls = eval_var_dom(lhs.0, p_val)?.intersect(&eval_body_pred(lhs.1, p_val)?)?;
    let rs = eval_var_dom(rhs.0, p_val)?.intersect(&eval_body_pred(rhs.1, p_val)?)?;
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

fn eval_bool_all(xs: &[QueryNode], p_val: &QuadSurd) -> Option<bool> {
    for item in xs {
        if !eval_query_node(item, p_val)? {
            return Some(false);
        }
    }
    Some(true)
}

fn eval_bool_any(xs: &[QueryNode], p_val: &QuadSurd) -> Option<bool> {
    for item in xs {
        if eval_query_node(item, p_val)? {
            return Some(true);
        }
    }
    Some(false)
}

fn eval_body_pred(pred: &BodyPred, p_val: &QuadSurd) -> Option<RealSet> {
    match pred {
        BodyPred::True => Some(RealSet::all()),
        BodyPred::RatRel { op, num, den } => {
            let nc = eval_bipoly_param(num, p_val)?;
            let dc = eval_bipoly_param(den, p_val)?;
            factored_rat_set(*op, &[(nc, 1)], &[(dc, 1)])
        }
        BodyPred::FactoredRel {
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
            factored_rat_set(*op, &nums, &dens)
        }
        BodyPred::And(xs) => {
            let mut acc = RealSet::all();
            for item in xs {
                acc = acc.intersect(&eval_body_pred(item, p_val)?)?;
            }
            Some(acc)
        }
        BodyPred::Or(xs) => {
            let mut acc = RealSet::empty();
            for item in xs {
                acc = acc.union(&eval_body_pred(item, p_val)?)?;
            }
            Some(acc)
        }
        BodyPred::Not(inner) => eval_body_pred(inner, p_val)?.complement(),
        BodyPred::Implies(a, b) => {
            let sa = eval_body_pred(a, p_val)?;
            let sb = eval_body_pred(b, p_val)?;
            sa.complement()?.union(&sb)
        }
    }
}

/// Coalesces `(open_holds[0..=m], pt_holds[0..m])` around sorted `crit[0..m]` into `Vec<Interval>`.
pub(super) fn assemble_intervals(
    crit: &[QuadSurd],
    open_holds: &[bool],
    pt_holds: &[bool],
) -> Option<Vec<Interval>> {
    let mut out = Vec::new();
    let mut cur_lo: Option<Bound> = open_holds[0].then(Bound::neg_inf);
    for i in 0..crit.len() {
        let p_expr = crit[i].to_expr();
        match (cur_lo.take(), pt_holds[i], open_holds[i + 1]) {
            (Some(lo), true, true) => cur_lo = Some(lo),
            (Some(lo), true, false) => out.push(Interval::new(lo, Bound::closed(p_expr)).ok()?),
            (Some(lo), false, true) => {
                out.push(Interval::new(lo, Bound::open(p_expr.clone())).ok()?);
                cur_lo = Some(Bound::open(p_expr));
            }
            (Some(lo), false, false) => out.push(Interval::new(lo, Bound::open(p_expr)).ok()?),
            (None, true, true) => cur_lo = Some(Bound::closed(p_expr)),
            (None, true, false) => out.push(Interval::point(p_expr)),
            (None, false, true) => cur_lo = Some(Bound::open(p_expr)),
            (None, false, false) => {}
        }
    }
    if let Some(lo) = cur_lo {
        out.push(Interval::new(lo, Bound::pos_inf()).ok()?);
    }
    Some(out)
}
