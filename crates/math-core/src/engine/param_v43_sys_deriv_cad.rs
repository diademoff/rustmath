//! Exact 1D parametric CAD engine over `Pred1D` queries on `R` and `Z`.
#![forbid(unsafe_code)]

use crate::ast::{Endpoint, Expr, Interval, RelOp};
use crate::canon::surd::QuadSurd;
use crate::poly::unipoly::UniPoly;

use super::num::{BiPoly, RadNum, bipoly_resultant_deg2, int_to_rat, rel_holds};
use super::parse::VarDom;
use super::roots::{
    assemble_intervals, certified_roots, floor_rat_i64, outer_samples, push_crit_poly,
    rational_rel_set,
};
use super::setop::{Card, RBound, RealIv, RealSet};

#[derive(Clone, Debug)]
pub(super) enum Pred1D {
    RatRel { op: RelOp, num: BiPoly, den: BiPoly },
    And(Vec<Pred1D>),
    Or(Vec<Pred1D>),
    True,
}

#[derive(Clone, Debug)]
pub(super) enum Query1D {
    ForAll {
        dom: VarDom,
        pred: Pred1D,
    },
    Exists {
        dom: VarDom,
        pred: Pred1D,
    },
    CardCmp {
        dom: VarDom,
        pred: Pred1D,
        op: RelOp,
        target: usize,
    },
    SetEq {
        dom1: VarDom,
        pred1: Pred1D,
        dom2: VarDom,
        pred2: Pred1D,
    },
    SetSubset {
        dom1: VarDom,
        pred1: Pred1D,
        nonempty: bool,
        dom2: VarDom,
        pred2: Pred1D,
    },
    And(Vec<Query1D>),
    Or(Vec<Query1D>),
}

/// Evaluates `Query1D` over `param_dom`, returning exact canonical intervals of `param`.
pub(super) fn solve_query_1d(param_dom: &VarDom, query: &Query1D) -> Option<Vec<Interval>> {
    let mut crit_polys = Vec::new();
    for p in param_dom.finite_polys() {
        push_crit_poly(&mut crit_polys, p.clone());
    }
    collect_query_crit(query, &mut crit_polys)?;
    let mut crit = Vec::new();
    for poly in &crit_polys {
        crit.extend(certified_roots(poly)?);
    }
    let crit = super::super::ineq_extra::sorted_roots(crit).ok()?;
    if crit.len() > 112 {
        return None;
    }
    let samples = outer_samples(&crit)?;
    let open_holds = samples
        .iter()
        .map(|pt| eval_in_param_dom(param_dom, query, pt))
        .collect::<Option<Vec<_>>>()?;
    let pt_holds = crit
        .iter()
        .map(|pt| eval_in_param_dom(param_dom, query, pt))
        .collect::<Option<Vec<_>>>()?;
    let intervals = assemble_intervals(&crit, &open_holds, &pt_holds)?;
    if param_dom.is_int {
        return filter_intervals_to_ints(&intervals);
    }
    Some(intervals)
}

fn filter_intervals_to_ints(intervals: &[Interval]) -> Option<Vec<Interval>> {
    let mut raw = Vec::with_capacity(intervals.len());
    for iv in intervals {
        let to_rb = |b: &crate::ast::Bound| -> Option<RBound> {
            match b.endpoint() {
                Endpoint::Finite(e) => Some(RBound::Finite {
                    val: RadNum::from_surd(QuadSurd::try_from_expr(e).ok()??),
                    incl: b.is_inclusive(),
                }),
                Endpoint::NegInf => Some(RBound::NegInf),
                Endpoint::PosInf => Some(RBound::PosInf),
            }
        };
        raw.push(RealIv {
            lo: to_rb(iv.lower())?,
            hi: to_rb(iv.upper())?,
        });
    }
    let ints = RealSet::from_raw(raw)?.int_members(64)?;
    Some(
        ints.into_iter()
            .map(|k| Interval::point(Expr::int(k)))
            .collect(),
    )
}

fn eval_in_param_dom(param_dom: &VarDom, query: &Query1D, p_val: &QuadSurd) -> Option<bool> {
    if !param_dom
        .eval_at(p_val)?
        .contains(&RadNum::from_surd(p_val.clone()))?
    {
        return Some(false);
    }
    eval_query_1d(query, p_val)
}

fn eval_query_1d(query: &Query1D, p_val: &QuadSurd) -> Option<bool> {
    match query {
        Query1D::ForAll { dom, pred } => dom
            .eval_at(p_val)?
            .is_subset_of(&eval_pred_1d(pred, p_val)?),
        Query1D::Exists { dom, pred } => {
            let inter = dom.eval_at(p_val)?.intersect(&eval_pred_1d(pred, p_val)?)?;
            Some(if dom.is_int {
                inter.int_card()? != Card::Finite(0)
            } else {
                !inter.is_empty()
            })
        }
        Query1D::CardCmp {
            dom,
            pred,
            op,
            target,
        } => {
            let inter = dom.eval_at(p_val)?.intersect(&eval_pred_1d(pred, p_val)?)?;
            let c = if dom.is_int {
                inter.int_card()?
            } else {
                inter.card()?
            };
            Some(rel_holds(*op, c.cmp(&Card::Finite(*target))))
        }
        Query1D::SetEq {
            dom1,
            pred1,
            dom2,
            pred2,
        } => eval_set_cmp(dom1, pred1, dom2, pred2, false, false, p_val),
        Query1D::SetSubset {
            dom1,
            pred1,
            nonempty,
            dom2,
            pred2,
        } => eval_set_cmp(dom1, pred1, dom2, pred2, true, *nonempty, p_val),
        Query1D::And(xs) => eval_query_list(xs, p_val, true),
        Query1D::Or(xs) => eval_query_list(xs, p_val, false),
    }
}

fn eval_set_cmp(
    dom1: &VarDom,
    pred1: &Pred1D,
    dom2: &VarDom,
    pred2: &Pred1D,
    is_subset: bool,
    nonempty: bool,
    p_val: &QuadSurd,
) -> Option<bool> {
    let s1 = dom1
        .eval_at(p_val)?
        .intersect(&eval_pred_1d(pred1, p_val)?)?;
    if is_subset && nonempty && s1.is_empty() {
        return Some(false);
    }
    let s2 = dom2
        .eval_at(p_val)?
        .intersect(&eval_pred_1d(pred2, p_val)?)?;
    if is_subset {
        s1.is_subset_of(&s2)
    } else {
        s1.equals(&s2)
    }
}

fn eval_query_list(xs: &[Query1D], p_val: &QuadSurd, is_and: bool) -> Option<bool> {
    for q in xs {
        let v = eval_query_1d(q, p_val)?;
        if is_and && !v {
            return Some(false);
        }
        if !is_and && v {
            return Some(true);
        }
    }
    Some(is_and)
}

pub(super) fn eval_pred_1d(pred: &Pred1D, p_val: &QuadSurd) -> Option<RealSet> {
    match pred {
        Pred1D::True => Some(RealSet::all()),
        Pred1D::RatRel { op, num, den } => {
            rational_rel_set(&num.eval_param(p_val)?, &den.eval_param(p_val)?, *op)
        }
        Pred1D::And(xs) => {
            let mut acc = RealSet::all();
            for item in xs {
                acc = acc.intersect(&eval_pred_1d(item, p_val)?)?;
            }
            Some(acc)
        }
        Pred1D::Or(xs) => {
            let mut acc = RealSet::empty();
            for item in xs {
                acc = acc.union(&eval_pred_1d(item, p_val)?)?;
            }
            Some(acc)
        }
    }
}

fn collect_query_crit(query: &Query1D, out: &mut Vec<UniPoly>) -> Option<()> {
    match query {
        Query1D::ForAll { dom, pred } | Query1D::Exists { dom, pred } => {
            collect_dom_and_pred_crit(dom, pred, out, dom.is_int.then_some(0))
        }
        Query1D::CardCmp {
            dom, pred, target, ..
        } => collect_dom_and_pred_crit(dom, pred, out, dom.is_int.then_some(*target)),
        Query1D::SetEq {
            dom1,
            pred1,
            dom2,
            pred2,
        }
        | Query1D::SetSubset {
            dom1,
            pred1,
            dom2,
            pred2,
            ..
        } => {
            let mut polys = Vec::new();
            collect_pred_bipolys(pred1, &mut polys);
            collect_pred_bipolys(pred2, &mut polys);
            let mut ends = dom1.finite_polys();
            ends.extend(dom2.finite_polys());
            emit_all_crit(&polys, &ends, out)
        }
        Query1D::And(xs) | Query1D::Or(xs) => {
            xs.iter().try_for_each(|q| collect_query_crit(q, out))
        }
    }
}

fn collect_dom_and_pred_crit(
    dom: &VarDom,
    pred: &Pred1D,
    out: &mut Vec<UniPoly>,
    int_target: Option<usize>,
) -> Option<()> {
    let mut polys = Vec::new();
    collect_pred_bipolys(pred, &mut polys);
    emit_all_crit(&polys, &dom.finite_polys(), out)?;
    if let Some(target) = int_target {
        collect_int_crossing_crit(&polys, target, out)?;
    }
    Some(())
}

fn collect_int_crossing_crit(
    polys: &[&BiPoly],
    target: usize,
    out: &mut Vec<UniPoly>,
) -> Option<()> {
    let mut const_bounds = Vec::new();
    for bp in polys {
        if bp.deg_x() == Some(1)
            && bp.coeff(1).degree() == Some(0)
            && bp.coeff(0).degree() == Some(0)
        {
            let r = bp
                .coeff(0)
                .coeff(0)
                .neg_val()
                .checked_div(&bp.coeff(1).coeff(0))
                .ok()?;
            if let Some(iv) = floor_rat_i64(&r) {
                const_bounds.push(iv);
            }
        }
    }
    let window = i64::try_from(target).ok()?.checked_add(4)?;
    let (lo_k, hi_k) = match (const_bounds.iter().min(), const_bounds.iter().max()) {
        (Some(&mn), Some(&mx)) => (mn.checked_sub(window)?, mx.checked_add(window)?),
        _ => (-16, 16),
    };
    if hi_k - lo_k > 48 {
        return None;
    }
    for bp in polys {
        if bp.deg_x().unwrap_or(0) == 0 {
            continue;
        }
        for k in lo_k..=hi_k {
            push_crit_poly(out, bp.eval_at_x_poly(&UniPoly::constant(int_to_rat(k)))?);
        }
    }
    Some(())
}

pub(super) fn collect_pred_bipolys<'a>(pred: &'a Pred1D, out: &mut Vec<&'a BiPoly>) {
    match pred {
        Pred1D::True => {}
        Pred1D::RatRel { num, den, .. } => {
            out.push(num);
            out.push(den);
        }
        Pred1D::And(xs) | Pred1D::Or(xs) => xs.iter().for_each(|p| collect_pred_bipolys(p, out)),
    }
}

fn emit_all_crit(polys: &[&BiPoly], ends: &[&UniPoly], out: &mut Vec<UniPoly>) -> Option<()> {
    for &bp in polys {
        let Some(deg) = bp.deg_x() else { continue };
        push_crit_poly(out, bp.coeff(deg));
        if deg == 2 {
            push_crit_poly(out, bp.disc_quad()?);
        }
        for &e in ends {
            push_crit_poly(out, bp.eval_at_x_poly(e)?);
        }
    }
    for i in 0..ends.len() {
        for j in (i + 1)..ends.len() {
            push_crit_poly(out, ends[i].checked_sub(ends[j]).ok()?);
        }
    }
    for i in 0..polys.len() {
        for j in (i + 1)..polys.len() {
            if let Some(res) = bipoly_resultant_deg2(polys[i], polys[j]) {
                push_crit_poly(out, res);
            }
        }
    }
    Some(())
}
