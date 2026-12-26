//! Exact 1D parametric CAD engine over `Pred1D` queries on `R` and `Z`.
#![forbid(unsafe_code)]

use super::super::param_projection::intersection_cut;
use crate::ast::{Expr, Interval, RelOp};
use crate::canon::interval::real_set;
use crate::canon::surd::QuadSurd;
use crate::poly::unipoly::UniPoly;

use super::num::{BiPoly, RadNum, rel_holds};
use super::parse::VarDom;
use super::roots::{
    assemble_intervals, certified_roots, outer_samples, push_crit_poly, rational_rel_set,
};
use super::setop::{Card, RealSet};

use crate::canon::interval::query::{Predicate, Query};

pub(super) type Pred1D = Predicate<BiPoly>;
pub(super) type Query1D = Query<BiPoly>;

/// Evaluates `Query1D` over `param_dom`, returning exact canonical intervals of `param`.
pub(super) fn solve_query_1d(param_dom: &VarDom, query: &Query1D) -> Option<Vec<Interval>> {
    let mut crit_polys = Vec::new();
    collect_query_crit(param_dom, query, &mut crit_polys)?;
    solve_over_domain(param_dom, crit_polys, |p| eval_query_1d(query, p))
}

pub(super) fn solve_over_domain(
    param_dom: &VarDom,
    mut crit_polys: Vec<UniPoly>,
    holds: impl Fn(&QuadSurd) -> Option<bool>,
) -> Option<Vec<Interval>> {
    param_dom.parameter_cuts(&mut crit_polys)?;
    let mut crit = Vec::new();
    for poly in &crit_polys {
        crit.extend(certified_roots(poly)?);
    }
    let crit = super::super::ineq_extra::sorted_roots(crit).ok()?;
    if crit.len() > 112 {
        return None;
    }
    let samples = outer_samples(&crit)?;
    let test = |p: &QuadSurd| Some(param_dom.contains_real(p)? && holds(p)?);
    let open = samples.iter().map(test).collect::<Option<Vec<_>>>()?;
    let points = crit.iter().map(test).collect::<Option<Vec<_>>>()?;
    if !param_dom.is_int {
        return assemble_intervals(&crit, &open, &points);
    }
    let ints = real_set::RealSet::from_cells(&crit, &points, &open)?.int_members(64)?;
    Some(
        ints.into_iter()
            .map(|k| Interval::point(Expr::int(k)))
            .collect(),
    )
}

fn eval_query_1d(query: &Query1D, p: &QuadSurd) -> Option<bool> {
    let and = matches!(query, Query1D::And(_));
    if let Query1D::And(xs) | Query1D::Or(xs) = query {
        for q in xs {
            if eval_query_1d(q, p)? != and {
                return Some(!and);
            }
        }
        return Some(and);
    }
    let is_int = query.operands()?.first()?.0.is_int;
    for (set, op, target) in witnesses(query, p)? {
        let c = if is_int { set.int_card()? } else { set.card()? };
        if !rel_holds(op, c.cmp(&Card::Finite(target))) {
            return Some(false);
        }
    }
    Some(true)
}

/// Conditions on the cardinality of a set. A universal statement excludes
/// counterexamples, and an inclusion excludes elements of the difference.
pub(super) fn witnesses(query: &Query1D, p: &QuadSurd) -> Option<Vec<(RealSet, RelOp, usize)>> {
    let domain = |d: &VarDom| d.eval_at(p, RadNum::from_surd);
    let members = |d: &VarDom, pred: &Pred1D| domain(d)?.intersect(&eval_pred_1d(pred, p)?);
    let test = match query {
        Query1D::ForAll { dom, pred } => {
            (domain(dom)?.diff(&eval_pred_1d(pred, p)?)?, RelOp::Eq, 0)
        }
        Query1D::Exists { dom, pred } => (members(dom, pred)?, RelOp::Gt, 0),
        Query1D::CardCmp {
            dom,
            pred,
            op,
            target,
        } => (members(dom, pred)?, *op, *target),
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
            let lhs = members(dom1, pred1)?;
            let rhs = members(dom2, pred2)?;
            let mut tests = vec![(lhs.diff(&rhs)?, RelOp::Eq, 0)];
            if matches!(query, Query1D::SetEq { .. }) {
                tests.push((rhs.diff(&lhs)?, RelOp::Eq, 0));
            } else if matches!(query, Query1D::SetSubset { nonempty: true, .. }) {
                tests.push((lhs, RelOp::Gt, 0));
            }
            return Some(tests);
        }
        Query1D::And(_) | Query1D::Or(_) => return None,
    };
    Some(vec![test])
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

fn collect_query_crit(param_dom: &VarDom, query: &Query1D, out: &mut Vec<UniPoly>) -> Option<()> {
    if let Query1D::And(xs) | Query1D::Or(xs) = query {
        return xs
            .iter()
            .try_for_each(|q| collect_query_crit(param_dom, q, out));
    }
    let mut polys = Vec::new();
    let mut ends = Vec::new();
    let operands = query.operands()?;
    for (dom, pred) in &operands {
        pred.boundaries(&mut polys);
        ends.extend(dom.finite_polys());
    }
    emit_all_crit(&polys, &ends, out)?;
    if operands.first()?.0.is_int {
        param_dom.parameter_cuts(out)?;
        super::lattice::refine(query, param_dom, &polys, &ends, out)?;
    }
    Some(())
}

pub(super) fn emit_all_crit(
    polys: &[&BiPoly],
    ends: &[&UniPoly],
    out: &mut Vec<UniPoly>,
) -> Option<()> {
    for &bp in polys {
        let Some(deg) = bp.deg_x() else { continue };
        if deg > 2 {
            return None;
        }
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
            push_crit_poly(out, intersection_cut(&polys[i].coeffs, &polys[j].coeffs)?);
        }
    }
    Some(())
}
