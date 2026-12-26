//! Part B 1D CAD cell scanner, query/predicate evaluation, and verified `Solution` builder.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{
    Answer, BaseSet, Bound, Completeness, Confidence, Domain, Expr, Interval, MethodId, Obligation,
    RelOp, Report, Root, RuleId, Solution, Step, SymbolId, Unsupported,
};
use crate::canon::canon;
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;
use crate::verify::verify;

use super::crit::extract_query_critical;
use super::eval_x::eval_rel_atom;
use super::ir::{
    Card, EndSpec, Pred, QueryKind, QueryTask, RBound, RadNum, RealIv, RealSet, VarDom,
};
use super::num::{cell_samples_rat, cmp_rad, rel_holds, sign_one_sqrt};

/// Solves a parsed Part B `QueryTask` into a verified `(Solution, Report)`.
pub(super) fn solve_query(
    input: &Expr,
    task: &QueryTask,
) -> Result<Option<(Solution, Report)>, Unsupported> {
    let Some(final_set) = scan_query_set(task) else {
        return Ok(None);
    };
    let Some((answer, obligation, method)) = real_set_to_answer(&task.param, &final_set)? else {
        return Ok(None);
    };
    let step = Step::conclusion(
        RuleId::new("param_rad_abs_query"),
        input.clone(),
        input.clone(),
        obligation,
        Confidence::Proved,
        Vec::new(),
    );
    let solution = Solution {
        problem: input.clone(),
        method,
        target_vars: vec![task.param.clone()],
        steps: vec![step],
        answer,
        alternatives: Vec::new(),
        domain: Domain::real(),
        confidence: Confidence::Proved,
        alternative_eligible_count: 1,
    };
    let report = verify(&solution);
    Ok(report.passed().then_some((solution, report)))
}

fn scan_query_set(task: &QueryTask) -> Option<RealSet> {
    let crit = extract_query_critical(task)?;
    if crit.len() > 64 {
        return None;
    }
    let samples = cell_samples_rat(&crit)?;
    let mut pt_in = Vec::with_capacity(crit.len());
    for c in &crit {
        pt_in.push(eval_query_at(task, c)?);
    }
    let mut iv_in = Vec::with_capacity(samples.len());
    for s in &samples {
        let p_s = QuadSurd::from_rat(s);
        iv_in.push(eval_query_at(task, &p_s)?);
    }
    let pts_rad: Vec<RadNum> = crit.into_iter().map(RadNum::from_surd).collect();
    let raw_set = RealSet::from_cells(&pts_rad, &pt_in, &iv_in)?;
    let pdom = eval_var_dom(&task.param_dom, &QuadSurd::from_rat(&Rat::zero()))?;
    raw_set.intersect(&pdom)
}

/// Evaluates `VarDom` at `p_val: QuadSurd` into an exact `RealSet`.
pub(super) fn eval_var_dom(dom: &VarDom, p_val: &QuadSurd) -> Option<RealSet> {
    let mut raw = Vec::with_capacity(dom.ivs.len());
    for iv in &dom.ivs {
        let lo = eval_end_spec(&iv.lo, iv.lo_incl, p_val)?;
        let hi = eval_end_spec(&iv.hi, iv.hi_incl, p_val)?;
        raw.push(RealIv { lo, hi });
    }
    let mut set = RealSet::from_raw(raw)?;
    for ex in &dom.excl {
        let pt = RadNum::from_surd(ex.eval_surd(p_val).ok()?);
        set = set.subtract(&RealSet::point(pt))?;
    }
    Some(set)
}

fn eval_end_spec(spec: &EndSpec, incl: bool, p_val: &QuadSurd) -> Option<RBound> {
    match spec {
        EndSpec::NegInf => Some(RBound::NegInf),
        EndSpec::PosInf => Some(RBound::PosInf),
        EndSpec::Poly(p) => Some(RBound::Finite {
            val: RadNum::from_surd(p.eval_surd(p_val).ok()?),
            incl,
        }),
    }
}

fn eval_query_at(task: &QueryTask, p_val: &QuadSurd) -> Option<bool> {
    let x_dom = eval_var_dom(&task.x_dom, p_val)?;
    let sol = eval_pred(&task.body, p_val)?.intersect(&x_dom)?;
    match &task.kind {
        QueryKind::ForAll => sol.equals(&x_dom),
        QueryKind::Exists => Some(!sol.is_empty()),
        QueryKind::NotExists => Some(sol.is_empty()),
        QueryKind::ExistsUnique => Some(sol.cardinality() == Card::Finite(1)),
        QueryKind::CardCmp(op, target) => Some(cmp_card(sol.cardinality(), *op, *target)),
        QueryKind::NonEmptySubset(target_dom) => {
            if sol.is_empty() {
                return Some(false);
            }
            let target = eval_var_dom(target_dom, p_val)?;
            sol.intersect(&target)?.equals(&sol)
        }
        QueryKind::SetEqDom(target_dom) => {
            let target = eval_var_dom(target_dom, p_val)?;
            sol.equals(&target)
        }
        QueryKind::WeightedSym2D {
            c1,
            c2,
            d_poly,
            op,
            target,
        } => eval_weighted_2d(&sol, c1, c2, d_poly, p_val, *op, *target),
    }
}

fn eval_weighted_2d(
    u_sol: &RealSet,
    c1: &Rat,
    c2: &Rat,
    d_poly: &UniPoly,
    p_val: &QuadSurd,
    op: RelOp,
    target: usize,
) -> Option<bool> {
    if u_sol.cardinality() == Card::Infinite {
        return Some(cmp_card(Card::Infinite, op, target));
    }
    let d_val = d_poly.eval_surd(p_val).ok()?;
    let (c1_s, c2_s) = (QuadSurd::from_rat(c1), QuadSurd::from_rat(c2));
    let neg_one = QuadSurd::from_rat(&Rat::from_i64(-1));
    let zero_r = RadNum::from_rat(&Rat::zero());
    let mut total = 0usize;
    for iv in &u_sol.ivs {
        let RBound::Finite { val: u, .. } = &iv.lo else {
            return None;
        };
        let da = d_val.checked_sub(&c1_s.checked_mul(&u.base).ok()?).ok()?;
        let db = c1_s
            .checked_mul(&u.coeff)
            .ok()?
            .checked_mul(&neg_one)
            .ok()?;
        let sv = sign_one_sqrt(
            &da.checked_div(&c2_s).ok()?,
            &db.checked_div(&c2_s).ok()?,
            &u.rad,
        )?;
        if sv == Ordering::Less {
            continue;
        }
        let su = cmp_rad(u, &zero_r)?;
        let mult = match (su == Ordering::Equal, sv == Ordering::Equal) {
            (true, true) => 1,
            (true, false) | (false, true) => 2,
            (false, false) => 4,
        };
        total = total.saturating_add(mult);
    }
    Some(cmp_card(Card::Finite(total), op, target))
}

fn cmp_card(card: Card, op: RelOp, target: usize) -> bool {
    match card {
        Card::Finite(n) => rel_holds(op, n.cmp(&target)),
        Card::Infinite => matches!(op, RelOp::Gt | RelOp::Ge | RelOp::Neq),
    }
}

fn eval_pred(pred: &Pred, p_val: &QuadSurd) -> Option<RealSet> {
    match pred {
        Pred::True => Some(RealSet::all()),
        Pred::False => Some(RealSet::empty()),
        Pred::Atom(rel) => eval_rel_atom(rel, p_val),
        Pred::Not(inner) => eval_pred(inner, p_val)?.complement(),
        Pred::And(items) => {
            let mut acc = RealSet::all();
            for it in items {
                acc = acc.intersect(&eval_pred(it, p_val)?)?;
            }
            Some(acc)
        }
        Pred::Or(items) => {
            let mut acc = RealSet::empty();
            for it in items {
                acc = acc.union(&eval_pred(it, p_val)?)?;
            }
            Some(acc)
        }
        Pred::Implies(a, b) => eval_pred(a, p_val)?
            .complement()?
            .union(&eval_pred(b, p_val)?),
        Pred::Iff(a, b) => {
            let (sa, sb) = (eval_pred(a, p_val)?, eval_pred(b, p_val)?);
            let both = sa.intersect(&sb)?;
            let neither = sa.complement()?.intersect(&sb.complement()?)?;
            both.union(&neither)
        }
    }
}

fn real_set_to_answer(
    param: &SymbolId,
    set: &RealSet,
) -> Result<Option<(Answer, Obligation, MethodId)>, Unsupported> {
    if set.is_empty() {
        return Ok(Some((
            Answer::NoSolution {
                base_set: BaseSet::Real,
            },
            Obligation::NoSolutionProof,
            MethodId::InequalityParametric,
        )));
    }
    if matches!(set.cardinality(), Card::Finite(_)) {
        return real_set_to_roots(set);
    }
    real_set_to_intervals(param, set)
}

fn real_set_to_roots(set: &RealSet) -> Result<Option<(Answer, Obligation, MethodId)>, Unsupported> {
    let mut roots = Vec::with_capacity(set.ivs.len());
    for iv in &set.ivs {
        let RBound::Finite { val, .. } = &iv.lo else {
            return Ok(None);
        };
        let Some(surd) = val.as_surd() else {
            return Ok(None);
        };
        roots.push(Root {
            expr: canon(&surd.to_expr())?,
            multiplicity: 1,
        });
    }
    Ok(Some((
        Answer::RootSet {
            roots,
            completeness: Completeness::Complete,
        },
        Obligation::DomainFilter {
            discarded: Vec::new(),
        },
        MethodId::ParametricStandard,
    )))
}

fn real_set_to_intervals(
    param: &SymbolId,
    set: &RealSet,
) -> Result<Option<(Answer, Obligation, MethodId)>, Unsupported> {
    let mut intervals = Vec::with_capacity(set.ivs.len());
    for iv in &set.ivs {
        let Some(lo) = rbound_to_bound(&iv.lo)? else {
            return Ok(None);
        };
        let Some(hi) = rbound_to_bound(&iv.hi)? else {
            return Ok(None);
        };
        intervals.push(Interval::new(lo, hi)?);
    }
    Ok(Some((
        Answer::IntervalSet {
            var: param.clone(),
            intervals,
        },
        Obligation::IntervalSignProof,
        MethodId::InequalityParametric,
    )))
}

fn rbound_to_bound(bound: &RBound) -> Result<Option<Bound>, Unsupported> {
    match bound {
        RBound::NegInf => Ok(Some(Bound::neg_inf())),
        RBound::PosInf => Ok(Some(Bound::pos_inf())),
        RBound::Finite { val, incl } => {
            let Some(surd) = val.as_surd() else {
                return Ok(None);
            };
            let expr = canon(&surd.to_expr())?;
            Ok(Some(if *incl {
                Bound::closed(expr)
            } else {
                Bound::open(expr)
            }))
        }
    }
}
