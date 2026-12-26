//! Independent TCB verifier for Part B parametric radical & absolute-value queries.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{
    Answer, BaseSet, Completeness, Confidence, Endpoint, Interval, Obligation, RelOp, Root, Step,
    SymbolId, VerifyFailure,
};
use crate::canon::interval::cmp_endpoint;
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use super::crit::extract_query_critical;
use super::eval_x::eval_rel_atom;
use super::ir::{
    Card, EndSpec, Pred, QueryKind, QueryTask, RBound, RadNum, RealIv, RealSet, VarDom,
};
use super::num::{cell_samples_rat, cmp_rad, rel_holds, sign_one_sqrt};
use super::parse::parse_query;

use super::super::exact_eval::constant_expr_value;
use super::super::interval_roots::sorted_critical;
use super::super::obligations::VerificationContext;

/// Independently verifies a Part B query step against `ctx.original_problem` and `ctx.answer`.
pub(super) fn verify_part_b_query(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Result<Confidence, VerifyFailure> {
    let fail = failure_for_obligation(&step.obligation);
    let task = parse_query(ctx.original_problem, ctx.target_var).ok_or(fail.clone())?;
    if ctx.target_var != Some(&task.param) {
        return Err(fail);
    }
    let answer = ctx.answer.ok_or(fail.clone())?;
    let (claimed, ans_pts) = parse_and_validate_answer(answer, &step.obligation, &task.param)?;
    let mut all_pts = extract_query_critical(&task).ok_or(fail.clone())?;
    all_pts.extend(ans_pts);
    let grid = sorted_critical(all_pts).ok_or(fail.clone())?;
    if grid.len() > 96 {
        return Err(VerifyFailure::BudgetExceeded("param_rad_abs_verify_grid"));
    }
    let pdom =
        eval_var_dom(&task.param_dom, &QuadSurd::from_rat(&Rat::zero())).ok_or(fail.clone())?;
    verify_grid_equivalence(&task, &pdom, &claimed, &grid, &fail)?;
    Ok(Confidence::Proved)
}

fn verify_grid_equivalence(
    task: &QueryTask,
    pdom: &RealSet,
    claimed: &RealSet,
    grid: &[QuadSurd],
    fail: &VerifyFailure,
) -> Result<(), VerifyFailure> {
    let samples = cell_samples_rat(grid).ok_or(fail.clone())?;
    for pt in grid {
        check_point(task, pdom, claimed, pt, fail)?;
    }
    for s in &samples {
        let p_s = QuadSurd::from_rat(s);
        check_point(task, pdom, claimed, &p_s, fail)?;
    }
    Ok(())
}

fn check_point(
    task: &QueryTask,
    pdom: &RealSet,
    claimed: &RealSet,
    p_val: &QuadSurd,
    fail: &VerifyFailure,
) -> Result<(), VerifyFailure> {
    let rn = RadNum::from_surd(p_val.clone());
    let in_dom = pdom.contains(&rn).ok_or(fail.clone())?;
    let expected = if in_dom {
        eval_query_at(task, p_val).ok_or(fail.clone())?
    } else {
        false
    };
    let got = claimed.contains(&rn).ok_or(fail.clone())?;
    if expected != got {
        return Err(fail.clone());
    }
    Ok(())
}

fn failure_for_obligation(ob: &Obligation) -> VerifyFailure {
    match ob {
        Obligation::NoSolutionProof => VerifyFailure::NoSolutionUnproved,
        Obligation::DomainFilter { .. } => VerifyFailure::NonZeroResidual,
        _ => VerifyFailure::IntervalSignMismatch,
    }
}

fn parse_and_validate_answer(
    answer: &Answer,
    ob: &Obligation,
    param: &SymbolId,
) -> Result<(RealSet, Vec<QuadSurd>), VerifyFailure> {
    match (ob, answer) {
        (
            Obligation::NoSolutionProof,
            Answer::NoSolution {
                base_set: BaseSet::Real,
            },
        ) => Ok((RealSet::empty(), Vec::new())),
        (
            Obligation::DomainFilter { discarded },
            Answer::RootSet {
                roots,
                completeness: Completeness::Complete,
            },
        ) if discarded.is_empty() && !roots.is_empty() => validate_root_set(roots),
        (Obligation::IntervalSignProof, Answer::IntervalSet { var, intervals })
            if var == param && !intervals.is_empty() =>
        {
            validate_interval_set(intervals)
        }
        _ => Err(failure_for_obligation(ob)),
    }
}

fn validate_root_set(roots: &[Root]) -> Result<(RealSet, Vec<QuadSurd>), VerifyFailure> {
    let mut pts = Vec::with_capacity(roots.len());
    let mut raw = Vec::with_capacity(roots.len());
    for root in roots {
        if root.multiplicity == 0 {
            return Err(VerifyFailure::NonZeroResidual);
        }
        let val = constant_expr_value(&root.expr).ok_or(VerifyFailure::NonZeroResidual)?;
        if pts
            .last()
            .is_some_and(|prev: &QuadSurd| prev.cmp_real(&val).ok() != Some(Ordering::Less))
        {
            return Err(VerifyFailure::NonZeroResidual);
        }
        pts.push(val.clone());
        let rn = RadNum::from_surd(val);
        raw.push(RealIv {
            lo: RBound::Finite {
                val: rn.clone(),
                incl: true,
            },
            hi: RBound::Finite {
                val: rn,
                incl: true,
            },
        });
    }
    let set = RealSet::from_raw(raw).ok_or(VerifyFailure::NonZeroResidual)?;
    Ok((set, pts))
}

fn validate_interval_set(
    intervals: &[Interval],
) -> Result<(RealSet, Vec<QuadSurd>), VerifyFailure> {
    let empty_cond = crate::ast::Condition::empty();
    let mut pts = Vec::new();
    let mut raw = Vec::with_capacity(intervals.len());
    for (idx, iv) in intervals.iter().enumerate() {
        let lo = parse_bound(iv.lower().endpoint(), iv.lower().is_inclusive(), &mut pts)?;
        let hi = parse_bound(iv.upper().endpoint(), iv.upper().is_inclusive(), &mut pts)?;
        check_iv_order(&lo, &hi)?;
        if idx > 0 {
            let prev = &intervals[idx - 1];
            let ord = cmp_endpoint(prev.upper().endpoint(), iv.lower().endpoint(), &empty_cond)
                .ok_or(VerifyFailure::IntervalSignMismatch)?;
            let separated = ord == Ordering::Less
                || (ord == Ordering::Equal
                    && !prev.upper().is_inclusive()
                    && !iv.lower().is_inclusive());
            if !separated {
                return Err(VerifyFailure::IntervalSignMismatch);
            }
        }
        raw.push(RealIv { lo, hi });
    }
    let set = RealSet::from_raw(raw).ok_or(VerifyFailure::IntervalSignMismatch)?;
    Ok((set, pts))
}

fn parse_bound(
    ep: &Endpoint,
    incl: bool,
    pts: &mut Vec<QuadSurd>,
) -> Result<RBound, VerifyFailure> {
    match ep {
        Endpoint::NegInf => Ok(RBound::NegInf),
        Endpoint::PosInf => Ok(RBound::PosInf),
        Endpoint::Finite(expr) => {
            let val = constant_expr_value(expr).ok_or(VerifyFailure::IntervalSignMismatch)?;
            pts.push(val.clone());
            Ok(RBound::Finite {
                val: RadNum::from_surd(val),
                incl,
            })
        }
    }
}

fn check_iv_order(lo: &RBound, hi: &RBound) -> Result<(), VerifyFailure> {
    match (lo, hi) {
        (RBound::PosInf, _) | (_, RBound::NegInf) => Err(VerifyFailure::IntervalSignMismatch),
        (RBound::Finite { val: a, incl: ai }, RBound::Finite { val: b, incl: bi }) => {
            match cmp_rad(a, b) {
                Some(Ordering::Less) => Ok(()),
                Some(Ordering::Equal) if *ai && *bi => Ok(()),
                _ => Err(VerifyFailure::IntervalSignMismatch),
            }
        }
        _ => Ok(()),
    }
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
