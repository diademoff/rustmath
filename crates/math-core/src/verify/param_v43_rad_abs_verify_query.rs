//! Independent TCB verifier for Part B parametric radical & absolute-value queries.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use super::super::param_claim::Grid;
use crate::ast::{Confidence, RelOp, Step, VerifyFailure};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use super::crit::extract_query_critical;
use super::eval_x::eval_rel_atom;
use super::ir::{Card, Pred, QueryKind, QueryTask, RBound, RadNum, RealSet, VarDom};
use super::num::{cell_samples_rat, cmp_rad, rel_holds, sign_one_sqrt};
use super::parse::parse_query;

use super::super::interval_roots::sorted_critical;
use super::super::obligations::VerificationContext;

/// Independently verifies a Part B query step against `ctx.original_problem` and `ctx.answer`.
pub(super) fn verify_part_b_query(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Result<Confidence, VerifyFailure> {
    let fail = VerifyFailure::IntervalSignMismatch;
    let task = parse_query(ctx.original_problem, ctx.target_var).ok_or(fail.clone())?;
    let cuts =
        sorted_critical(extract_query_critical(&task).ok_or(fail.clone())?).ok_or(fail.clone())?;
    if cuts.len() > 96 {
        return Err(VerifyFailure::BudgetExceeded("param_rad_abs_verify_grid"));
    }
    let samples = cell_samples_rat(&cuts)
        .ok_or(fail.clone())?
        .iter()
        .map(QuadSurd::from_rat)
        .collect::<Vec<_>>();
    let domain = eval_var_dom(&task.param_dom, &QuadSurd::from_rat(&Rat::zero())).ok_or(fail)?;
    Grid {
        cuts: &cuts,
        samples: &samples,
        integer: false,
    }
    .verify(ctx, step, &task.param, "param_rad_abs_query", |p| {
        Some(domain.contains(&RadNum::from_surd(p.clone()))? && eval_query_at(&task, p)?)
    })
}

pub(super) fn eval_var_dom(dom: &VarDom, p_val: &QuadSurd) -> Option<RealSet> {
    dom.eval_at(p_val, RadNum::from_surd)
}

fn eval_query_at(task: &QueryTask, p_val: &QuadSurd) -> Option<bool> {
    let x_dom = eval_var_dom(&task.x_dom, p_val)?;
    let sol = eval_pred(&task.body, p_val)?.intersect(&x_dom)?;
    match &task.kind {
        QueryKind::ForAll => sol.equals(&x_dom),
        QueryKind::Exists => Some(!sol.is_empty()),
        QueryKind::NotExists => Some(sol.is_empty()),
        QueryKind::ExistsUnique => Some(sol.card()? == Card::Finite(1)),
        QueryKind::CardCmp(op, target) => Some(cmp_card(sol.card()?, *op, *target)),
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
    if u_sol.card()? == Card::Infinite {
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
