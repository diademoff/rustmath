//! Independent TCB verification for inequality disjunctions `union_ineq(r1, r2, ...)`.
//!
//! Verifies that the claimed answer equals the exact set-theoretic union of the
//! verified member intervals (testing critical boundaries and interior sample points
//! directly against every member inequality without trusting the solver).
#![forbid(unsafe_code)]

use crate::ast::{
    Answer, BaseSet, Endpoint, Expr, Interval, RelOp, Step, StepDetail, SymbolId, VerifyFailure,
};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;

use super::exact_eval::{constant_expr_value, eval_at_point};
use super::obligations::VerificationContext;

/// True when `problem` is a `union_ineq(...)` call.
pub(crate) fn is_union(problem: &Expr) -> bool {
    matches!(
        problem,
        Expr::FuncCall {
            name,
            order: 0,
            args,
        } if name.as_str() == "union_ineq" && args.len() >= 2
    )
}

/// Verifies `Obligation::IntervalSignProof` or `Obligation::NoSolutionProof` on `union_ineq`.
pub(crate) fn check(ctx: &VerificationContext<'_>, step: &Step) -> Option<VerifyFailure> {
    let Expr::FuncCall { args, .. } = ctx.original_problem else {
        return Some(VerifyFailure::IntervalSignMismatch);
    };
    let Some(var) = ctx.target_var else {
        return Some(VerifyFailure::IntervalSignMismatch);
    };
    if ctx.active_domain.base_set != BaseSet::Real {
        return Some(VerifyFailure::IntervalSignMismatch);
    }
    let Some(StepDetail::CaseSplit { items, .. }) = &step.detail else {
        return Some(VerifyFailure::IntervalSignMismatch);
    };
    if items.len() != args.len() {
        return Some(VerifyFailure::IntervalSignMismatch);
    }
    let claimed = claimed_intervals(ctx.answer)?;
    let mut points = collect_endpoints(&claimed, items)?;
    points.sort_by(|a, b| a.cmp_real(b).unwrap_or(core::cmp::Ordering::Equal));
    points.dedup();
    for pt in &build_probes(&points) {
        let in_union = args.iter().any(|m| satisfies_rel(m, var, pt));
        let in_claimed = in_intervals(&claimed, pt);
        if in_union != in_claimed {
            return Some(VerifyFailure::IntervalSignMismatch);
        }
    }
    None
}

fn claimed_intervals(answer: Option<&Answer>) -> Option<Vec<Interval>> {
    match answer {
        Some(Answer::IntervalSet { intervals, .. }) => Some(intervals.clone()),
        Some(Answer::Identity(_)) => Some(vec![Interval::all_reals()]),
        Some(Answer::NoSolution { .. }) => Some(Vec::new()),
        _ => None,
    }
}

fn push_interval_endpoints(intervals: &[Interval], out: &mut Vec<QuadSurd>) {
    for iv in intervals {
        if let Endpoint::Finite(e) = iv.lower().endpoint()
            && let Some(v) = constant_expr_value(e)
        {
            out.push(v);
        }
        if let Endpoint::Finite(e) = iv.upper().endpoint()
            && let Some(v) = constant_expr_value(e)
        {
            out.push(v);
        }
    }
}

fn collect_endpoints(
    claimed: &[Interval],
    items: &[crate::ast::CaseItem],
) -> Option<Vec<QuadSurd>> {
    let mut points = Vec::new();
    push_interval_endpoints(claimed, &mut points);
    for item in items {
        let crate::ast::CaseItem::Branch { subproof, .. } = item else {
            return None;
        };
        if let Answer::IntervalSet { intervals, .. } = &subproof.answer {
            push_interval_endpoints(intervals, &mut points);
        }
    }
    Some(points)
}

fn build_probes(points: &[QuadSurd]) -> Vec<QuadSurd> {
    let one = QuadSurd::from_rat(&Rat::one());
    let two = QuadSurd::from_rat(&Rat::from_i64(2));
    let mut out = Vec::new();
    if points.is_empty() {
        out.push(QuadSurd::from_rat(&Rat::zero()));
        out.push(one);
        return out;
    }
    if let Ok(lo) = points[0].checked_sub(&one) {
        out.push(lo);
    }
    for (i, p) in points.iter().enumerate() {
        out.push(p.clone());
        if let Some(next) = points.get(i + 1)
            && let Ok(sum) = p.checked_add(next)
            && let Ok(mid) = sum.checked_div(&two)
        {
            out.push(mid);
        }
    }
    if let Some(last) = points.last()
        && let Ok(hi) = last.checked_add(&one)
    {
        out.push(hi);
    }
    out
}

fn satisfies_rel(rel: &Expr, var: &SymbolId, pt: &QuadSurd) -> bool {
    if let Expr::System(rows) = rel {
        return !rows.is_empty() && rows.iter().all(|r| satisfies_rel(r, var, pt));
    }
    let Expr::Rel(op, l, r) = rel else {
        return false;
    };
    let (Some(lv), Some(rv)) = (eval_at_point(l, var, pt), eval_at_point(r, var, pt)) else {
        return false;
    };
    let Ok(ord) = lv.cmp_real(&rv) else {
        return false;
    };
    match op {
        RelOp::Lt => ord == core::cmp::Ordering::Less,
        RelOp::Le => ord != core::cmp::Ordering::Greater,
        RelOp::Gt => ord == core::cmp::Ordering::Greater,
        RelOp::Ge => ord != core::cmp::Ordering::Less,
        RelOp::Eq => ord == core::cmp::Ordering::Equal,
        RelOp::Neq => ord != core::cmp::Ordering::Equal,
    }
}

fn in_intervals(intervals: &[Interval], pt: &QuadSurd) -> bool {
    intervals.iter().any(|iv| {
        let lo_ok = match iv.lower().endpoint() {
            Endpoint::NegInf => true,
            Endpoint::PosInf => false,
            Endpoint::Finite(e) => constant_expr_value(e).is_some_and(|v| match pt.cmp_real(&v) {
                Ok(core::cmp::Ordering::Greater) => true,
                Ok(core::cmp::Ordering::Equal) => iv.lower().is_inclusive(),
                _ => false,
            }),
        };
        let hi_ok = match iv.upper().endpoint() {
            Endpoint::PosInf => true,
            Endpoint::NegInf => false,
            Endpoint::Finite(e) => constant_expr_value(e).is_some_and(|v| match pt.cmp_real(&v) {
                Ok(core::cmp::Ordering::Less) => true,
                Ok(core::cmp::Ordering::Equal) => iv.upper().is_inclusive(),
                _ => false,
            }),
        };
        lo_ok && hi_ok
    })
}
