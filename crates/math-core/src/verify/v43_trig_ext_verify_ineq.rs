//! Independent TCB verifiers for trigonometric inequalities:
//! 1. `check_trig_ineq` (`Obligation::TrigInequalityProof`, `PeriodicIntervalSet`,
//!    supporting both `Pi` and `Rat` periods and degenerate point families).
//! 2. `check_interval` (`Obligation::IntervalSignProof`, `IntervalSet`, for
//!    bounded-domain mixed trig and const-trig-folded algebraic inequalities).

#![forbid(unsafe_code)]

use crate::ast::{
    Answer, BaseSet, Confidence, Endpoint, Expr, Interval, Obligation, PeriodicInterval, RelOp,
    Step, StepKind, SymbolId, VerifyFailure,
};

use super::super::chain_equiv::chain_equiv;
use super::super::domain_check::intrinsic_only;
use super::super::obligations::VerificationContext;
use super::box_range::tcb_extract_box;
use super::util::{
    EQ_TOL, POLE_TOL, tcb_compute_period, tcb_eval_const, tcb_eval_var, tcb_guards,
    tcb_guards_hold, tcb_has_trig_or_inv, tcb_has_var_trig, tcb_holds_f64, tcb_lcm_period,
    tcb_parse_period, tcb_period_f64,
};

/// Verifies `Answer::PeriodicIntervalSet` (`Obligation::TrigInequalityProof`).
pub(crate) fn check_trig_ineq(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Option<Result<Confidence, VerifyFailure>> {
    if ctx.active_domain.base_set != BaseSet::Real
        || step.kind != StepKind::Conclusion
        || !chain_equiv(&step.before, ctx.original_problem)
        || !intrinsic_only(ctx.active_domain, ctx.original_problem)
        || !tcb_has_trig_or_inv(ctx.original_problem)
    {
        return None;
    }
    let Some(Answer::PeriodicIntervalSet { var, intervals }) = ctx.answer else {
        return None;
    };
    let Expr::Rel(op @ (RelOp::Lt | RelOp::Le | RelOp::Gt | RelOp::Ge), left, right) =
        ctx.original_problem
    else {
        return None;
    };
    if intervals.is_empty() || intervals.len() > 64 || ctx.target_vars != [var.clone()] {
        return None;
    }
    let prob_per = tcb_compute_period(ctx.original_problem, var)?;
    let (m_f64, spans) = expand_periodic_spans(intervals, &prob_per, var)?;
    let guards = tcb_guards(ctx.original_problem);
    // Check endpoints + dense 2048-point sign completeness on `[0, m_f64)`.
    if !verify_periodic_spans(*op, left, right, var, &guards, m_f64, &spans) {
        return None;
    }
    Some(Ok(Confidence::Numeric))
}

#[derive(Clone, Copy)]
struct Span {
    lo: f64,
    hi: f64,
    lc: bool,
    hc: bool,
}

fn expand_periodic_spans(
    intervals: &[PeriodicInterval],
    prob_per: &super::util::TcbPeriod,
    var: &SymbolId,
) -> Option<(f64, Vec<Span>)> {
    let mut m_per = prob_per.clone();
    let mut parsed = Vec::new();
    for iv in intervals {
        if !iv.lower.free_symbols().is_empty()
            || !iv.upper.free_symbols().is_empty()
            || !iv.period.free_symbols().is_empty()
            || iv.param == *var
        {
            return None;
        }
        let p = tcb_parse_period(&iv.period)?;
        let pf = tcb_period_f64(&p)?;
        let (lo, hi) = (tcb_eval_const(&iv.lower)?, tcb_eval_const(&iv.upper)?);
        if pf <= 1e-9 || lo > hi + 1e-8 || hi - lo > pf + 1e-8 {
            return None;
        }
        if (hi - lo).abs() <= 1e-8 && (!iv.lower_closed || !iv.upper_closed) {
            return None;
        }
        m_per = tcb_lcm_period(&m_per, &p)?;
        parsed.push((lo, hi, iv.lower_closed, iv.upper_closed, pf));
    }
    let m_f64 = tcb_period_f64(&m_per)?;
    if m_f64 <= 1e-9 || m_f64 > 200.0 {
        return None;
    }
    let mut spans = Vec::new();
    for (lo, hi, lc, hc, pf) in parsed {
        let reps = (m_f64 / pf).round() as i64;
        if !(1..=64).contains(&reps) || (reps as f64 * pf - m_f64).abs() > 1e-6 {
            return None;
        }
        for r in -1..=reps + 1 {
            let a = lo + r as f64 * pf;
            let b = hi + r as f64 * pf;
            if b >= -1e-6 && a <= m_f64 + 1e-6 {
                spans.push(Span {
                    lo: a,
                    hi: b,
                    lc,
                    hc,
                });
            }
        }
    }
    Some((m_f64, spans))
}

fn verify_periodic_spans(
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
    guards: &std::collections::BTreeSet<crate::ast::Constraint>,
    m_f64: f64,
    spans: &[Span],
) -> bool {
    for sp in spans {
        if sp.lo < -1e-7 || sp.lo > m_f64 + 1e-7 {
            continue;
        }
        if eval_ineq(op, left, right, var, guards, sp.lo) != sp.lc {
            return false;
        }
        if sp.hi <= m_f64 + 1e-7 && eval_ineq(op, left, right, var, guards, sp.hi) != sp.hc {
            return false;
        }
        if sp.hi - sp.lo > 1e-6 && !eval_ineq(op, left, right, var, guards, 0.5 * (sp.lo + sp.hi)) {
            return false;
        }
    }
    let n = 2048usize;
    for i in 0..n {
        let x = (i as f64 + 0.37) / n as f64 * m_f64;
        let near_bd = spans
            .iter()
            .any(|s| (x - s.lo).abs() < 2e-3 || (x - s.hi).abs() < 2e-3);
        if near_bd {
            continue;
        }
        let in_set = spans.iter().any(|s| x > s.lo && x < s.hi);
        let holds = eval_ineq(op, left, right, var, guards, x);
        if in_set != holds {
            return false;
        }
    }
    let excl: Vec<(f64, f64)> = spans.iter().map(|s| (s.lo, s.hi)).collect();
    !super::scan::tcb_ineq_holds_outside((op, left, right), guards, var, (0.0, m_f64), &excl)
}

/// Verifies `Answer::IntervalSet` for trig inequalities (`Obligation::IntervalSignProof`).
/// STRICTLY returns `None` for any non-trig or non-`IntervalSignProof` step.
pub(crate) fn check_interval(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Option<Result<Confidence, VerifyFailure>> {
    if step.obligation != Obligation::IntervalSignProof
        || ctx.active_domain.base_set != BaseSet::Real
        || step.kind != StepKind::Conclusion
        || !tcb_has_trig_or_inv(ctx.original_problem)
        || !chain_equiv(&step.before, ctx.original_problem)
        || !intrinsic_only(ctx.active_domain, ctx.original_problem)
    {
        return None;
    }
    let Some(Answer::IntervalSet { var, intervals }) = ctx.answer else {
        return None;
    };
    let Expr::Rel(op @ (RelOp::Lt | RelOp::Le | RelOp::Gt | RelOp::Ge), left, right) =
        ctx.original_problem
    else {
        return None;
    };
    if intervals.is_empty() || intervals.len() > 64 || ctx.target_vars != [var.clone()] {
        return None;
    }
    let spans = parse_real_intervals(intervals)?;
    let guards = tcb_guards(ctx.original_problem);
    if !tcb_has_var_trig(ctx.original_problem, var) {
        return verify_const_folded_intervals(*op, left, right, var, &guards, &spans)
            .then_some(Ok(Confidence::Proved));
    }
    let fbox = tcb_extract_box(ctx.original_problem, var)?;
    if spans
        .iter()
        .any(|s| s.lo < fbox.lo - 1e-6 || s.hi > fbox.hi + 1e-6)
    {
        return None;
    }
    verify_bounded_spans(*op, left, right, var, &guards, (fbox.lo, fbox.hi), &spans)
        .then_some(Ok(Confidence::Numeric))
}

fn parse_real_intervals(intervals: &[Interval]) -> Option<Vec<Span>> {
    let mut out = Vec::with_capacity(intervals.len());
    for iv in intervals {
        let lo = match iv.lower().endpoint() {
            Endpoint::NegInf => f64::NEG_INFINITY,
            Endpoint::Finite(e) => {
                if !e.free_symbols().is_empty() {
                    return None;
                }
                tcb_eval_const(e)?
            }
            Endpoint::PosInf => return None,
        };
        let hi = match iv.upper().endpoint() {
            Endpoint::PosInf => f64::INFINITY,
            Endpoint::Finite(e) => {
                if !e.free_symbols().is_empty() {
                    return None;
                }
                tcb_eval_const(e)?
            }
            Endpoint::NegInf => return None,
        };
        if lo > hi + 1e-8 {
            return None;
        }
        if (hi - lo).abs() <= 1e-8 && (!iv.lower().is_inclusive() || !iv.upper().is_inclusive()) {
            return None;
        }
        out.push(Span {
            lo,
            hi,
            lc: iv.lower().is_inclusive(),
            hc: iv.upper().is_inclusive(),
        });
    }
    for w in out.windows(2) {
        if w[0].hi > w[1].lo + 1e-7 {
            return None;
        }
    }
    Some(out)
}

fn verify_bounded_spans(
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
    guards: &std::collections::BTreeSet<crate::ast::Constraint>,
    bounds: (f64, f64),
    spans: &[Span],
) -> bool {
    let (lo, hi) = bounds;
    for sp in spans {
        if sp.lo.is_finite() && eval_ineq(op, left, right, var, guards, sp.lo) != sp.lc {
            return false;
        }
        if sp.hi.is_finite() && eval_ineq(op, left, right, var, guards, sp.hi) != sp.hc {
            return false;
        }
        if sp.lo.is_finite()
            && sp.hi.is_finite()
            && sp.hi - sp.lo > 1e-6
            && !eval_ineq(op, left, right, var, guards, 0.5 * (sp.lo + sp.hi))
        {
            return false;
        }
    }
    let n = 2048usize;
    for i in 0..n {
        let x = lo + (i as f64 + 0.37) / n as f64 * (hi - lo);
        let near_bd = spans
            .iter()
            .any(|s| (x - s.lo).abs() < 2e-3 || (x - s.hi).abs() < 2e-3);
        if near_bd {
            continue;
        }
        let in_set = spans.iter().any(|s| x > s.lo && x < s.hi);
        if in_set != eval_ineq(op, left, right, var, guards, x) {
            return false;
        }
    }
    let excl: Vec<(f64, f64)> = spans.iter().map(|s| (s.lo, s.hi)).collect();
    !super::scan::tcb_ineq_holds_outside((op, left, right), guards, var, (lo, hi), &excl)
}

fn verify_const_folded_intervals(
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
    guards: &std::collections::BTreeSet<crate::ast::Constraint>,
    spans: &[Span],
) -> bool {
    let mut bds: Vec<f64> = Vec::new();
    for sp in spans {
        if sp.lo.is_finite() {
            bds.push(sp.lo);
        }
        if sp.hi.is_finite() {
            bds.push(sp.hi);
        }
    }
    let min_b = bds.iter().copied().fold(-10.0f64, f64::min) - 20.0;
    let max_b = bds.iter().copied().fold(10.0f64, f64::max) + 20.0;
    if !verify_bounded_spans(op, left, right, var, guards, (min_b, max_b), spans) {
        return false;
    }
    // Check asymptotic tails `+-1e3, +-1e4`.
    for x in [-1e4, -1e3, 1e3, 1e4] {
        let in_set = spans.iter().any(|s| x > s.lo && x < s.hi);
        if in_set != eval_ineq(op, left, right, var, guards, x) {
            return false;
        }
    }
    true
}

fn eval_ineq(
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
    guards: &std::collections::BTreeSet<crate::ast::Constraint>,
    x: f64,
) -> bool {
    if !tcb_guards_hold(guards, var, x) {
        return false;
    }
    let (Some(lv), Some(rv)) = (tcb_eval_var(left, var, x), tcb_eval_var(right, var, x)) else {
        return false;
    };
    let tol = if matches!(op, RelOp::Lt | RelOp::Gt) {
        POLE_TOL
    } else {
        EQ_TOL
    };
    tcb_holds_f64(op, lv, rv, tol)
}
