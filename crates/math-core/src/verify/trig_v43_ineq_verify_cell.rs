//! Layer B independent periodic cell, boundary, pole, and fine-grid verifier
//! (`Confidence::Numeric`).

#![forbid(unsafe_code)]

use std::collections::BTreeSet;

use crate::ast::{
    BaseSet, Confidence, Constraint, Expr, PeriodicInterval, RelOp, SymbolId, VerifyFailure,
};

use super::super::{
    domain_check, numeric_eval, obligations::VerificationContext,
    tcb_gates_v3::periodic_family_gate_ok,
};
use super::alg_check;
use super::cell_eval::{
    collect_trig_poles, compute_period, constraint_expr, eval_rel_at_expr, eval_rel_f64,
    period_f64, sort_dedup_f64,
};
use super::eval_util::{PeriodKind, lcm_period, parse_period};

const MAX_INTERVALS: usize = 32;
const MAX_PERIOD_MULT: i64 = 24;
const GRID_POINTS: usize = 97;
const EPS: f64 = 1e-7;

struct Seg {
    lo: f64,
    hi: f64,
    lo_c: bool,
    hi_c: bool,
    lo_seam: bool,
    hi_seam: bool,
    lo_e: Expr,
    hi_e: Expr,
}

/// Verifies `Answer::PeriodicIntervalSet` using Layer A (exact) then Layer B (cell + grid).
pub(super) fn verify_periodic(
    ctx: &VerificationContext<'_>,
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
    intervals: &[PeriodicInterval],
) -> Option<Result<Confidence, VerifyFailure>> {
    if let Some(res) = alg_check::verify_exact_periodic(ctx, op, left, right, var, intervals) {
        return Some(res);
    }
    let prob_per = compute_period(ctx.original_problem, var)?;
    Some(verify_periodic_cells(
        ctx, op, left, right, var, intervals, &prob_per,
    ))
}

fn verify_periodic_cells(
    ctx: &VerificationContext<'_>,
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
    intervals: &[PeriodicInterval],
    prob_per: &PeriodKind,
) -> Result<Confidence, VerifyFailure> {
    let err = VerifyFailure::IntervalSignMismatch;
    if !periodic_family_gate_ok(intervals.is_empty(), true, true) || intervals.len() > MAX_INTERVALS
    {
        return Err(err);
    }
    let Some((m_f64, segs)) = expand_and_validate_segs(intervals, var, prob_per) else {
        return Err(err);
    };
    let mut req = BTreeSet::new();
    domain_check::collect_required(ctx.original_problem, BaseSet::Real, &mut req);
    let mut crits = collect_periodic_crits(ctx.original_problem, var, &segs, m_f64);
    sort_dedup_f64(&mut crits, m_f64);
    for seg in &segs {
        if !seg.lo_seam
            && !verify_endpoint(
                op, left, right, var, &req, &segs, m_f64, &seg.lo_e, seg.lo, seg.lo_c,
            )
        {
            return Err(err);
        }
        if !seg.hi_seam
            && !verify_endpoint(
                op, left, right, var, &req, &segs, m_f64, &seg.hi_e, seg.hi, seg.hi_c,
            )
        {
            return Err(err);
        }
    }
    if !verify_all_cells_and_grid(op, left, right, var, &req, &segs, &crits, m_f64) {
        return Err(err);
    }
    Ok(Confidence::Numeric)
}

fn expand_and_validate_segs(
    intervals: &[PeriodicInterval],
    var: &SymbolId,
    prob_per: &PeriodKind,
) -> Option<(f64, Vec<Seg>)> {
    let (m_f64, parsed) = compute_common_period(intervals, var, prob_per)?;
    let mut segs = Vec::new();
    for (iv, p) in parsed {
        expand_one_periodic(iv, &p, m_f64, &mut segs)?;
    }
    segs.sort_by(|a, b| a.lo.total_cmp(&b.lo).then_with(|| a.hi.total_cmp(&b.hi)));
    for pair in segs.windows(2) {
        if pair[1].lo < pair[0].hi - EPS {
            return None;
        }
    }
    Some((m_f64, segs))
}

fn compute_common_period<'a>(
    intervals: &'a [PeriodicInterval],
    var: &SymbolId,
    prob_per: &PeriodKind,
) -> Option<(f64, Vec<(&'a PeriodicInterval, PeriodKind)>)> {
    let mut m_per = prob_per.clone();
    let mut parsed = Vec::with_capacity(intervals.len());
    for iv in intervals {
        if iv.param == *var
            || !iv.lower.free_symbols().is_empty()
            || !iv.upper.free_symbols().is_empty()
        {
            return None;
        }
        let p = parse_period(&iv.period)?;
        m_per = lcm_period(&m_per, &p)?;
        parsed.push((iv, p));
    }
    let m_f64 = period_f64(&m_per)?;
    if m_f64 <= 1e-9 || (m_f64 / period_f64(prob_per)?) > (MAX_PERIOD_MULT as f64) + 0.5 {
        return None;
    }
    Some((m_f64, parsed))
}

fn expand_one_periodic(
    iv: &PeriodicInterval,
    p: &PeriodKind,
    m_f64: f64,
    segs: &mut Vec<Seg>,
) -> Option<()> {
    let pv = period_f64(p)?;
    let lv = numeric_eval::numeric_value(&iv.lower)?;
    let hv = numeric_eval::numeric_value(&iv.upper)?;
    let deg = (hv - lv).abs() <= EPS;
    if hv < lv - EPS || hv - lv > pv + EPS || (deg && !(iv.lower_closed && iv.upper_closed)) {
        return None;
    }
    let reps = (m_f64 / pv).round() as i64;
    if !(1..=MAX_PERIOD_MULT).contains(&reps) {
        return None;
    }
    let span = (hv - lv).max(0.0);
    for k in 0..reps {
        let mut lo = (lv + (k as f64) * pv).rem_euclid(m_f64);
        if (m_f64 - lo).abs() <= EPS {
            lo = 0.0;
        }
        push_shifted_segs(iv, k, lo, span, m_f64, segs);
    }
    Some(())
}

fn push_shifted_segs(
    iv: &PeriodicInterval,
    k: i64,
    lo: f64,
    span: f64,
    m_f64: f64,
    segs: &mut Vec<Seg>,
) {
    let sh = |e: &Expr| -> Expr {
        if k == 0 {
            e.clone()
        } else {
            Expr::add(vec![
                e.clone(),
                Expr::mul(vec![iv.period.clone(), Expr::int(k)]),
            ])
        }
    };
    let hi = lo + span;
    if hi <= m_f64 + EPS {
        segs.push(Seg {
            lo,
            hi: hi.min(m_f64),
            lo_c: iv.lower_closed,
            hi_c: iv.upper_closed,
            lo_seam: false,
            hi_seam: false,
            lo_e: sh(&iv.lower),
            hi_e: sh(&iv.upper),
        });
    } else {
        segs.push(Seg {
            lo,
            hi: m_f64,
            lo_c: iv.lower_closed,
            hi_c: true,
            lo_seam: false,
            hi_seam: true,
            lo_e: sh(&iv.lower),
            hi_e: Expr::int(0),
        });
        segs.push(Seg {
            lo: 0.0,
            hi: hi - m_f64,
            lo_c: true,
            hi_c: iv.upper_closed,
            lo_seam: true,
            hi_seam: false,
            lo_e: Expr::int(0),
            hi_e: sh(&iv.upper),
        });
    }
}

fn collect_periodic_crits(expr: &Expr, var: &SymbolId, segs: &[Seg], m_f64: f64) -> Vec<f64> {
    let mut out = Vec::new();
    for s in segs {
        out.push(s.lo);
        out.push(s.hi.rem_euclid(m_f64));
    }
    collect_trig_poles(expr, var, m_f64, &mut out);
    out
}

#[allow(clippy::too_many_arguments)]
fn verify_endpoint(
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
    req: &BTreeSet<Constraint>,
    segs: &[Seg],
    m_f64: f64,
    ep_expr: &Expr,
    x: f64,
    closed: bool,
) -> bool {
    let exact_ok = eval_rel_at_expr(op, left, right, var, ep_expr, req);
    let holds = exact_ok.or_else(|| eval_rel_f64(op, left, right, var, x, req));
    let expected_in = in_segs_mod(segs, x, m_f64);
    if holds != Some(expected_in) || (closed && holds != Some(true)) {
        return false;
    }
    let full = segs.len() == 1
        && (segs[0].hi - segs[0].lo - m_f64).abs() <= EPS
        && segs[0].lo_c
        && segs[0].hi_c;
    if full {
        return true;
    }
    let guard_bdry = req
        .iter()
        .any(|g| numeric_eval::eval_at(constraint_expr(g), var, x).is_none_or(|v| v.abs() <= 1e-5));
    let zero_res = numeric_eval::eval_at(left, var, x)
        .zip(numeric_eval::eval_at(right, var, x))
        .is_some_and(|(a, b)| (a - b).abs() <= 1e-5);
    let d = 1e-4_f64.min(0.05 * m_f64);
    let fl = eval_rel_f64(op, left, right, var, (x - d).rem_euclid(m_f64), req);
    let fr = eval_rel_f64(op, left, right, var, (x + d).rem_euclid(m_f64), req);
    guard_bdry || zero_res || fl != fr || fl != holds
}

#[allow(clippy::too_many_arguments)]
fn verify_all_cells_and_grid(
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
    req: &BTreeSet<Constraint>,
    segs: &[Seg],
    crits: &[f64],
    m_f64: f64,
) -> bool {
    if crits.is_empty() {
        return (0..GRID_POINTS).all(|i| {
            let x = ((i as f64) + 0.5) * m_f64 / (GRID_POINTS as f64);
            eval_rel_f64(op, left, right, var, x, req) == Some(in_segs_mod(segs, x, m_f64))
        });
    }
    let n = crits.len();
    for i in 0..n {
        let c = crits[i];
        let is_verified_ep = segs.iter().any(|s| {
            (!s.lo_seam && (s.lo - c).abs() <= EPS)
                || (!s.hi_seam && (s.hi.rem_euclid(m_f64) - c).abs() <= EPS)
        });
        if !is_verified_ep
            && eval_rel_f64(op, left, right, var, c, req) != Some(in_segs_mod(segs, c, m_f64))
        {
            return false;
        }
        let next = if i + 1 < n {
            crits[i + 1]
        } else {
            crits[0] + m_f64
        };
        for frac in [0.25, 0.5, 0.75] {
            let s = (c + frac * (next - c)).rem_euclid(m_f64);
            if eval_rel_f64(op, left, right, var, s, req) != Some(in_segs_mod(segs, s, m_f64)) {
                return false;
            }
        }
    }
    (0..GRID_POINTS).all(|i| {
        let x = ((i as f64) + 0.37) * m_f64 / (GRID_POINTS as f64);
        let near = crits.iter().any(|&c| {
            let d = (x - c).abs();
            d < 1e-4 || (m_f64 - d).abs() < 1e-4
        });
        near || eval_rel_f64(op, left, right, var, x, req) == Some(in_segs_mod(segs, x, m_f64))
    })
}

fn in_segs_mod(segs: &[Seg], x: f64, m_f64: f64) -> bool {
    let xm = x.rem_euclid(m_f64);
    segs.iter().any(|s| {
        let near_lo = (xm - s.lo).abs() <= EPS || (s.lo <= EPS && (m_f64 - xm).abs() <= EPS);
        let near_hi = (xm - s.hi).abs() <= EPS || ((m_f64 - s.hi).abs() <= EPS && xm <= EPS);
        if near_lo && near_hi {
            s.lo_c && s.hi_c
        } else if near_lo {
            s.lo_c
        } else if near_hi {
            s.hi_c
        } else {
            xm > s.lo && xm < s.hi
        }
    })
}
