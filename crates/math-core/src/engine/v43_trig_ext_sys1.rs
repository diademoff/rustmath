//! 1-variable trigonometric system solver:
//! 1. Box/interval-bounded trig equations (`{eq(x), a <= x <= b}`, `{eq(x), |a*x+b| <= c}`).
//! 2. Side-guarded periodic equations (`{eq(x), g(x) > 0 / != 0}`).
//! 3. Common-root 2-equation 1-variable trig systems (`{eq1(x), eq2(x)}`).

#![forbid(unsafe_code)]

use crate::ast::{Answer, Confidence, Expr, FuncKind, RelOp, Solution, SymbolId};
use crate::canon::canon;

use super::common::{
    EVAL_TOL, Family, POLE_TOL, PeriodUnit, compute_period, diff_expr, fold_trig_consts,
    has_trig_or_inv, period_expr, period_f64,
};
use super::eval::{
    build_no_sol, build_periodic_sol, build_roots_sol, eval_f64_const, eval_f64_var,
    guards_hold_f64, holds_f64, intrinsic_domain,
};
use super::finite::{FiniteBox, enumerate_fams_in_box, extract_finite_box, poly_nonneg_bounds};
use super::poly::solve_periodic_eq;
use super::poly_weier::filter_and_dedup;

/// Solves a 1-variable `Expr::System` containing trigonometric relations.
pub(super) fn try_solve_sys1(input: &Expr, var: &SymbolId) -> Option<Solution> {
    let Expr::System(raw) = input else {
        return None;
    };
    if !(2..=6).contains(&raw.len()) || !raw.iter().all(|e| matches!(e, Expr::Rel(..))) {
        return None;
    }
    if !has_trig_or_inv(input) {
        return None;
    }
    let folded: Vec<Expr> = raw.iter().map(fold_trig_consts).collect();
    let (mut eqs, mut side_ineqs) = (Vec::new(), Vec::new());
    for item in folded {
        match &item {
            Expr::Rel(RelOp::Eq, _, _) => eqs.push(item),
            Expr::Rel(RelOp::Lt | RelOp::Le | RelOp::Gt | RelOp::Ge | RelOp::Neq, _, _) => {
                side_ineqs.push(item);
            }
            _ => return None,
        }
    }
    if eqs.is_empty() {
        return None;
    }
    // Check if side inequalities + intrinsic guards produce a finite bounding box!
    if let Some(fbox) = extract_system_box(input, &side_ineqs, var) {
        return solve_boxed_sys1(input, &eqs, &side_ineqs, var, &fbox);
    }
    solve_periodic_sys1(input, &eqs, &side_ineqs, var)
}

fn extract_system_box(input: &Expr, side_ineqs: &[Expr], var: &SymbolId) -> Option<FiniteBox> {
    let mut lo: Option<(f64, Expr, bool)> = None;
    let mut hi: Option<(f64, Expr, bool)> = None;
    if let Some(ib) = extract_finite_box(input, var) {
        lo = Some((ib.lo, ib.lo_expr, ib.lo_closed));
        hi = Some((ib.hi, ib.hi_expr, ib.hi_closed));
    }
    for rel in side_ineqs {
        if let Some((b_lo, b_hi)) = rel_box_bounds(rel, var) {
            update_lo(&mut lo, b_lo);
            update_hi(&mut hi, b_hi);
        }
    }
    let ((lv, le, lc), (hv, he, hc)) = (lo?, hi?);
    (hv - lv <= 200.0).then_some(FiniteBox {
        lo: lv,
        hi: hv,
        lo_expr: le,
        hi_expr: he,
        lo_closed: lc,
        hi_closed: hc,
    })
}

fn update_lo(cur: &mut Option<(f64, Expr, bool)>, cand: Option<(f64, Expr, bool)>) {
    let Some(c) = cand else { return };
    match cur {
        None => *cur = Some(c),
        Some(prev) if c.0 > prev.0 + 1e-11 => *cur = Some(c),
        Some(prev) if (c.0 - prev.0).abs() <= 1e-11 && !c.2 => prev.2 = false,
        _ => {}
    }
}

fn update_hi(cur: &mut Option<(f64, Expr, bool)>, cand: Option<(f64, Expr, bool)>) {
    let Some(c) = cand else { return };
    match cur {
        None => *cur = Some(c),
        Some(prev) if c.0 < prev.0 - 1e-11 => *cur = Some(c),
        Some(prev) if (c.0 - prev.0).abs() <= 1e-11 && !c.2 => prev.2 = false,
        _ => {}
    }
}

#[allow(clippy::type_complexity)]
fn rel_box_bounds(
    rel: &Expr,
    var: &SymbolId,
) -> Option<(Option<(f64, Expr, bool)>, Option<(f64, Expr, bool)>)> {
    let Expr::Rel(op, l, r) = rel else {
        return None;
    };
    if matches!(op, RelOp::Eq | RelOp::Neq) {
        return None;
    }
    if let Some(b) = abs_rel_bounds(*op, l, r, var) {
        return Some(b);
    }
    let (expr, strict) = match op {
        RelOp::Ge => (diff_expr(l, r), false),
        RelOp::Gt => (diff_expr(l, r), true),
        RelOp::Le => (diff_expr(r, l), false),
        RelOp::Lt => (diff_expr(r, l), true),
        _ => return None,
    };
    if let Some(b) = poly_nonneg_bounds(&expr, var, strict) {
        return Some(b);
    }
    let closed = !strict;
    if l.as_ref() == &Expr::Symbol(var.clone()) && r.free_symbols().is_empty() {
        let v = eval_f64_const(r)?;
        return Some(match op {
            RelOp::Ge | RelOp::Gt => (Some((v, r.as_ref().clone(), closed)), None),
            RelOp::Le | RelOp::Lt => (None, Some((v, r.as_ref().clone(), closed))),
            _ => return None,
        });
    }
    if r.as_ref() == &Expr::Symbol(var.clone()) && l.free_symbols().is_empty() {
        let v = eval_f64_const(l)?;
        return Some(match op {
            RelOp::Le | RelOp::Lt => (Some((v, l.as_ref().clone(), closed)), None),
            RelOp::Ge | RelOp::Gt => (None, Some((v, l.as_ref().clone(), closed))),
            _ => return None,
        });
    }
    None
}

#[allow(clippy::type_complexity)]
fn abs_rel_bounds(
    op: RelOp,
    l: &Expr,
    r: &Expr,
    var: &SymbolId,
) -> Option<(Option<(f64, Expr, bool)>, Option<(f64, Expr, bool)>)> {
    if !matches!(op, RelOp::Lt | RelOp::Le) || !r.free_symbols().is_empty() {
        return None;
    }
    let Expr::Func(FuncKind::Abs, a) = l else {
        return None;
    };
    if a.len() != 1 {
        return None;
    }
    let closed = op == RelOp::Le;
    let x1 = super::bounded::solve_linear_in_var(&diff_expr(&a[0], r), var)?;
    let x2 = super::bounded::solve_linear_in_var(&Expr::add(vec![a[0].clone(), r.clone()]), var)?;
    let (v1, v2) = (eval_f64_const(&x1)?, eval_f64_const(&x2)?);
    Some(if v1 <= v2 {
        (Some((v1, x1, closed)), Some((v2, x2, closed)))
    } else {
        (Some((v2, x2, closed)), Some((v1, x1, closed)))
    })
}

fn solve_boxed_sys1(
    input: &Expr,
    eqs: &[Expr],
    side_ineqs: &[Expr],
    var: &SymbolId,
    fbox: &FiniteBox,
) -> Option<Solution> {
    if fbox.lo > fbox.hi + 1e-9 {
        return Some(build_no_sol(
            input,
            var,
            "trig_bounded_contradiction",
            Confidence::Proved,
        ));
    }
    let cands = solve_eq_candidates_in_box(&eqs[0], var, fbox)?;
    let dom = intrinsic_domain(input);
    let mut kept = Vec::new();
    for c in cands {
        let Some(x) = eval_f64_const(&c) else {
            continue;
        };
        if !guards_hold_f64(&dom.constraints, var, x) {
            continue;
        }
        if !all_rels_hold(eqs, side_ineqs, var, x) {
            continue;
        }
        if !kept
            .iter()
            .any(|e| eval_f64_const(e).is_some_and(|v| (v - x).abs() < 1e-6))
        {
            kept.push(c);
        }
    }
    Some(build_roots_sol(
        input,
        var,
        kept,
        "trig_v43_bounded_mixed",
        Confidence::Numeric,
    ))
}

fn solve_eq_candidates_in_box(eq: &Expr, var: &SymbolId, fbox: &FiniteBox) -> Option<Vec<Expr>> {
    if let Some(fams) = solve_periodic_eq(eq, var) {
        return enumerate_fams_in_box(&fams, fbox);
    }
    if let Some(sol) = super::guarded::try_solve_guarded(eq, var)
        .or_else(|| super::bounded::try_solve_bounded(eq, var))
        .or_else(|| super::finite::try_solve_finite_eq(eq, var))
    {
        return match sol.answer {
            Answer::RootSet { roots, .. } => Some(roots.into_iter().map(|r| r.expr).collect()),
            Answer::NoSolution { .. } => Some(Vec::new()),
            Answer::PeriodicSet { families, .. } => {
                let fams: Vec<Family> = families
                    .into_iter()
                    .map(|pf| {
                        let p = if let Some(r) = super::common::pi_multiple(&pf.period) {
                            PeriodUnit::Pi(r)
                        } else {
                            PeriodUnit::Rat(super::common::eval_const_rat(&pf.period)?)
                        };
                        Some(Family {
                            base: pf.base,
                            period: p,
                        })
                    })
                    .collect::<Option<_>>()?;
                enumerate_fams_in_box(&fams, fbox)
            }
            _ => None,
        };
    }
    None
}

fn solve_periodic_sys1(
    input: &Expr,
    eqs: &[Expr],
    side_ineqs: &[Expr],
    var: &SymbolId,
) -> Option<Solution> {
    let prob_per = compute_period(input, var)?;
    let raw = solve_periodic_eq(&eqs[0], var)?;
    let dedup = filter_and_dedup(&eqs[0], var, &prob_per, raw)?;
    let m_f64 = period_f64(&prob_per)?;
    if m_f64 <= 1e-9 || m_f64 > 200.0 {
        return None;
    }
    let dom = intrinsic_domain(input);
    let mut kept = Vec::new();
    for f in dedup {
        let pf = period_f64(&f.period)?;
        let reps = (m_f64 / pf).round() as i64;
        if !(1..=48).contains(&reps) {
            return None;
        }
        let bf = eval_f64_const(&f.base)?;
        for r in 0..reps {
            let pt_e = if r == 0 {
                f.base.clone()
            } else {
                canon(&Expr::add(vec![
                    f.base.clone(),
                    Expr::mul(vec![Expr::int(r), period_expr(&f.period)]),
                ]))
                .ok()?
            };
            let pt_f = (bf + r as f64 * pf).rem_euclid(m_f64);
            if guards_hold_f64(&dom.constraints, var, pt_f)
                && all_rels_hold(eqs, side_ineqs, var, pt_f)
            {
                kept.push(Family {
                    base: pt_e,
                    period: prob_per.clone(),
                });
            }
        }
    }
    let final_fams = filter_and_dedup(&eqs[0], var, &prob_per, kept)?;
    Some(build_periodic_sol(
        input,
        var,
        &final_fams,
        "trig_eq_basic",
        Confidence::Numeric,
    ))
}

fn all_rels_hold(eqs: &[Expr], ineqs: &[Expr], var: &SymbolId, x: f64) -> bool {
    for eq in eqs {
        let Expr::Rel(RelOp::Eq, l, r) = eq else {
            return false;
        };
        let (Some(lv), Some(rv)) = (eval_f64_var(l, var, x), eval_f64_var(r, var, x)) else {
            return false;
        };
        if (lv - rv).abs() > EVAL_TOL * (1.0 + lv.abs().max(rv.abs())) {
            return false;
        }
    }
    for ineq in ineqs {
        let Expr::Rel(op, l, r) = ineq else {
            return false;
        };
        let (Some(lv), Some(rv)) = (eval_f64_var(l, var, x), eval_f64_var(r, var, x)) else {
            return false;
        };
        let tol = if matches!(op, RelOp::Lt | RelOp::Gt | RelOp::Neq) {
            POLE_TOL
        } else {
            EVAL_TOL
        };
        if !holds_f64(*op, lv, rv, tol) {
            return false;
        }
    }
    true
}
