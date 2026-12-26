//! Constant-trig folded algebraic inequalities and finite-domain mixed
//! trigonometric inequalities returning `Answer::IntervalSet`.

#![forbid(unsafe_code)]

use std::collections::BTreeSet;

use crate::ast::{
    Answer, Bound, Confidence, Constraint, Endpoint, Expr, FuncKind, Interval, RelOp, Solution,
    SymbolId,
};
use crate::canon::canon;

use super::common::{diff_expr, has_trig_or_inv};
use super::eval::{build_interval_sol, build_no_sol, eval_f64_const, intrinsic_domain};
use super::finite::{FiniteBox, enumerate_fams_in_box, try_solve_finite_eq};
use super::ineq::{dedup_pts, eval_ineq_pt, solve_boundary_eq};
use super::ms_poly::solve_ms_poly;
use super::poly::solve_periodic_eq;
use super::poly_tan::{clear_neg_pow_in, extract_var_ms_poly};

pub(super) fn try_const_folded_alg_ineq(
    input: &Expr,
    op: RelOp,
    fl: &Expr,
    fr: &Expr,
    var: &SymbolId,
) -> Option<Solution> {
    if !has_trig_or_inv(input) {
        return None;
    }
    let diff = diff_expr(fl, fr);
    if has_trig_or_inv(&diff) {
        return None;
    }
    let dom = intrinsic_domain(input);
    let mut crit: Vec<(f64, Expr)> = Vec::new();
    if collect_alg_roots(&diff, var, &mut crit).is_none() {
        let log_diff = extract_log_const_diff(fl, fr, var)?;
        collect_alg_roots(&log_diff, var, &mut crit)?;
    }
    for g in &dom.constraints {
        if let Constraint::NonZero(e) | Constraint::NonNegative(e) | Constraint::Positive(e) = g {
            let _ = collect_alg_roots(e, var, &mut crit);
        }
    }
    crit.sort_by(|a, b| a.0.total_cmp(&b.0));
    dedup_pts(&mut crit);
    let intervals = build_real_line_intervals(op, fl, fr, var, &dom.constraints, &crit)?;
    Some(build_interval_sol(
        input,
        var,
        intervals,
        "trig_v43_periodic_cells",
        Confidence::Proved,
    ))
}

fn extract_log_const_diff(fl: &Expr, fr: &Expr, var: &SymbolId) -> Option<Expr> {
    let (arg, base, rhs) = match (fl, fr) {
        (Expr::Func(FuncKind::Log, a), c) if a.len() == 2 && !c.free_symbols().contains(var) => {
            (&a[0], &a[1], c)
        }
        (c, Expr::Func(FuncKind::Log, a)) if a.len() == 2 && !c.free_symbols().contains(var) => {
            (&a[0], &a[1], c)
        }
        _ => return None,
    };
    if base.free_symbols().contains(var) {
        return None;
    }
    let bp = canon(&Expr::pow(base.clone(), rhs.clone())).ok()?;
    Some(diff_expr(arg, &bp))
}

fn collect_alg_roots(expr: &Expr, var: &SymbolId, out: &mut Vec<(f64, Expr)>) -> Option<()> {
    let poly = extract_var_ms_poly(&clear_neg_pow_in(expr, var)?, var)?;
    for r in solve_ms_poly(&poly)? {
        if let Some(v) = eval_f64_const(&r) {
            out.push((v, r));
        }
    }
    Some(())
}

pub(super) fn solve_finite_box_ineq(
    input: &Expr,
    op: RelOp,
    fl: &Expr,
    fr: &Expr,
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
    let dom = intrinsic_domain(input);
    let mut crit = collect_box_crits(fl, fr, var, fbox, &dom.constraints)?;
    crit.retain(|(v, _)| *v >= fbox.lo - 1e-7 && *v <= fbox.hi + 1e-7);
    crit.sort_by(|a, b| a.0.total_cmp(&b.0));
    dedup_pts(&mut crit);
    let intervals = build_boxed_intervals(op, fl, fr, var, &dom.constraints, &crit)?;
    Some(build_interval_sol(
        input,
        var,
        intervals,
        "trig_v43_bounded_mixed",
        Confidence::Numeric,
    ))
}

fn collect_box_crits(
    fl: &Expr,
    fr: &Expr,
    var: &SymbolId,
    fbox: &FiniteBox,
    guards: &BTreeSet<Constraint>,
) -> Option<Vec<(f64, Expr)>> {
    let mut crit = vec![
        (fbox.lo, fbox.lo_expr.clone()),
        (fbox.hi, fbox.hi_expr.clone()),
    ];
    let eq = Expr::rel(RelOp::Eq, fl.clone(), fr.clone());
    if let Some(sol) = try_solve_finite_eq(&eq, var)
        && let Answer::RootSet { roots, .. } = sol.answer
    {
        for r in roots {
            if let Some(v) = eval_f64_const(&r.expr) {
                crit.push((v, r.expr));
            }
        }
    } else {
        let fams = solve_boundary_eq(fl, fr, var)?;
        for r in enumerate_fams_in_box(&fams, fbox)? {
            if let Some(v) = eval_f64_const(&r) {
                crit.push((v, r));
            }
        }
    }
    for g in guards {
        let ge = match g {
            Constraint::NonZero(e) | Constraint::NonNegative(e) | Constraint::Positive(e) => e,
            _ => continue,
        };
        if let Some(gf) = solve_periodic_eq(&Expr::rel(RelOp::Eq, ge.clone(), Expr::int(0)), var)
            && let Some(rs) = enumerate_fams_in_box(&gf, fbox)
        {
            for r in rs {
                if let Some(v) = eval_f64_const(&r) {
                    crit.push((v, r));
                }
            }
        } else {
            let _ = collect_alg_roots(ge, var, &mut crit);
        }
    }
    Some(crit)
}

fn build_boxed_intervals(
    op: RelOp,
    fl: &Expr,
    fr: &Expr,
    var: &SymbolId,
    guards: &BTreeSet<Constraint>,
    crit: &[(f64, Expr)],
) -> Option<Vec<Interval>> {
    let mut out = Vec::new();
    for i in 0..crit.len() {
        let (lv, le) = &crit[i];
        let l_ok = eval_ineq_pt(op, fl, fr, var, guards, *lv);
        if i + 1 < crit.len() {
            let (rv, re) = &crit[i + 1];
            if eval_ineq_pt(op, fl, fr, var, guards, 0.5 * (lv + rv)) {
                let r_ok = eval_ineq_pt(op, fl, fr, var, guards, *rv);
                let lb = if l_ok {
                    Bound::closed(le.clone())
                } else {
                    Bound::open(le.clone())
                };
                let rb = if r_ok {
                    Bound::closed(re.clone())
                } else {
                    Bound::open(re.clone())
                };
                out.push(Interval::new(lb, rb).ok()?);
                continue;
            }
        }
        if l_ok
            && !out.last().is_some_and(|p: &Interval| {
                p.upper().is_inclusive()
                    && matches!(p.upper().endpoint(), Endpoint::Finite(e) if e == le)
            })
        {
            out.push(Interval::point(le.clone()));
        }
    }
    Some(coalesce_intervals(out))
}

fn build_real_line_intervals(
    op: RelOp,
    fl: &Expr,
    fr: &Expr,
    var: &SymbolId,
    guards: &BTreeSet<Constraint>,
    crit: &[(f64, Expr)],
) -> Option<Vec<Interval>> {
    if crit.is_empty() {
        return Some(if eval_ineq_pt(op, fl, fr, var, guards, 0.37) {
            vec![Interval::all_reals()]
        } else {
            Vec::new()
        });
    }
    let mut out = Vec::new();
    if eval_ineq_pt(op, fl, fr, var, guards, crit[0].0 - 1.0) {
        let r_ok = eval_ineq_pt(op, fl, fr, var, guards, crit[0].0);
        let rb = if r_ok {
            Bound::closed(crit[0].1.clone())
        } else {
            Bound::open(crit[0].1.clone())
        };
        out.push(Interval::new(Bound::neg_inf(), rb).ok()?);
    }
    out.extend(build_boxed_intervals(op, fl, fr, var, guards, crit)?);
    let last = crit.last()?;
    if eval_ineq_pt(op, fl, fr, var, guards, last.0 + 1.0) {
        let l_ok = eval_ineq_pt(op, fl, fr, var, guards, last.0);
        let lb = if l_ok {
            Bound::closed(last.1.clone())
        } else {
            Bound::open(last.1.clone())
        };
        out.push(Interval::new(lb, Bound::pos_inf()).ok()?);
    }
    Some(coalesce_intervals(out))
}

fn coalesce_intervals(ivs: Vec<Interval>) -> Vec<Interval> {
    let mut out: Vec<Interval> = Vec::new();
    for iv in ivs {
        if let Some(prev) = out.last_mut()
            && prev.upper().endpoint() == iv.lower().endpoint()
            && (prev.upper().is_inclusive() || iv.lower().is_inclusive())
            && let Ok(merged) = Interval::new(prev.lower().clone(), iv.upper().clone())
        {
            *prev = merged;
        } else {
            out.push(iv);
        }
    }
    out
}
