//! 1-variable periodic trigonometric inequality solver (cell decomposition over
//! both `Pi` and `Rat` periods) and dispatch to bounded/const-folded inequality routes.

#![forbid(unsafe_code)]

use std::collections::BTreeSet;

use crate::ast::{
    Answer, Confidence, Constraint, Expr, FuncKind, PeriodicInterval, RelOp, Solution, SymbolId,
};
use crate::canon::canon;

use super::common::{
    EVAL_TOL, Family, POLE_TOL, PeriodUnit, compute_period, diff_expr, eval_const_rat,
    fold_trig_consts, fresh_param, has_var_trig, map_expr, period_expr, period_f64, pi_multiple,
};
use super::eval::{
    build_no_sol, build_periodic_ineq_sol, eval_f64_const, eval_f64_var, guards_hold_f64,
    holds_f64, intrinsic_domain,
};
use super::finite::{FiniteBox, enumerate_fams_in_box, extract_finite_box};
use super::ineq_box::{solve_finite_box_ineq, try_const_folded_alg_ineq};
use super::poly::solve_periodic_eq;

/// Solves a 1-variable trigonometric inequality over `R`.
pub(super) fn try_solve_ineq(input: &Expr, var: &SymbolId) -> Option<Solution> {
    let Expr::Rel(op @ (RelOp::Lt | RelOp::Le | RelOp::Gt | RelOp::Ge), left, right) = input else {
        return None;
    };
    let (fl, fr) = (fold_trig_consts(left), fold_trig_consts(right));
    if !has_var_trig(&fl, var) && !has_var_trig(&fr, var) {
        return try_const_folded_alg_ineq(input, *op, &fl, &fr, var);
    }
    if let Some(per) = compute_period(&diff_expr(&fl, &fr), var) {
        return solve_periodic_cells(input, *op, &fl, &fr, var, &per);
    }
    let fbox = extract_finite_box(input, var)?;
    solve_finite_box_ineq(input, *op, &fl, &fr, var, &fbox)
}

fn solve_periodic_cells(
    input: &Expr,
    op: RelOp,
    fl: &Expr,
    fr: &Expr,
    var: &SymbolId,
    prob_per: &PeriodUnit,
) -> Option<Solution> {
    let dom = intrinsic_domain(input);
    let fams = collect_periodic_crit_fams(input, fl, fr, var, &dom.constraints)?;
    let m_f64 = period_f64(prob_per)?;
    if m_f64 <= 1e-9 || m_f64 > 200.0 {
        return None;
    }
    let pts = enumerate_period_crits(&fams, prob_per, m_f64)?;
    let param = fresh_param("k", input);
    let per_e = canon(&period_expr(prob_per)).ok()?;
    let intervals = build_periodic_intervals(
        op,
        fl,
        fr,
        var,
        &dom.constraints,
        &pts,
        &per_e,
        m_f64,
        &param,
    )?;
    if intervals.is_empty() {
        return Some(build_no_sol(
            input,
            var,
            "trig_bounded_contradiction",
            Confidence::Numeric,
        ));
    }
    Some(build_periodic_ineq_sol(
        input,
        var,
        intervals,
        "trig_v43_periodic_cells",
        Confidence::Numeric,
    ))
}

fn collect_periodic_crit_fams(
    input: &Expr,
    fl: &Expr,
    fr: &Expr,
    var: &SymbolId,
    guards: &BTreeSet<Constraint>,
) -> Option<Vec<Family>> {
    let mut fams = solve_boundary_eq(fl, fr, var)?;
    for g in guards {
        let g_expr = match g {
            Constraint::NonZero(e) | Constraint::NonNegative(e) | Constraint::Positive(e) => e,
            _ => continue,
        };
        if let Some(gf) =
            solve_periodic_eq(&Expr::rel(RelOp::Eq, g_expr.clone(), Expr::int(0)), var)
        {
            fams.extend(gf);
        }
    }
    for abs_in in collect_abs_args(input, var) {
        if let Some(af) = solve_periodic_eq(&Expr::rel(RelOp::Eq, abs_in, Expr::int(0)), var) {
            fams.extend(af);
        }
    }
    Some(fams)
}

pub(super) fn solve_boundary_eq(fl: &Expr, fr: &Expr, var: &SymbolId) -> Option<Vec<Family>> {
    let eq = Expr::rel(RelOp::Eq, fl.clone(), fr.clone());
    if let Some(fams) = solve_periodic_eq(&eq, var) {
        return Some(fams);
    }
    if let (Expr::Func(FuncKind::Log, la), other) = (fl, fr)
        && la.len() == 2
        && !other.free_symbols().contains(var)
    {
        let rhs = canon(&Expr::pow(la[1].clone(), other.clone())).ok()?;
        return solve_periodic_eq(&Expr::rel(RelOp::Eq, la[0].clone(), rhs), var);
    }
    let sol = super::guarded::try_solve_guarded(&eq, var)?;
    match sol.answer {
        Answer::PeriodicSet { families, .. } => families
            .into_iter()
            .map(|pf| {
                Some(Family {
                    base: pf.base,
                    period: parse_period_unit(&pf.period)?,
                })
            })
            .collect(),
        Answer::NoSolution { .. } => Some(Vec::new()),
        _ => None,
    }
}

fn parse_period_unit(e: &Expr) -> Option<PeriodUnit> {
    if let Some(r) = pi_multiple(e)
        && r.is_positive()
    {
        return Some(PeriodUnit::Pi(r));
    }
    let r = eval_const_rat(e)?;
    r.is_positive().then_some(PeriodUnit::Rat(r))
}

fn collect_abs_args(expr: &Expr, var: &SymbolId) -> Vec<Expr> {
    let mut out = Vec::new();
    let _ = map_expr(expr, &mut |e| {
        if let Expr::Func(FuncKind::Abs, a) = e
            && a.len() == 1
            && a[0].free_symbols().contains(var)
            && !out.contains(&a[0])
        {
            out.push(a[0].clone());
        }
        None
    });
    out
}

fn enumerate_period_crits(
    fams: &[Family],
    prob_per: &PeriodUnit,
    m_f64: f64,
) -> Option<Vec<(f64, Expr)>> {
    let box_0_m = FiniteBox {
        lo: 0.0,
        hi: m_f64,
        lo_expr: Expr::int(0),
        hi_expr: period_expr(prob_per),
        lo_closed: true,
        hi_closed: false,
    };
    let mut pts: Vec<(f64, Expr)> = enumerate_fams_in_box(fams, &box_0_m)?
        .into_iter()
        .filter_map(|e| {
            let v = eval_f64_const(&e)?.rem_euclid(m_f64);
            Some((if (m_f64 - v).abs() < 1e-7 { 0.0 } else { v }, e))
        })
        .collect();
    pts.sort_by(|a, b| a.0.total_cmp(&b.0));
    dedup_pts(&mut pts);
    Some(pts)
}

#[allow(clippy::too_many_arguments)]
fn build_periodic_intervals(
    op: RelOp,
    fl: &Expr,
    fr: &Expr,
    var: &SymbolId,
    guards: &BTreeSet<Constraint>,
    pts: &[(f64, Expr)],
    per_e: &Expr,
    m_f64: f64,
    param: &SymbolId,
) -> Option<Vec<PeriodicInterval>> {
    if pts.is_empty() {
        return Some(full_or_empty_periodic(
            op, fl, fr, var, guards, per_e, m_f64, param,
        ));
    }
    let mut out: Vec<PeriodicInterval> = Vec::new();
    for i in 0..pts.len() {
        let (lv, le) = &pts[i];
        let (rv, re) = if i + 1 < pts.len() {
            (pts[i + 1].0, pts[i + 1].1.clone())
        } else {
            (
                pts[0].0 + m_f64,
                canon(&Expr::add(vec![pts[0].1.clone(), per_e.clone()])).ok()?,
            )
        };
        let l_ok = eval_ineq_pt(op, fl, fr, var, guards, *lv);
        if eval_ineq_pt(op, fl, fr, var, guards, 0.5 * (lv + rv)) {
            let r_ok = eval_ineq_pt(op, fl, fr, var, guards, rv);
            out.push(mk_per_iv(le.clone(), re, l_ok, r_ok, per_e, param));
        } else if l_ok && !out.iter().any(|iv| iv.upper == *le && iv.upper_closed) {
            out.push(mk_per_iv(le.clone(), le.clone(), true, true, per_e, param));
        }
    }
    Some(coalesce_periodic_intervals(out))
}

#[allow(clippy::too_many_arguments)]
fn full_or_empty_periodic(
    op: RelOp,
    fl: &Expr,
    fr: &Expr,
    var: &SymbolId,
    guards: &BTreeSet<Constraint>,
    per_e: &Expr,
    m_f64: f64,
    param: &SymbolId,
) -> Vec<PeriodicInterval> {
    if eval_ineq_pt(op, fl, fr, var, guards, 0.37 * m_f64) {
        vec![mk_per_iv(
            Expr::int(0),
            per_e.clone(),
            true,
            false,
            per_e,
            param,
        )]
    } else {
        Vec::new()
    }
}

fn mk_per_iv(
    lower: Expr,
    upper: Expr,
    lower_closed: bool,
    upper_closed: bool,
    period: &Expr,
    param: &SymbolId,
) -> PeriodicInterval {
    PeriodicInterval {
        lower,
        upper,
        lower_closed,
        upper_closed,
        period: period.clone(),
        param: param.clone(),
    }
}

fn coalesce_periodic_intervals(ivs: Vec<PeriodicInterval>) -> Vec<PeriodicInterval> {
    let mut out: Vec<PeriodicInterval> = Vec::new();
    for iv in ivs {
        if let Some(prev) = out.last_mut()
            && prev.upper == iv.lower
            && (prev.upper_closed || iv.lower_closed)
        {
            prev.upper = iv.upper;
            prev.upper_closed = iv.upper_closed;
        } else {
            out.push(iv);
        }
    }
    out
}

pub(super) fn eval_ineq_pt(
    op: RelOp,
    fl: &Expr,
    fr: &Expr,
    var: &SymbolId,
    guards: &BTreeSet<Constraint>,
    x: f64,
) -> bool {
    if !guards_hold_f64(guards, var, x) {
        return false;
    }
    let (Some(lv), Some(rv)) = (eval_f64_var(fl, var, x), eval_f64_var(fr, var, x)) else {
        return false;
    };
    let tol = if matches!(op, RelOp::Lt | RelOp::Gt) {
        POLE_TOL
    } else {
        EVAL_TOL
    };
    holds_f64(op, lv, rv, tol)
}

pub(super) fn dedup_pts(pts: &mut Vec<(f64, Expr)>) {
    let mut out: Vec<(f64, Expr)> = Vec::new();
    for p in pts.drain(..) {
        if !out.iter().any(|(v, _)| (v - p.0).abs() < 1e-6) {
            out.push(p);
        }
    }
    *pts = out;
}
