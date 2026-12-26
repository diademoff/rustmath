//! Periodic unit-circle cell decomposition (Routes 2B & 4).

#![forbid(unsafe_code)]

use std::collections::BTreeSet;

use crate::ast::{
    Constraint, Expr, FuncKind, MethodId, PeriodicInterval, RelOp, Report, Solution, SymbolId,
    Unsupported,
};
use crate::canon::canon;

use super::cell_eq::solve_crit_eq;
use super::eval_num::{eval_f64, flatten_add, has_var_inv_trig, has_var_trig, holds_f64};
use super::ext::{
    PeriodKind, build_periodic_answer, compute_period, diff_expr, finalize_direct, fresh_param,
    intrinsic_domain, period_expr, period_f64,
};

pub(super) const PT_TOL: f64 = 1e-9;

/// Routes 2B & 4: unit-circle periodic cell decomposition on `[0, T)`.
pub(super) fn try_periodic_cells(
    input: &Expr,
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Result<Option<(Solution, Report)>, Unsupported> {
    let Some(p_ivs) = solve_periodic_raw(input, op, left, right, var) else {
        return Ok(None);
    };
    let ans = build_periodic_answer(var, p_ivs);
    Ok(finalize_direct(
        input,
        var,
        ans,
        "trig_v43_periodic_cells",
        MethodId::TrigInequality,
    ))
}

/// Core periodic cell solver returning `Vec<PeriodicInterval>` on `[0, T)`.
pub(super) fn solve_periodic_raw(
    input: &Expr,
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Option<Vec<PeriodicInterval>> {
    if !has_var_trig(input, var) || has_var_inv_trig(input, var) {
        return None;
    }
    let period = compute_period(input, var)?;
    let t_val = period_f64(&period)?;
    if t_val <= 1e-9 || t_val > 100.0 {
        return None;
    }
    let dom = intrinsic_domain(input);
    let crit_eqs = collect_crit_equations(left, right, &dom.constraints);
    let mut pts = Vec::new();
    for eq in &crit_eqs {
        pts.extend(solve_crit_eq(eq, var, &period, 0));
    }
    let crits = dedup_and_sort_crits(pts, t_val);
    if crits.is_empty() {
        let ok = point_holds(op, left, right, &dom.constraints, var, 0.37 * t_val)?;
        if !ok {
            return Some(Vec::new());
        }
        return Some(vec![PeriodicInterval {
            lower: Expr::int(0),
            upper: period_expr(&period),
            lower_closed: true,
            upper_closed: true,
            period: period_expr(&period),
            param: fresh_param("k", input),
        }]);
    }
    build_cells_from_crits(
        input,
        op,
        left,
        right,
        &dom.constraints,
        var,
        &period,
        t_val,
        &crits,
    )
}

fn collect_crit_equations(left: &Expr, right: &Expr, guards: &BTreeSet<Constraint>) -> Vec<Expr> {
    let mut eqs = Vec::new();
    for g in guards {
        let e = match g {
            Constraint::NonZero(e)
            | Constraint::NonNegative(e)
            | Constraint::Positive(e)
            | Constraint::Negative(e)
            | Constraint::Zero(e) => e,
        };
        eqs.push(Expr::rel(RelOp::Eq, e.clone(), Expr::int(0)));
    }
    collect_abs_crit_eqs(left, &mut eqs);
    collect_abs_crit_eqs(right, &mut eqs);
    if let Some(log_eq) =
        lift_varbase_log_eq(left, right).or_else(|| lift_varbase_log_eq(right, left))
    {
        eqs.push(log_eq);
    } else if let Some(sq_eq) = log_perfect_square_eq(left, right) {
        eqs.push(sq_eq);
    } else {
        eqs.push(Expr::rel(RelOp::Eq, left.clone(), right.clone()));
    }
    eqs
}

fn collect_abs_crit_eqs(e: &Expr, out: &mut Vec<Expr>) {
    match e {
        Expr::Func(FuncKind::Abs, a) if a.len() == 1 => {
            out.push(Expr::rel(RelOp::Eq, a[0].clone(), Expr::int(0)));
            collect_abs_crit_eqs(&a[0], out);
        }
        Expr::Add(xs) | Expr::Mul(xs) | Expr::Func(_, xs) => {
            xs.iter().for_each(|x| collect_abs_crit_eqs(x, out));
        }
        Expr::Pow(b, p) => {
            collect_abs_crit_eqs(b, out);
            collect_abs_crit_eqs(p, out);
        }
        _ => {}
    }
}

/// For `log(A, B) op c`, extracts boundary `A = B^c` (integer `c` in `0..=3`).
fn lift_varbase_log_eq(log_side: &Expr, const_side: &Expr) -> Option<Expr> {
    let Expr::Func(FuncKind::Log, a) = log_side else {
        return None;
    };
    let [arg, base] = a.as_slice() else {
        return None;
    };
    let r = crate::canon::eval::as_rat(&canon(const_side).ok()?)?;
    let n = r.is_integer().then(|| r.numer().to_i64()).flatten()?;
    if !(0..=3).contains(&n) {
        return None;
    }
    let rhs = match n {
        0 => Expr::int(1),
        1 => base.clone(),
        _ => Expr::pow(base.clone(), Expr::int(n)),
    };
    Some(Expr::rel(RelOp::Eq, arg.clone(), rhs))
}

/// Recognizes `2*L1*L2 - L2^2 op L1^2` (equiv to `(L1 - L2)^2 op' 0`) -> `arg1 = arg2`.
fn log_perfect_square_eq(left: &Expr, right: &Expr) -> Option<Expr> {
    let diff = diff_expr(left, right);
    let mut terms = Vec::new();
    flatten_add(&diff, &mut terms);
    if terms.len() != 3 {
        return None;
    }
    let mut logs = Vec::new();
    for t in terms {
        collect_log_calls(t, &mut logs);
    }
    let mut uniq: Vec<(Expr, Expr)> = Vec::new();
    for pair in logs {
        if !uniq.contains(&pair) {
            uniq.push(pair);
        }
    }
    if uniq.len() != 2 || uniq[0].1 != uniq[1].1 {
        return None;
    }
    Some(Expr::rel(RelOp::Eq, uniq[0].0.clone(), uniq[1].0.clone()))
}

fn collect_log_calls(e: &Expr, out: &mut Vec<(Expr, Expr)>) {
    match e {
        Expr::Func(FuncKind::Log, a) if a.len() == 2 => out.push((a[0].clone(), a[1].clone())),
        Expr::Add(xs) | Expr::Mul(xs) | Expr::Func(_, xs) => {
            xs.iter().for_each(|x| collect_log_calls(x, out));
        }
        Expr::Pow(b, p) => {
            collect_log_calls(b, out);
            collect_log_calls(p, out);
        }
        _ => {}
    }
}

fn dedup_and_sort_crits(mut pts: Vec<(Expr, f64)>, t_val: f64) -> Vec<(Expr, f64)> {
    pts.retain(|(_, v)| v.is_finite() && *v >= -PT_TOL && *v < t_val + PT_TOL);
    for (_, v) in &mut pts {
        if *v < 0.0 || (*v - t_val).abs() < PT_TOL {
            *v = 0.0;
        }
    }
    pts.sort_by(|a, b| {
        a.1.total_cmp(&b.1)
            .then_with(|| a.0.node_count().cmp(&b.0.node_count()))
    });
    let mut out: Vec<(Expr, f64)> = Vec::new();
    for (e, v) in pts {
        if let Some(last) = out.last_mut()
            && (last.1 - v).abs() < 1e-6
        {
            if e.node_count() < last.0.node_count() {
                *last = (e, v);
            }
            continue;
        }
        out.push((e, v));
    }
    out
}

#[allow(clippy::too_many_arguments)]
fn build_cells_from_crits(
    input: &Expr,
    op: RelOp,
    left: &Expr,
    right: &Expr,
    guards: &BTreeSet<Constraint>,
    var: &SymbolId,
    period: &PeriodKind,
    t_val: f64,
    crits: &[(Expr, f64)],
) -> Option<Vec<PeriodicInterval>> {
    let m = crits.len();
    let per_e = period_expr(period);
    let mut pt_ok = Vec::with_capacity(m);
    let mut cell_ok = Vec::with_capacity(m);
    for i in 0..m {
        pt_ok.push(point_holds(op, left, right, guards, var, crits[i].1)?);
        let lo = crits[i].1;
        let hi = if i + 1 < m {
            crits[i + 1].1
        } else {
            crits[0].1 + t_val
        };
        let ok = point_holds(op, left, right, guards, var, 0.5 * (lo + hi))?;
        let q1 = point_holds(op, left, right, guards, var, 0.25 * (3.0 * lo + hi))?;
        let q3 = point_holds(op, left, right, guards, var, 0.25 * (lo + 3.0 * hi))?;
        if q1 != ok || q3 != ok {
            return None;
        }
        cell_ok.push(ok);
    }
    let param = fresh_param("k", input);
    if cell_ok.iter().all(|&b| b) && pt_ok.iter().all(|&b| b) {
        return Some(vec![PeriodicInterval {
            lower: Expr::int(0),
            upper: per_e.clone(),
            lower_closed: true,
            upper_closed: true,
            period: per_e,
            param,
        }]);
    }
    if cell_ok.iter().all(|&b| !b) && pt_ok.iter().all(|&b| !b) {
        return Some(Vec::new());
    }
    assemble_periodic_intervals(crits, &pt_ok, &cell_ok, &per_e, &param)
}

fn assemble_periodic_intervals(
    crits: &[(Expr, f64)],
    pt_ok: &[bool],
    cell_ok: &[bool],
    per_e: &Expr,
    param: &SymbolId,
) -> Option<Vec<PeriodicInterval>> {
    let m = crits.len();
    let start = (0..m)
        .find(|&i| !cell_ok[(i + m - 1) % m] || !pt_ok[i])
        .unwrap_or(0);
    let mut out = Vec::new();
    let mut off = 0usize;
    while off < m {
        let i = (start + off) % m;
        if !cell_ok[i] {
            if pt_ok[i] && !cell_ok[(i + m - 1) % m] {
                out.push(make_per_iv(
                    crits[i].0.clone(),
                    crits[i].0.clone(),
                    true,
                    true,
                    per_e,
                    param,
                ));
            }
            off += 1;
            continue;
        }
        let span = run_span(m, start, off, pt_ok, cell_ok);
        let hi_idx = (start + off + span) % m;
        let hi_expr = if hi_idx <= i {
            canon(&Expr::add(vec![crits[hi_idx].0.clone(), per_e.clone()])).ok()?
        } else {
            crits[hi_idx].0.clone()
        };
        out.push(make_per_iv(
            crits[i].0.clone(),
            hi_expr,
            pt_ok[i],
            pt_ok[hi_idx],
            per_e,
            param,
        ));
        off += span;
    }
    Some(out)
}

fn run_span(m: usize, start: usize, off: usize, pt_ok: &[bool], cell_ok: &[bool]) -> usize {
    let mut span = 1usize;
    while off + span < m {
        let next = (start + off + span) % m;
        if pt_ok[next] && cell_ok[next] {
            span += 1;
        } else {
            break;
        }
    }
    span
}

fn make_per_iv(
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

fn point_holds(
    op: RelOp,
    left: &Expr,
    right: &Expr,
    guards: &BTreeSet<Constraint>,
    var: &SymbolId,
    x: f64,
) -> Option<bool> {
    for g in guards {
        let ok = match g {
            Constraint::NonZero(e) => eval_f64(e, var, x).is_some_and(|v| v.abs() > 1e-10),
            Constraint::NonNegative(e) => eval_f64(e, var, x).is_some_and(|v| v >= -1e-10),
            Constraint::Positive(e) => eval_f64(e, var, x).is_some_and(|v| v > 1e-10),
            Constraint::Negative(e) => eval_f64(e, var, x).is_some_and(|v| v < -1e-10),
            Constraint::Zero(e) => eval_f64(e, var, x).is_some_and(|v| v.abs() <= 1e-10),
        };
        if !ok {
            return Some(false);
        }
    }
    let (Some(lv), Some(rv)) = (eval_f64(left, var, x), eval_f64(right, var, x)) else {
        return Some(false);
    };
    Some(holds_f64(op, lv, rv, PT_TOL))
}
