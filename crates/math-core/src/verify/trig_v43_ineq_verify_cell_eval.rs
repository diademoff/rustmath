//! Layer B period extraction, pole collection, and numeric evaluation helpers
//! (`Confidence::Numeric` path only).

#![forbid(unsafe_code)]

use core::cmp::Ordering;
use std::collections::BTreeSet;

use crate::ast::{BaseSet, Constraint, Expr, FuncKind, RelOp, SymbolId};
use crate::num::Rat;

use super::super::{domain_check, domain_check_const, numeric_eval};
use super::eval_util::{
    PeriodKind, cmp_const_real, holds_ord, is_circ, lcm_period, linear_angle, simplify_const,
};

const NUM_TOL: f64 = 1e-7;
const GUARD_TOL: f64 = 1e-10;

/// Pure TCB period extraction from all circular trig occurrences of `var`.
pub(super) fn compute_period(expr: &Expr, var: &SymbolId) -> Option<PeriodKind> {
    if !expr.free_symbols().contains(var) {
        return None;
    }
    match expr {
        Expr::Func(k, a) if a.len() == 1 && is_circ(*k) => {
            let lin = linear_angle(&a[0], var)?;
            let unit = if matches!(k, FuncKind::Tan | FuncKind::Cot) {
                Rat::one()
            } else {
                Rat::from_i64(2)
            };
            Some(match lin.slope {
                PeriodKind::Rat(s) => PeriodKind::Pi(unit.checked_div(&s.abs()).ok()?),
                PeriodKind::Pi(s) => PeriodKind::Rat(unit.checked_div(&s.abs()).ok()?),
            })
        }
        Expr::Add(xs) | Expr::Mul(xs) | Expr::Func(_, xs) => fold_periods(xs.iter(), var),
        Expr::Pow(a, b) | Expr::Rel(_, a, b) => fold_periods([a.as_ref(), b.as_ref()], var),
        _ => None,
    }
}

fn fold_periods<'a>(
    items: impl IntoIterator<Item = &'a Expr>,
    var: &SymbolId,
) -> Option<PeriodKind> {
    items
        .into_iter()
        .filter(|e| e.free_symbols().contains(var))
        .try_fold(None, |acc, e| {
            let p = compute_period(e, var)?;
            Some(Some(match acc {
                None => p,
                Some(prev) => lcm_period(&prev, &p)?,
            }))
        })?
}

pub(super) fn collect_trig_poles(e: &Expr, var: &SymbolId, m_f64: f64, out: &mut Vec<f64>) {
    if let Expr::Func(k, a) = e
        && a.len() == 1
        && matches!(
            k,
            FuncKind::Tan | FuncKind::Sec | FuncKind::Cot | FuncKind::Csc
        )
        && let Some(lin) = linear_angle(&a[0], var)
        && let (Some(sv), Some(shv)) = (
            period_f64(&lin.slope),
            numeric_eval::numeric_value(&lin.shift),
        )
    {
        let pi = core::f64::consts::PI;
        let base = if matches!(k, FuncKind::Tan | FuncKind::Sec) {
            0.5 * pi
        } else {
            0.0
        };
        let step = pi / sv.abs();
        let x0 = (base - shv) / sv;
        let n = ((m_f64 / step).ceil() as i64).min(48);
        for j in 0..=n {
            out.push((x0 + (j as f64) * step).rem_euclid(m_f64));
        }
    }
    match e {
        Expr::Add(xs) | Expr::Mul(xs) | Expr::Func(_, xs) => {
            xs.iter()
                .for_each(|x| collect_trig_poles(x, var, m_f64, out));
        }
        Expr::Pow(a, b) | Expr::Rel(_, a, b) => {
            collect_trig_poles(a, var, m_f64, out);
            collect_trig_poles(b, var, m_f64, out);
        }
        _ => {}
    }
}

pub(super) fn sort_dedup_f64(vals: &mut Vec<f64>, m_f64: f64) {
    for v in vals.iter_mut() {
        *v = v.rem_euclid(m_f64);
        if (m_f64 - *v).abs() < 1e-6 {
            *v = 0.0;
        }
    }
    vals.sort_by(f64::total_cmp);
    let mut uniq: Vec<f64> = Vec::with_capacity(vals.len());
    for v in vals.drain(..) {
        if uniq.last().is_none_or(|p| (p - v).abs() > 1e-6) {
            uniq.push(v);
        }
    }
    *vals = uniq;
}

pub(super) fn period_f64(p: &PeriodKind) -> Option<f64> {
    match p {
        PeriodKind::Pi(r) => numeric_eval::rat_to_f64_opt(r).map(|v| v * core::f64::consts::PI),
        PeriodKind::Rat(r) => numeric_eval::rat_to_f64_opt(r),
    }
}

pub(super) fn eval_rel_f64(
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
    x: f64,
    req: &BTreeSet<Constraint>,
) -> Option<bool> {
    for g in req {
        if !guard_holds_f64(g, var, x) {
            return Some(false);
        }
    }
    let (Some(lv), Some(rv)) = (
        numeric_eval::eval_at(left, var, x),
        numeric_eval::eval_at(right, var, x),
    ) else {
        return Some(false);
    };
    Some(match op {
        RelOp::Lt => lv < rv - NUM_TOL,
        RelOp::Le => lv <= rv + NUM_TOL,
        RelOp::Gt => lv > rv + NUM_TOL,
        RelOp::Ge => lv >= rv - NUM_TOL,
        RelOp::Eq => (lv - rv).abs() <= NUM_TOL,
        RelOp::Neq => (lv - rv).abs() > NUM_TOL,
    })
}

fn guard_holds_f64(g: &Constraint, var: &SymbolId, x: f64) -> bool {
    let v = numeric_eval::eval_at(constraint_expr(g), var, x);
    match g {
        Constraint::NonZero(_) => v.is_some_and(|w| w.abs() > GUARD_TOL),
        Constraint::NonNegative(_) => v.is_some_and(|w| w >= -GUARD_TOL),
        Constraint::Positive(_) => v.is_some_and(|w| w > GUARD_TOL),
        Constraint::Negative(_) => v.is_some_and(|w| w < -GUARD_TOL),
        Constraint::Zero(_) => v.is_some_and(|w| w.abs() <= GUARD_TOL),
    }
}

pub(super) fn eval_rel_at_expr(
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
    pt: &Expr,
    req: &BTreeSet<Constraint>,
) -> Option<bool> {
    let sl = simplify_const(&domain_check::substitute_expr(left, var, pt), 0);
    let sr = simplify_const(&domain_check::substitute_expr(right, var, pt), 0);
    if domain_check_const::reject_unsatisfiable_const(&sl, BaseSet::Real).is_err()
        || domain_check_const::reject_unsatisfiable_const(&sr, BaseSet::Real).is_err()
    {
        return Some(false);
    }
    for g in req {
        match eval_guard_exact(g, var, pt) {
            Some(false) => return Some(false),
            Some(true) => {}
            None => {
                let x = numeric_eval::numeric_value(pt)?;
                if !guard_holds_f64(g, var, x) {
                    return Some(false);
                }
            }
        }
    }
    if let Some(ord) = cmp_const_real(&sl, &sr) {
        return Some(holds_ord(op, ord));
    }
    let x = numeric_eval::numeric_value(pt)?;
    eval_rel_f64(op, left, right, var, x, req)
}

fn eval_guard_exact(g: &Constraint, var: &SymbolId, pt: &Expr) -> Option<bool> {
    let sub = simplify_const(
        &domain_check::substitute_expr(constraint_expr(g), var, pt),
        0,
    );
    let ord = cmp_const_real(&sub, &Expr::int(0))?;
    Some(match g {
        Constraint::NonZero(_) => ord != Ordering::Equal,
        Constraint::NonNegative(_) => ord != Ordering::Less,
        Constraint::Positive(_) => ord == Ordering::Greater,
        Constraint::Negative(_) => ord == Ordering::Less,
        Constraint::Zero(_) => ord == Ordering::Equal,
    })
}

pub(super) fn constraint_expr(g: &Constraint) -> &Expr {
    match g {
        Constraint::NonZero(e)
        | Constraint::NonNegative(e)
        | Constraint::Positive(e)
        | Constraint::Negative(e)
        | Constraint::Zero(e) => e,
    }
}
