//! Independent critical-point completeness checker for piecewise-linear abs
//! inequalities and Sturm-complete solver for general piecewise-rational /
//! nested absolute-value equations (`RelOp::Eq`).
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{Bound, Condition, Expr, FuncKind, Interval, RelOp, SymbolId};
use crate::canon::interval::coalesce_intervals;
use crate::canon::surd::QuadSurd;
use crate::poly::unipoly::UniPoly;

#[path = "ineq_shapes_abs_helpers.rs"]
mod helpers;

use super::ineq_shapes_abs_rat::{
    has_point, rational_abs_critical_points, rational_abs_is_complete,
};
use super::{exact_eval, interval_scan, rational_eval, sturm};
use helpers::{critical_points, single_abs_negative_rhs};

const MAX_ABS_DEPTH: usize = 6;
const MAX_BREAKPOINTS: usize = 24;

/// Appends every breakpoint and interior root of a piecewise-linear or piecewise-rational abs form.
pub(super) fn add_boundaries(left: &Expr, right: &Expr, var: &SymbolId, out: &mut Vec<QuadSurd>) {
    if let Some(points) =
        critical_points(left, right, var).or_else(|| rational_abs_critical_points(left, right, var))
    {
        out.extend(points);
    }
}

/// Independently solves `c*|u(x)| + k = surd` (impossible sign -> empty) and
/// general piecewise-linear, piecewise-quadratic, piecewise-rational, and nested
/// absolute-value equations into exact coalesced real intervals.
pub(super) fn abs_eq_intervals(problem: &Expr, var: &SymbolId) -> Option<Vec<Interval>> {
    let (op, left, right) = interval_scan::rel_parts(problem)?;
    if op != RelOp::Eq {
        return None;
    }
    if single_abs_negative_rhs(left, right) {
        return Some(Vec::new());
    }
    if (!has_var_abs(left, var) && !has_var_abs(right, var))
        || !is_abs_rat_expr(left, var)
        || !is_abs_rat_expr(right, var)
    {
        return None;
    }
    let residual = Expr::add(vec![
        left.clone(),
        Expr::mul(vec![Expr::int(-1), right.clone()]),
    ]);
    let breaks = collect_eq_breaks(&residual, var)?;
    let samples = interval_scan::cell_samples(&breaks)?;
    let mut raw = Vec::new();
    for (idx, sample) in samples.iter().enumerate() {
        let lo = idx.checked_sub(1).and_then(|i| breaks.get(i));
        let hi = breaks.get(idx);
        solve_eq_cell(&residual, var, lo, hi, sample, &mut raw)?;
    }
    for bp in &breaks {
        if eval_zero(&residual, var, bp) {
            raw.push(Interval::point(bp.to_expr()));
        }
    }
    coalesce_intervals(raw, &Condition::empty()).ok()
}

fn eval_zero(expr: &Expr, var: &SymbolId, pt: &QuadSurd) -> bool {
    exact_eval::eval_at_point(expr, var, pt).is_some_and(|v| v.is_zero())
}

fn solve_eq_cell(
    residual: &Expr,
    var: &SymbolId,
    lo: Option<&QuadSurd>,
    hi: Option<&QuadSurd>,
    sample: &QuadSurd,
    raw: &mut Vec<Interval>,
) -> Option<()> {
    let mut cell = residual.clone();
    while contains_abs(&cell) {
        let Some(next) = unwrap_one(&cell, var, sample) else {
            return Some(());
        };
        cell = next;
    }
    let mut poles = Vec::new();
    if !collect_raw_denoms(&cell, var, &mut poles)? {
        return Some(());
    }
    let (num, den) = rational_eval::univariate_fraction(&cell, &Expr::int(0), var)?;
    poles.extend(complete_roots(&den)?);
    let poles =
        interval_scan::sorted_critical(poles.into_iter().filter(|p| in_open(p, lo, hi)).collect())?;
    if num.is_zero() {
        return push_split_open(residual, var, lo, hi, &poles, raw);
    }
    for r in complete_roots(&num)? {
        if in_open(&r, lo, hi) && eval_zero(residual, var, &r) {
            raw.push(Interval::point(r.to_expr()));
        }
    }
    Some(())
}

fn push_split_open(
    residual: &Expr,
    var: &SymbolId,
    lo: Option<&QuadSurd>,
    hi: Option<&QuadSurd>,
    poles: &[QuadSurd],
    raw: &mut Vec<Interval>,
) -> Option<()> {
    let mut pts = Vec::with_capacity(poles.len() + 2);
    if let Some(l) = lo {
        pts.push(l.clone());
    }
    pts.extend(poles.iter().cloned());
    if let Some(h) = hi {
        pts.push(h.clone());
    }
    let samples = interval_scan::cell_samples(&pts)?;
    let start = usize::from(lo.is_some());
    let mut bounds: Vec<Option<QuadSurd>> = vec![lo.cloned()];
    bounds.extend(poles.iter().cloned().map(Some));
    bounds.push(hi.cloned());
    for i in 0..=poles.len() {
        if eval_zero(residual, var, samples.get(start + i)?) {
            let lb = bounds[i]
                .as_ref()
                .map_or_else(Bound::neg_inf, |v| Bound::open(v.to_expr()));
            let ub = bounds[i + 1]
                .as_ref()
                .map_or_else(Bound::pos_inf, |v| Bound::open(v.to_expr()));
            raw.push(Interval::new(lb, ub).ok()?);
        }
    }
    Some(())
}

fn collect_eq_breaks(residual: &Expr, var: &SymbolId) -> Option<Vec<QuadSurd>> {
    let mut breaks: Vec<QuadSurd> = Vec::new();
    for layer in 0..=MAX_ABS_DEPTH {
        let samples = interval_scan::cell_samples(&breaks)?;
        let (mut next, mut any_abs) = (Vec::new(), false);
        for (idx, sample) in samples.iter().enumerate() {
            let (lo, hi) = (
                idx.checked_sub(1).and_then(|i| breaks.get(i)),
                breaks.get(idx),
            );
            let Some(cur) =
                (0..layer).try_fold(residual.clone(), |c, _| unwrap_one(&c, var, sample))
            else {
                continue;
            };
            if !contains_abs(&cur) {
                continue;
            }
            any_abs = true;
            let mut inner = Vec::new();
            collect_innermost(&cur, &mut inner);
            for arg in inner {
                let mut local = Vec::new();
                if !collect_raw_denoms(&arg, var, &mut local)? {
                    continue;
                }
                let (num, den) = rational_eval::univariate_fraction(&arg, &Expr::int(0), var)?;
                local.extend(complete_roots(&num)?);
                local.extend(complete_roots(&den)?);
                next.extend(local.into_iter().filter(|r| in_open(r, lo, hi)));
            }
        }
        if !any_abs {
            return Some(breaks);
        }
        breaks.extend(next);
        breaks = interval_scan::sorted_critical(breaks)?;
        if breaks.len() > MAX_BREAKPOINTS {
            return None;
        }
    }
    None
}

fn complete_roots(poly: &UniPoly) -> Option<Vec<QuadSurd>> {
    if poly.is_zero() {
        return Some(Vec::new());
    }
    let roots = interval_scan::roots_of(poly)?;
    (sturm::real_root_count(poly) == Ok(roots.len())).then_some(roots)
}

/// Returns `Some(false)` for an identically-zero denominator (undefined cell), `Some(true)` on ok.
fn collect_raw_denoms(expr: &Expr, var: &SymbolId, out: &mut Vec<QuadSurd>) -> Option<bool> {
    match expr {
        Expr::Pow(b, e) => {
            if signed_int(e).is_some_and(|k| k < 0) && b.free_symbols().contains(var) {
                let (n, d) = rational_eval::univariate_fraction(b, &Expr::int(0), var)?;
                if n.is_zero() {
                    return Some(false);
                }
                out.extend(complete_roots(&n)?);
                out.extend(complete_roots(&d)?);
            }
            Some(collect_raw_denoms(b, var, out)? && collect_raw_denoms(e, var, out)?)
        }
        Expr::Add(xs) | Expr::Mul(xs) | Expr::Func(_, xs) => {
            for x in xs {
                if !collect_raw_denoms(x, var, out)? {
                    return Some(false);
                }
            }
            Some(true)
        }
        _ => Some(true),
    }
}

fn unwrap_one(expr: &Expr, var: &SymbolId, sample: &QuadSurd) -> Option<Expr> {
    match expr {
        Expr::Func(FuncKind::Abs, a) if a.len() == 1 => {
            if !contains_abs(&a[0]) {
                let val = exact_eval::eval_at_point(&a[0], var, sample)?;
                return Some(if val.sign_real().ok()? == Ordering::Less {
                    Expr::mul(vec![Expr::int(-1), a[0].clone()])
                } else {
                    a[0].clone()
                });
            }
            Some(Expr::func(
                FuncKind::Abs,
                vec![unwrap_one(&a[0], var, sample)?],
            ))
        }
        Expr::Add(xs) => xs
            .iter()
            .map(|x| unwrap_one(x, var, sample))
            .collect::<Option<_>>()
            .map(Expr::add),
        Expr::Mul(xs) => xs
            .iter()
            .map(|x| unwrap_one(x, var, sample))
            .collect::<Option<_>>()
            .map(Expr::mul),
        Expr::Pow(b, e) => Some(Expr::pow(unwrap_one(b, var, sample)?, e.as_ref().clone())),
        other => Some(other.clone()),
    }
}

fn collect_innermost(expr: &Expr, out: &mut Vec<Expr>) {
    match expr {
        Expr::Func(FuncKind::Abs, a) if a.len() == 1 => {
            if contains_abs(&a[0]) {
                collect_innermost(&a[0], out);
            } else if !out.contains(&a[0]) {
                out.push(a[0].clone());
            }
        }
        Expr::Add(xs) | Expr::Mul(xs) | Expr::Func(_, xs) => {
            xs.iter().for_each(|x| collect_innermost(x, out))
        }
        Expr::Pow(b, e) => {
            collect_innermost(b, out);
            collect_innermost(e, out);
        }
        _ => {}
    }
}

fn contains_abs(expr: &Expr) -> bool {
    matches!(expr, Expr::Func(FuncKind::Abs, _)) || expr.any_child(contains_abs)
}

fn has_var_abs(expr: &Expr, var: &SymbolId) -> bool {
    match expr {
        Expr::Func(FuncKind::Abs, args) if args.len() == 1 => args[0].free_symbols().contains(var),
        other => other.any_child(|c| has_var_abs(c, var)),
    }
}

fn signed_int(expr: &Expr) -> Option<i64> {
    match expr {
        Expr::Int(v) => v.to_i64(),
        Expr::Mul(xs) => match xs.as_slice() {
            [Expr::Int(a), Expr::Int(b)] => a.to_i64()?.checked_mul(b.to_i64()?),
            _ => None,
        },
        _ => None,
    }
}

fn is_abs_rat_expr(expr: &Expr, var: &SymbolId) -> bool {
    match expr {
        Expr::Int(_) | Expr::Rat(_) => true,
        Expr::Symbol(s) => s == var,
        Expr::Add(xs) | Expr::Mul(xs) => xs.iter().all(|x| is_abs_rat_expr(x, var)),
        Expr::Pow(b, e) => {
            signed_int(e).is_some_and(|k| k.unsigned_abs() <= 8) && is_abs_rat_expr(b, var)
        }
        Expr::Func(FuncKind::Abs, args) if args.len() == 1 => is_abs_rat_expr(&args[0], var),
        _ => false,
    }
}

fn in_open(pt: &QuadSurd, lo: Option<&QuadSurd>, hi: Option<&QuadSurd>) -> bool {
    lo.is_none_or(|l| pt.cmp_real(l).ok() == Some(Ordering::Greater))
        && hi.is_none_or(|h| pt.cmp_real(h).ok() == Some(Ordering::Less))
}

/// Returns `true` when `left op right` is a piecewise-linear or piecewise-rational abs form
/// and `critical` contains every breakpoint, pole, and interior root.
pub(super) fn is_complete(
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
    critical: &[QuadSurd],
) -> bool {
    if let Some(required) = critical_points(left, right, var) {
        return required.iter().all(|point| has_point(critical, point));
    }
    rational_abs_is_complete(left, right, var, critical)
}
