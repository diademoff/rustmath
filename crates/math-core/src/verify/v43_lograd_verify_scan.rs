//! Grid-probing, bisection completeness scanner, and interval geometry helpers
//! for `v43_lograd_verify_num`.
#![forbid(unsafe_code)]

use crate::ast::{Bound, Endpoint, Expr, FuncKind, Interval, RelOp, SymbolId, VerifyFailure};
use crate::poly::unipoly::UniPoly;

use super::super::{exact_eval, interval_roots};
use super::eval_num::{EvalDiff, EvalVal, diff_holds, eval_const_f64, eval_diff_f64};
use super::num::NumVerdict;

#[derive(Clone, Copy, Debug)]
pub(super) struct NumIv {
    pub(super) lo: f64,
    pub(super) hi: f64,
    pub(super) lo_c: bool,
    pub(super) hi_c: bool,
}

pub(super) fn check_cells_and_rays(
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
    ivs: &[NumIv],
    master: &[f64],
) -> NumVerdict {
    let probes = build_grid_probes(master);
    let mut prev: Option<(f64, f64)> = None;
    for &x in &probes {
        let near_crit = master
            .iter()
            .any(|&c| (x - c).abs() <= 1e-7 * (1.0 + c.abs()));
        if near_crit {
            prev = None;
            continue;
        }
        let expected = in_num_ivs(ivs, x);
        match eval_diff_f64(left, right, var, x, false) {
            EvalDiff::OutOfDomain => {
                if expected {
                    return NumVerdict::Reject(VerifyFailure::IntervalSignMismatch);
                }
                prev = None;
            }
            EvalDiff::Overflow => prev = None,
            EvalDiff::Ok(d, mag) => {
                if diff_holds(op, d, mag, false) != expected {
                    return NumVerdict::Reject(VerifyFailure::IntervalSignMismatch);
                }
                if let Some((px, pd)) = prev
                    && ((pd < 0.0 && d > 0.0) || (pd > 0.0 && d < 0.0))
                    && !master.iter().any(|&c| c > px && c < x)
                    && let Some(root) = bisect_root(left, right, var, px, x, pd)
                    && (op != RelOp::Eq || !in_num_ivs(ivs, root))
                {
                    return NumVerdict::Reject(VerifyFailure::IntervalSignMismatch);
                }
                prev = Some((x, d));
            }
        }
    }
    NumVerdict::Pass
}

pub(super) fn scan_missing_eq_root(
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
    master: &[f64],
    claimed: &[f64],
) -> bool {
    let is_claimed = |x: f64| {
        claimed
            .iter()
            .any(|&r| (x - r).abs() <= 1e-4 * (1.0 + r.abs()))
    };
    let probes = build_grid_probes(master);
    let mut prev: Option<(f64, f64)> = None;
    for &x in &probes {
        match eval_diff_f64(left, right, var, x, false) {
            EvalDiff::Ok(d, mag) => {
                if d.abs() <= 1e-11 * mag
                    && !is_claimed(x)
                    && is_local_zero_min(left, right, var, x, d.abs())
                {
                    return true;
                }
                if let Some((px, pd)) = prev
                    && ((pd < 0.0 && d > 0.0) || (pd > 0.0 && d < 0.0))
                    && let Some(root) = bisect_root(left, right, var, px, x, pd)
                    && !is_claimed(root)
                {
                    return true;
                }
                prev = Some((x, d));
            }
            EvalDiff::OutOfDomain | EvalDiff::Overflow => prev = None,
        }
    }
    false
}

pub(super) fn is_local_zero_min(
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
    x: f64,
    abs_d: f64,
) -> bool {
    let h = 1e-3 * (1.0 + x.abs());
    let l_ok = matches!(
        eval_diff_f64(left, right, var, x - h, false),
        EvalDiff::Ok(dl, _) if dl.abs() > abs_d * 1.5
    );
    let r_ok = matches!(
        eval_diff_f64(left, right, var, x + h, false),
        EvalDiff::Ok(dr, _) if dr.abs() > abs_d * 1.5
    );
    l_ok && r_ok
}

pub(super) fn bisect_root(
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
    mut a: f64,
    mut b: f64,
    mut fa: f64,
) -> Option<f64> {
    for _ in 0..56 {
        let mid = 0.5 * (a + b);
        let EvalDiff::Ok(fm, _) = eval_diff_f64(left, right, var, mid, false) else {
            return None;
        };
        if (fa < 0.0 && fm <= 0.0) || (fa > 0.0 && fm >= 0.0) {
            a = mid;
            fa = fm;
        } else {
            b = mid;
        }
    }
    let root = 0.5 * (a + b);
    match eval_diff_f64(left, right, var, root, false) {
        EvalDiff::Ok(d, mag) if d.abs() <= 1e-6 * mag => Some(root),
        _ => None,
    }
}

pub(super) fn parse_and_validate_num_ivs(intervals: &[Interval]) -> Option<Vec<NumIv>> {
    let mut out = Vec::with_capacity(intervals.len());
    for iv in intervals {
        let (lo, lo_c) = bound_f64(iv.lower())?;
        let (hi, hi_c) = bound_f64(iv.upper())?;
        if lo > hi || ((hi - lo).abs() <= 1e-12 * (1.0 + lo.abs()) && (!lo_c || !hi_c)) {
            return None;
        }
        if let Some(p) = out.last() {
            let p: &NumIv = p;
            if p.hi > lo || ((lo - p.hi).abs() <= 1e-12 * (1.0 + lo.abs()) && (p.hi_c || lo_c)) {
                return None;
            }
        }
        out.push(NumIv { lo, hi, lo_c, hi_c });
    }
    Some(out)
}

fn bound_f64(b: &Bound) -> Option<(f64, bool)> {
    match b.endpoint() {
        Endpoint::NegInf => (!b.is_inclusive()).then_some((f64::NEG_INFINITY, false)),
        Endpoint::PosInf => (!b.is_inclusive()).then_some((f64::INFINITY, false)),
        Endpoint::Finite(e) => {
            if !e.free_symbols().is_empty() {
                return None;
            }
            match eval_const_f64(e) {
                EvalVal::Ok(v) if v.is_finite() => Some((v, b.is_inclusive())),
                _ => None,
            }
        }
    }
}

pub(super) fn in_num_ivs(ivs: &[NumIv], x: f64) -> bool {
    let tol = 1e-11 * (1.0 + x.abs());
    ivs.iter().any(|iv| {
        let above = x > iv.lo + tol || (iv.lo_c && (x - iv.lo).abs() <= tol);
        let below = x < iv.hi - tol || (iv.hi_c && (x - iv.hi).abs() <= tol);
        above && below
    })
}

pub(super) fn nearest_gap(master: &[f64], v: f64) -> f64 {
    let mut best = 1.0_f64;
    for &c in master {
        let d = (c - v).abs();
        if d > 1e-9 * (1.0 + v.abs()) && d < best {
            best = d;
        }
    }
    best
}

pub(super) fn build_grid_probes(master: &[f64]) -> Vec<f64> {
    let mut anchors = vec![
        -1e4, -1e3, -200.0, -50.0, -15.0, -5.0, -2.0, -1.0, -0.5, 0.0, 0.5, 1.0, 2.0, 5.0, 15.0,
        50.0, 200.0, 1e3, 1e4,
    ];
    anchors.extend(master.iter().copied());
    if let Some(&first) = master.first() {
        anchors.push(first - 1.0);
        anchors.push(first - 10.0);
    }
    if let Some(&last) = master.last() {
        anchors.push(last + 1.0);
        anchors.push(last + 10.0);
    }
    sort_dedup_f64(&mut anchors);
    let mut out = Vec::new();
    for pair in anchors.windows(2) {
        let (a, b) = (pair[0], pair[1]);
        for k in 1..=8 {
            out.push(a + (k as f64) / 9.0 * (b - a));
        }
    }
    for &c in master {
        let s = 1.0 + c.abs();
        for &h in &[1e-4, 1e-3, 1e-2] {
            out.push(c - h * s);
            out.push(c + h * s);
        }
    }
    sort_dedup_f64(&mut out);
    out
}

pub(super) fn sort_dedup_f64(xs: &mut Vec<f64>) {
    xs.retain(|x| x.is_finite());
    xs.sort_by(f64::total_cmp);
    xs.dedup_by(|a, b| (*a - *b).abs() <= 1e-10 * (1.0 + a.abs().max(b.abs())));
}

pub(super) fn collect_domain_crits_f64(expr: &Expr, var: &SymbolId) -> Vec<f64> {
    let mut out = Vec::new();
    walk_crits(expr, var, &mut out);
    out
}

fn walk_crits(expr: &Expr, var: &SymbolId, out: &mut Vec<f64>) {
    match expr {
        Expr::Func(FuncKind::Sqrt | FuncKind::Abs | FuncKind::Ln | FuncKind::Log10, a)
            if a.len() == 1 =>
        {
            push_poly_roots_f64(&a[0], var, out);
        }
        Expr::Func(FuncKind::Root, a) if a.len() == 2 => push_poly_roots_f64(&a[1], var, out),
        Expr::Func(FuncKind::Log, a) if a.len() == 2 => {
            push_poly_roots_f64(&a[0], var, out);
            push_poly_roots_f64(&a[1], var, out);
            push_poly_roots_f64(&Expr::add(vec![a[1].clone(), Expr::int(-1)]), var, out);
        }
        Expr::Pow(b, e) if exact_eval::constant_rational(e).is_none_or(|r| r.is_negative()) => {
            push_poly_roots_f64(b, var, out);
        }
        _ => {}
    }
    let _ = expr.any_child(|c| {
        walk_crits(c, var, out);
        false
    });
}

fn push_poly_roots_f64(expr: &Expr, var: &SymbolId, out: &mut Vec<f64>) {
    if !expr.free_symbols().contains(var) {
        return;
    }
    if let Ok(Some(p)) = UniPoly::from_expr(expr, var)
        && let Some(rs) = interval_roots::roots_of(&p)
    {
        for r in rs {
            if let EvalVal::Ok(v) = eval_const_f64(&r.to_expr()) {
                out.push(v);
            }
        }
    }
}
