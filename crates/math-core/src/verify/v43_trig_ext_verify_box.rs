//! Independent TCB finite-box extraction and sound interval arithmetic range
//! bounds for root-set, inequality, and no-solution verification.

#![forbid(unsafe_code)]

use crate::ast::{Constraint, Expr, FuncKind, RelOp, SymbolId};

use super::util::{tcb_eval_const, tcb_eval_var, tcb_guards};

/// Finite bounding box `[lo, hi]` derived strictly from domain/system bounds.
#[derive(Clone, Debug)]
pub(super) struct TcbBox {
    pub(super) lo: f64,
    pub(super) hi: f64,
}

/// Interval arithmetic range bound for exact `NoSolution` and range-lock proofs.
#[derive(Clone, Copy, Debug)]
pub(super) struct TcbRange {
    pub(super) lo: f64,
    pub(super) hi: f64,
}

/// Independently extracts a finite bounding box `[lo, hi]` from intrinsic guards and
/// system inequality bounds (`linear`, `downward quadratic`, or `|a*x + b| <= c`).
pub(super) fn tcb_extract_box(problem: &Expr, var: &SymbolId) -> Option<TcbBox> {
    let guards = tcb_guards(problem);
    let (mut lo, mut hi): (Option<f64>, Option<f64>) = (None, None);
    for g in &guards {
        let e = match g {
            Constraint::NonNegative(e) | Constraint::Positive(e) => e,
            _ => continue,
        };
        if let Some((bl, bh)) = quad_or_lin_bounds_f64(e, var) {
            if let Some(v) = bl {
                lo = Some(lo.map_or(v, |p| p.max(v)));
            }
            if let Some(v) = bh {
                hi = Some(hi.map_or(v, |p| p.min(v)));
            }
        }
    }
    if let Expr::System(items) = problem {
        for item in items {
            if let Some((bl, bh)) = rel_bounds_f64(item, var) {
                if let Some(v) = bl {
                    lo = Some(lo.map_or(v, |p| p.max(v)));
                }
                if let Some(v) = bh {
                    hi = Some(hi.map_or(v, |p| p.min(v)));
                }
            }
        }
    }
    let (lv, hv) = (lo?, hi?);
    (hv - lv <= 200.0).then_some(TcbBox { lo: lv, hi: hv })
}

fn rel_bounds_f64(rel: &Expr, var: &SymbolId) -> Option<(Option<f64>, Option<f64>)> {
    let Expr::Rel(op, l, r) = rel else {
        return None;
    };
    if matches!(op, RelOp::Lt | RelOp::Le)
        && let Expr::Func(FuncKind::Abs, a) = l.as_ref()
        && a.len() == 1
        && r.free_symbols().is_empty()
    {
        let rv = tcb_eval_const(r)?;
        let (f0, f1, f2) = (
            tcb_eval_var(&a[0], var, 0.0)?,
            tcb_eval_var(&a[0], var, 1.0)?,
            tcb_eval_var(&a[0], var, 2.0)?,
        );
        let m = f1 - f0;
        if m.abs() > 1e-9 && ((f2 - f1) - m).abs() < 1e-8 {
            let (x1, x2) = ((rv - f0) / m, (-rv - f0) / m);
            return Some((Some(x1.min(x2)), Some(x1.max(x2))));
        }
    }
    let expr = match op {
        RelOp::Ge | RelOp::Gt => Expr::add(vec![
            l.as_ref().clone(),
            Expr::mul(vec![Expr::int(-1), r.as_ref().clone()]),
        ]),
        RelOp::Le | RelOp::Lt => Expr::add(vec![
            r.as_ref().clone(),
            Expr::mul(vec![Expr::int(-1), l.as_ref().clone()]),
        ]),
        _ => return None,
    };
    quad_or_lin_bounds_f64(&expr, var)
}

fn quad_or_lin_bounds_f64(expr: &Expr, var: &SymbolId) -> Option<(Option<f64>, Option<f64>)> {
    if !is_poly_in_var(expr, var) {
        return None;
    }
    let (y0, y1, ym1, y2) = (
        tcb_eval_var(expr, var, 0.0)?,
        tcb_eval_var(expr, var, 1.0)?,
        tcb_eval_var(expr, var, -1.0)?,
        tcb_eval_var(expr, var, 2.0)?,
    );
    let (a, b, c) = (0.5 * (y1 + ym1) - y0, 0.5 * (y1 - ym1), y0);
    if ((4.0 * a + 2.0 * b + c) - y2).abs() > 1e-7 {
        return None;
    }
    if a.abs() < 1e-10 {
        if b.abs() < 1e-10 {
            return None;
        }
        let r = -c / b;
        return Some(if b > 0.0 {
            (Some(r), None)
        } else {
            (None, Some(r))
        });
    }
    if a > 0.0 {
        return None;
    }
    let disc = b * b - 4.0 * a * c;
    if disc < -1e-9 {
        return Some((Some(1.0), Some(-1.0)));
    }
    let sd = disc.max(0.0).sqrt();
    let (r1, r2) = ((-b - sd) / (2.0 * a), (-b + sd) / (2.0 * a));
    Some((Some(r1.min(r2)), Some(r1.max(r2))))
}

fn is_poly_in_var(e: &Expr, var: &SymbolId) -> bool {
    if !e.free_symbols().contains(var) {
        return true;
    }
    match e {
        Expr::Symbol(s) => s == var,
        Expr::Add(xs) | Expr::Mul(xs) => xs.iter().all(|x| is_poly_in_var(x, var)),
        Expr::Pow(b, ex) => {
            is_poly_in_var(b, var)
                && matches!(ex.as_ref(), Expr::Int(v) if v.to_i64().is_some_and(|k| (0..=2).contains(&k)))
        }
        _ => false,
    }
}

/// Independent sound interval arithmetic range bound for `expr(var)` over `R`.
pub(super) fn tcb_range_bound(e: &Expr, var: &SymbolId, depth: usize) -> Option<TcbRange> {
    if depth > 16 {
        return None;
    }
    if !e.free_symbols().contains(var) {
        let v = tcb_eval_const(e)?;
        return Some(TcbRange { lo: v, hi: v });
    }
    match e {
        Expr::Func(FuncKind::Sin | FuncKind::Cos, a) if a.len() == 1 => {
            Some(TcbRange { lo: -1.0, hi: 1.0 })
        }
        Expr::Func(FuncKind::Sqrt, a) if a.len() == 1 => sqrt_range(&a[0], var, depth + 1),
        Expr::Func(FuncKind::Abs, a) if a.len() == 1 => abs_range(&a[0], var, depth + 1),
        Expr::Pow(b, ex) => pow_range(b, ex, var, depth + 1),
        Expr::Func(FuncKind::Log, a) if a.len() == 2 => log_range(&a[0], &a[1], var, depth + 1),
        Expr::Add(xs) => add_range(xs, var, depth + 1),
        Expr::Mul(xs) => mul_range(xs, var, depth + 1),
        _ => None,
    }
}

fn sqrt_range(arg: &Expr, var: &SymbolId, depth: usize) -> Option<TcbRange> {
    let b = tcb_range_bound(arg, var, depth);
    let lo = b.map_or(0.0, |r| r.lo.max(0.0).sqrt());
    let hi = b
        .filter(|r| r.hi.is_finite())
        .map_or(f64::INFINITY, |r| r.hi.max(0.0).sqrt());
    Some(TcbRange { lo, hi })
}

fn abs_range(arg: &Expr, var: &SymbolId, depth: usize) -> Option<TcbRange> {
    let b = tcb_range_bound(arg, var, depth);
    let lo = b.map_or(0.0, |r| {
        if r.lo >= 0.0 {
            r.lo
        } else if r.hi <= 0.0 {
            -r.hi
        } else {
            0.0
        }
    });
    let hi = b
        .filter(|r| r.lo.is_finite() && r.hi.is_finite())
        .map_or(f64::INFINITY, |r| r.lo.abs().max(r.hi.abs()));
    Some(TcbRange { lo, hi })
}

fn pow_range(b: &Expr, ex: &Expr, var: &SymbolId, depth: usize) -> Option<TcbRange> {
    if !b.free_symbols().contains(var) {
        let bv = tcb_eval_const(b)?;
        if bv <= 0.0 || (bv - 1.0).abs() < 1e-12 {
            return None;
        }
        let eb = tcb_range_bound(ex, var, depth)?;
        let (v1, v2) = (bv.powf(eb.lo), bv.powf(eb.hi));
        return Some(TcbRange {
            lo: v1.min(v2),
            hi: v1.max(v2),
        });
    }
    let Expr::Int(n) = ex else { return None };
    let p = n.to_i64().filter(|&v| v > 0 && v % 2 == 0)? as i32;
    let ab = abs_range(b, var, depth)?;
    let hi = if ab.hi.is_finite() {
        ab.hi.powi(p)
    } else {
        f64::INFINITY
    };
    Some(TcbRange {
        lo: ab.lo.powi(p),
        hi,
    })
}

fn log_range(arg: &Expr, base: &Expr, var: &SymbolId, depth: usize) -> Option<TcbRange> {
    let bv = tcb_eval_const(base)?;
    if bv <= 0.0 || (bv - 1.0).abs() < 1e-12 {
        return None;
    }
    let ab = tcb_range_bound(arg, var, depth)?;
    if ab.hi <= 0.0 {
        return None;
    }
    let l1 = if ab.lo > 0.0 {
        ab.lo.ln() / bv.ln()
    } else {
        f64::NEG_INFINITY
    };
    let l2 = if ab.hi.is_finite() {
        ab.hi.ln() / bv.ln()
    } else {
        f64::INFINITY
    };
    Some(TcbRange {
        lo: l1.min(l2),
        hi: l1.max(l2),
    })
}

fn add_range(xs: &[Expr], var: &SymbolId, depth: usize) -> Option<TcbRange> {
    let (mut lo, mut hi) = (0.0, 0.0);
    for x in xs {
        let b = tcb_range_bound(x, var, depth)?;
        lo += b.lo;
        hi += b.hi;
    }
    Some(TcbRange { lo, hi })
}

fn mul_range(xs: &[Expr], var: &SymbolId, depth: usize) -> Option<TcbRange> {
    let (mut c, mut rest) = (1.0, Vec::new());
    for x in xs {
        if !x.free_symbols().contains(var) {
            c *= tcb_eval_const(x)?;
        } else {
            rest.push(x);
        }
    }
    let [only] = rest.as_slice() else { return None };
    let b = tcb_range_bound(only, var, depth)?;
    Some(if c >= 0.0 {
        TcbRange {
            lo: c * b.lo,
            hi: c * b.hi,
        }
    } else {
        TcbRange {
            lo: c * b.hi,
            hi: c * b.lo,
        }
    })
}
