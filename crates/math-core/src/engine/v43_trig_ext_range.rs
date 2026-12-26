//! Interval arithmetic range bounds and linear-var isolation helpers for
//! boundedness and extrema-lock trigonometric equation routes.

#![forbid(unsafe_code)]

use crate::ast::{Expr, FuncKind, SymbolId};
use crate::canon::{canon, canon_expand};

use super::common::{flatten_add, flatten_mul, neg_expr, prod_expr, sum_expr};
use super::eval::eval_f64_const;

/// Bounds of a single expression `e(x)` over its real domain: `(lo, hi)`.
#[derive(Clone, Copy)]
pub(super) struct RangeBound {
    pub(super) lo: f64,
    pub(super) hi: f64,
    pub(super) lo_strict: bool,
    pub(super) hi_strict: bool,
}

pub(super) fn expr_range_bound(e: &Expr, var: &SymbolId, depth: usize) -> Option<RangeBound> {
    if depth > 16 {
        return None;
    }
    if !e.free_symbols().contains(var) {
        let v = eval_f64_const(e)?;
        return Some(RangeBound {
            lo: v,
            hi: v,
            lo_strict: false,
            hi_strict: false,
        });
    }
    match e {
        Expr::Func(FuncKind::Sin | FuncKind::Cos, a) if a.len() == 1 => Some(RangeBound {
            lo: -1.0,
            hi: 1.0,
            lo_strict: false,
            hi_strict: false,
        }),
        Expr::Func(FuncKind::Sqrt, a) if a.len() == 1 => sqrt_range_bound(&a[0], var, depth + 1),
        Expr::Func(FuncKind::Abs, a) if a.len() == 1 => abs_range_bound(&a[0], var, depth + 1),
        Expr::Pow(b, ex) => pow_range_bound(b, ex, var, depth + 1),
        Expr::Func(FuncKind::Log, a) if a.len() == 2 => {
            log_range_bound(&a[0], &a[1], var, depth + 1)
        }
        Expr::Add(xs) => add_range_bound(xs, var, depth + 1),
        Expr::Mul(xs) => mul_range_bound(xs, var, depth + 1),
        _ => None,
    }
}

fn sqrt_range_bound(arg: &Expr, var: &SymbolId, depth: usize) -> Option<RangeBound> {
    let b = expr_range_bound(arg, var, depth);
    let lo = b.map_or(0.0, |r| r.lo.max(0.0).sqrt());
    let hi = b
        .filter(|r| r.hi.is_finite())
        .map_or(f64::INFINITY, |r| r.hi.max(0.0).sqrt());
    Some(RangeBound {
        lo,
        hi,
        lo_strict: false,
        hi_strict: false,
    })
}

fn abs_range_bound(arg: &Expr, var: &SymbolId, depth: usize) -> Option<RangeBound> {
    let b = expr_range_bound(arg, var, depth);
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
    Some(RangeBound {
        lo,
        hi,
        lo_strict: false,
        hi_strict: false,
    })
}

fn pow_range_bound(b: &Expr, ex: &Expr, var: &SymbolId, depth: usize) -> Option<RangeBound> {
    if !b.free_symbols().contains(var) {
        let bv = eval_f64_const(b)?;
        if bv <= 0.0 || (bv - 1.0).abs() < 1e-12 {
            return None;
        }
        let eb = expr_range_bound(ex, var, depth)?;
        let (v1, v2) = (bv.powf(eb.lo), bv.powf(eb.hi));
        return Some(if bv > 1.0 {
            RangeBound {
                lo: v1,
                hi: v2,
                lo_strict: eb.lo_strict,
                hi_strict: eb.hi_strict,
            }
        } else {
            RangeBound {
                lo: v2,
                hi: v1,
                lo_strict: eb.hi_strict,
                hi_strict: eb.lo_strict,
            }
        });
    }
    let Expr::Int(n) = ex else { return None };
    let p = n.to_i64().filter(|&v| v > 0 && v % 2 == 0)? as i32;
    let ab = abs_range_bound(b, var, depth)?;
    let hi = if ab.hi.is_finite() {
        ab.hi.powi(p)
    } else {
        f64::INFINITY
    };
    Some(RangeBound {
        lo: ab.lo.powi(p),
        hi,
        lo_strict: false,
        hi_strict: false,
    })
}

fn log_range_bound(arg: &Expr, base: &Expr, var: &SymbolId, depth: usize) -> Option<RangeBound> {
    let bv = eval_f64_const(base)?;
    if bv <= 0.0 || (bv - 1.0).abs() < 1e-12 {
        return None;
    }
    let ab = expr_range_bound(arg, var, depth)?;
    if ab.hi <= 0.0 {
        return None;
    }
    let l_lo = if ab.lo > 0.0 {
        ab.lo.ln() / bv.ln()
    } else {
        f64::NEG_INFINITY
    };
    let l_hi = if ab.hi.is_finite() {
        ab.hi.ln() / bv.ln()
    } else {
        f64::INFINITY
    };
    Some(if bv > 1.0 {
        RangeBound {
            lo: l_lo,
            hi: l_hi,
            lo_strict: ab.lo <= 0.0,
            hi_strict: ab.hi_strict,
        }
    } else {
        RangeBound {
            lo: l_hi,
            hi: l_lo,
            lo_strict: ab.hi_strict,
            hi_strict: ab.lo <= 0.0,
        }
    })
}

fn add_range_bound(xs: &[Expr], var: &SymbolId, depth: usize) -> Option<RangeBound> {
    let (mut lo, mut hi, mut ls, mut hs) = (0.0, 0.0, false, false);
    for x in xs {
        let b = expr_range_bound(x, var, depth)?;
        lo += b.lo;
        hi += b.hi;
        ls |= b.lo_strict;
        hs |= b.hi_strict;
    }
    Some(RangeBound {
        lo,
        hi,
        lo_strict: ls,
        hi_strict: hs,
    })
}

fn mul_range_bound(xs: &[Expr], var: &SymbolId, depth: usize) -> Option<RangeBound> {
    let (mut c, mut rest) = (1.0, Vec::new());
    for x in xs {
        if !x.free_symbols().contains(var) {
            c *= eval_f64_const(x)?;
        } else {
            rest.push(x);
        }
    }
    let [only] = rest.as_slice() else { return None };
    let b = expr_range_bound(only, var, depth)?;
    Some(if c >= 0.0 {
        RangeBound {
            lo: c * b.lo,
            hi: c * b.hi,
            lo_strict: b.lo_strict,
            hi_strict: b.hi_strict,
        }
    } else {
        RangeBound {
            lo: c * b.hi,
            hi: c * b.lo,
            lo_strict: b.hi_strict,
            hi_strict: b.lo_strict,
        }
    })
}

pub(super) fn find_abs_zero_point(expr: &Expr, var: &SymbolId) -> Option<Expr> {
    if let Expr::Func(FuncKind::Abs, a) = expr
        && a.len() == 1
        && a[0].free_symbols().contains(var)
    {
        return solve_linear_in_var(&a[0], var);
    }
    match expr {
        Expr::Add(xs) | Expr::Mul(xs) | Expr::Func(_, xs) => {
            xs.iter().find_map(|x| find_abs_zero_point(x, var))
        }
        Expr::Pow(b, e) => find_abs_zero_point(b, var).or_else(|| find_abs_zero_point(e, var)),
        _ => None,
    }
}

pub(super) fn solve_linear_in_var(expr: &Expr, var: &SymbolId) -> Option<Expr> {
    let exp = canon_expand(expr).ok()?;
    let mut terms = Vec::new();
    flatten_add(&exp, &mut terms);
    let (mut a_terms, mut b_terms) = (Vec::new(), Vec::new());
    for t in terms {
        if !t.free_symbols().contains(var) {
            b_terms.push(t);
            continue;
        }
        let mut facs = Vec::new();
        flatten_mul(&t, &mut facs);
        let (mut seen, mut rest) = (false, Vec::new());
        for f in facs {
            if f == Expr::Symbol(var.clone()) && !seen {
                seen = true;
            } else if !f.free_symbols().contains(var) {
                rest.push(f);
            } else {
                return None;
            }
        }
        if !seen {
            return None;
        }
        a_terms.push(prod_expr(rest));
    }
    let a = canon(&sum_expr(a_terms)).ok()?;
    if a == Expr::int(0) {
        return None;
    }
    canon(&Expr::mul(vec![
        neg_expr(sum_expr(b_terms)),
        Expr::pow(a, Expr::int(-1)),
    ]))
    .ok()
}
