//! Domain-strict real `f64` evaluator shared by `v43_lograd` solver routes.
#![forbid(unsafe_code)]

use crate::ast::{Expr, FuncKind, MathConst, RelOp, SymbolId};
use crate::canon::eval::as_rat;
use crate::num::{Int, Rat};

const MAX_DEPTH: usize = 96;
const MAX_MAG: f64 = 1e140;
const POLE_TOL: f64 = 1e-11;
const ZERO_TOL: f64 = 1e-8;

#[derive(Clone, Copy)]
enum EvalF {
    Ok(f64),
    OutOfDomain,
    Overflow,
}

pub(super) fn eval_const_f64(expr: &Expr) -> Option<f64> {
    match eval_f64_strict(expr, None, true, 0) {
        EvalF::Ok(v) => Some(v),
        _ => None,
    }
}

pub(super) fn eval_at_f64(expr: &Expr, var: &SymbolId, x: f64) -> Option<f64> {
    match eval_f64_strict(expr, Some((var, x)), false, 0) {
        EvalF::Ok(v) => Some(v),
        _ => None,
    }
}

/// Returns `false` only when `left` or `right` is provably `OutOfDomain` at `x`.
pub(super) fn rel_defined_at_f64(left: &Expr, right: &Expr, var: &SymbolId, x: f64) -> bool {
    !matches!(
        (
            eval_f64_strict(left, Some((var, x)), false, 0),
            eval_f64_strict(right, Some((var, x)), false, 0),
        ),
        (EvalF::OutOfDomain, _) | (_, EvalF::OutOfDomain)
    )
}

/// Domain-strict `f64` evaluation of `left op right` at `x`.
pub(super) fn eval_rel_at_f64(
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
    x: f64,
    at_ep: bool,
) -> Option<bool> {
    let lv = eval_f64_strict(left, Some((var, x)), at_ep, 0);
    let rv = eval_f64_strict(right, Some((var, x)), at_ep, 0);
    match (lv, rv) {
        (EvalF::Ok(l), EvalF::Ok(r)) => {
            let d = l - r;
            if !d.is_finite() {
                return None;
            }
            let mag = 1.0 + l.abs() + r.abs();
            let eps = if at_ep {
                ZERO_TOL * mag
            } else if op == RelOp::Eq {
                1e-9 * mag
            } else {
                1e-12 * mag
            };
            Some(match op {
                RelOp::Eq => d.abs() <= eps,
                RelOp::Neq => d.abs() > eps,
                RelOp::Lt => d < -eps,
                RelOp::Le => d <= eps,
                RelOp::Gt => d > eps,
                RelOp::Ge => d >= -eps,
            })
        }
        (EvalF::OutOfDomain, _) | (_, EvalF::OutOfDomain) => Some(false),
        _ => None,
    }
}

fn eval_f64_strict(expr: &Expr, bind: Option<(&SymbolId, f64)>, ep: bool, depth: usize) -> EvalF {
    if depth > MAX_DEPTH {
        return EvalF::Overflow;
    }
    let next = depth + 1;
    let val = match expr {
        Expr::Int(v) => match v
            .to_i64()
            .map(|n| n as f64)
            .or_else(|| v.to_string().parse().ok())
        {
            Some(x) => x,
            None => return EvalF::Overflow,
        },
        Expr::Rat(r) => match rat_to_f64(r) {
            Some(x) => x,
            None => return EvalF::Overflow,
        },
        Expr::Const(MathConst::Pi) => core::f64::consts::PI,
        Expr::Const(MathConst::E) => core::f64::consts::E,
        Expr::Symbol(s) => match bind {
            Some((v, x)) if v == s => x,
            _ => return EvalF::Overflow,
        },
        Expr::Add(xs) => return fold_add_f(xs, bind, ep, next),
        Expr::Mul(xs) => return fold_mul_f(xs, bind, ep, next),
        Expr::Pow(b, e) => return eval_pow_f(b, e, bind, ep, next),
        Expr::Func(k, args) => return eval_func_f(*k, args, bind, ep, next),
        _ => return EvalF::Overflow,
    };
    wrap_f(val)
}

fn fold_add_f(xs: &[Expr], bind: Option<(&SymbolId, f64)>, ep: bool, d: usize) -> EvalF {
    let mut acc = 0.0;
    for x in xs {
        match eval_f64_strict(x, bind, ep, d) {
            EvalF::Ok(v) => acc += v,
            o => return o,
        }
    }
    wrap_f(acc)
}

fn fold_mul_f(xs: &[Expr], bind: Option<(&SymbolId, f64)>, ep: bool, d: usize) -> EvalF {
    let mut acc = 1.0;
    for x in xs {
        match eval_f64_strict(x, bind, ep, d) {
            EvalF::Ok(v) => acc *= v,
            o => return o,
        }
    }
    wrap_f(acc)
}

fn eval_pow_f(b: &Expr, e: &Expr, bind: Option<(&SymbolId, f64)>, ep: bool, d: usize) -> EvalF {
    let bv = match eval_f64_strict(b, bind, ep, d) {
        EvalF::Ok(v) => v,
        o => return o,
    };
    if let Some(rat) = as_rat(e) {
        if (rat.is_negative() || rat.is_zero()) && bv.abs() <= POLE_TOL {
            return EvalF::OutOfDomain;
        }
        let even = rat
            .denom()
            .checked_rem_euclid(&Int::from_i64(2))
            .is_ok_and(|m| m.is_zero());
        let Some(ef) = rat_to_f64(&rat) else {
            return EvalF::Overflow;
        };
        if even {
            return if bv < (if ep { -1e-11 } else { 0.0 }) {
                EvalF::OutOfDomain
            } else {
                wrap_f(bv.max(0.0).powf(ef))
            };
        }
        if bv < 0.0 {
            let odd = rat
                .numer()
                .checked_rem_euclid(&Int::from_i64(2))
                .is_ok_and(|m| !m.is_zero());
            let m = (-bv).powf(ef);
            return wrap_f(if odd { -m } else { m });
        }
        return wrap_f(bv.powf(ef));
    }
    let ev = match eval_f64_strict(e, bind, ep, d) {
        EvalF::Ok(v) => v,
        o => return o,
    };
    if bv <= POLE_TOL {
        return EvalF::OutOfDomain;
    }
    let res = bv.powf(ev);
    if res < 1e-140 {
        return EvalF::Overflow;
    }
    wrap_f(res)
}

fn eval_func_f(
    k: FuncKind,
    args: &[Expr],
    bind: Option<(&SymbolId, f64)>,
    ep: bool,
    d: usize,
) -> EvalF {
    let mut vs = Vec::with_capacity(args.len());
    for a in args {
        match eval_f64_strict(a, bind, ep, d) {
            EvalF::Ok(v) => vs.push(v),
            o => return o,
        }
    }
    let rf = if ep { -1e-11 } else { 0.0 };
    match (k, vs.as_slice()) {
        (FuncKind::Abs, &[u]) => wrap_f(u.abs()),
        (FuncKind::Sqrt, &[u]) if u < rf => EvalF::OutOfDomain,
        (FuncKind::Sqrt, &[u]) => wrap_f(u.max(0.0).sqrt()),
        (FuncKind::Root, &[deg, rad]) => eval_root_f(deg, rad, rf),
        (FuncKind::Ln, &[u]) if u > POLE_TOL => wrap_f(u.ln()),
        (FuncKind::Log10, &[u]) if u > POLE_TOL => wrap_f(u.log10()),
        (FuncKind::Log, &[u, b]) if u > POLE_TOL && b > POLE_TOL && (b - 1.0).abs() > POLE_TOL => {
            wrap_f(u.ln() / b.ln())
        }
        (FuncKind::Ln | FuncKind::Log10 | FuncKind::Log, _) => EvalF::OutOfDomain,
        (FuncKind::Factorial, &[u]) => {
            let n = u.round() as i64;
            if (0..=20).contains(&n) && (u - n as f64).abs() <= 1e-9 {
                wrap_f((1..=n).fold(1.0, |a, i| a * (i as f64)))
            } else {
                EvalF::OutOfDomain
            }
        }
        (FuncKind::Mixed, &[w, n, den]) if den.abs() > POLE_TOL => wrap_f(w + n / den),
        (FuncKind::Percent, &[u]) => wrap_f(u / 100.0),
        _ => EvalF::Overflow,
    }
}

fn eval_root_f(deg: f64, rad: f64, rf: f64) -> EvalF {
    let n = deg.round() as i64;
    if n < 2 || (deg - n as f64).abs() > 1e-9 {
        return EvalF::OutOfDomain;
    }
    if n % 2 == 0 {
        if rad < rf {
            EvalF::OutOfDomain
        } else {
            wrap_f(rad.max(0.0).powf(1.0 / n as f64))
        }
    } else if rad < 0.0 {
        wrap_f(-(-rad).powf(1.0 / n as f64))
    } else {
        wrap_f(rad.powf(1.0 / n as f64))
    }
}

fn wrap_f(v: f64) -> EvalF {
    if v.is_finite() && v.abs() <= MAX_MAG {
        EvalF::Ok(v)
    } else {
        EvalF::Overflow
    }
}

pub(super) fn rat_to_f64(r: &Rat) -> Option<f64> {
    let n: f64 = r
        .numer()
        .to_i64()
        .map(|v| v as f64)
        .or_else(|| r.numer().to_string().parse().ok())?;
    let d: f64 = r
        .denom()
        .to_i64()
        .map(|v| v as f64)
        .or_else(|| r.denom().to_string().parse().ok())?;
    (d != 0.0 && (n / d).is_finite()).then_some(n / d)
}
