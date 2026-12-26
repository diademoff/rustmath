//! Domain-strict real `f64` evaluator for independent TCB numeric verification.
#![forbid(unsafe_code)]

use crate::ast::{Expr, FuncKind, MathConst, RelOp, SymbolId};
use crate::num::Int;

use super::super::{exact_eval, numeric_eval};

const MAX_DEPTH: usize = 96;
const MAX_MAG: f64 = 1e140;
const ZERO_TOL: f64 = 1e-8;
const POLE_TOL: f64 = 1e-11;

#[derive(Clone, Copy, Debug)]
pub(super) enum EvalVal {
    Ok(f64),
    OutOfDomain,
    Overflow,
}

pub(super) enum EvalDiff {
    Ok(f64, f64),
    OutOfDomain,
    Overflow,
}

pub(super) enum EvalRel {
    Holds(bool),
    OutOfDomain,
    Indeterminate,
}

pub(super) fn eval_const_f64(expr: &Expr) -> EvalVal {
    eval_strict(expr, None, true, 0)
}

pub(super) fn eval_diff_f64(
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
    x: f64,
    at_endpoint: bool,
) -> EvalDiff {
    match (
        eval_strict(left, Some((var, x)), at_endpoint, 0),
        eval_strict(right, Some((var, x)), at_endpoint, 0),
    ) {
        (EvalVal::Ok(l), EvalVal::Ok(r)) => {
            let d = l - r;
            if d.is_finite() {
                EvalDiff::Ok(d, 1.0 + l.abs() + r.abs())
            } else {
                EvalDiff::Overflow
            }
        }
        (EvalVal::OutOfDomain, _) | (_, EvalVal::OutOfDomain) => EvalDiff::OutOfDomain,
        _ => EvalDiff::Overflow,
    }
}

pub(super) fn eval_rel_f64(
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
    x: f64,
    at_endpoint: bool,
) -> EvalRel {
    match eval_diff_f64(left, right, var, x, at_endpoint) {
        EvalDiff::Ok(d, mag) => EvalRel::Holds(diff_holds(op, d, mag, at_endpoint)),
        EvalDiff::OutOfDomain => EvalRel::OutOfDomain,
        EvalDiff::Overflow => EvalRel::Indeterminate,
    }
}

pub(super) fn diff_holds(op: RelOp, d: f64, mag: f64, at_endpoint: bool) -> bool {
    let eps = if at_endpoint {
        ZERO_TOL * mag
    } else if op == RelOp::Eq {
        1e-9 * mag
    } else {
        1e-13 * mag
    };
    match op {
        RelOp::Eq => d.abs() <= eps,
        RelOp::Neq => d.abs() > eps,
        RelOp::Lt => d < -eps,
        RelOp::Le => d <= eps,
        RelOp::Gt => d > eps,
        RelOp::Ge => d >= -eps,
    }
}

fn eval_strict(expr: &Expr, bind: Option<(&SymbolId, f64)>, ep: bool, depth: usize) -> EvalVal {
    if depth > MAX_DEPTH {
        return EvalVal::Overflow;
    }
    let next = depth + 1;
    let val = match expr {
        Expr::Int(v) => match int_f64(v) {
            Some(x) => x,
            None => return EvalVal::Overflow,
        },
        Expr::Rat(r) => match numeric_eval::rat_to_f64_opt(r) {
            Some(x) => x,
            None => return EvalVal::Overflow,
        },
        Expr::Const(MathConst::Pi) => core::f64::consts::PI,
        Expr::Const(MathConst::E) => core::f64::consts::E,
        Expr::Symbol(s) => match bind {
            Some((v, x)) if v == s => x,
            _ => return EvalVal::Overflow,
        },
        Expr::Add(xs) => return fold_add(xs, bind, ep, next),
        Expr::Mul(xs) => return fold_mul(xs, bind, ep, next),
        Expr::Pow(b, e) => return eval_pow_strict(b, e, bind, ep, next),
        Expr::Func(k, args) => return eval_func_strict(*k, args, bind, ep, next),
        _ => return EvalVal::Overflow,
    };
    wrap_f64(val)
}

fn fold_add(xs: &[Expr], bind: Option<(&SymbolId, f64)>, ep: bool, depth: usize) -> EvalVal {
    let mut acc = 0.0;
    for item in xs {
        match eval_strict(item, bind, ep, depth) {
            EvalVal::Ok(v) => acc += v,
            other => return other,
        }
    }
    wrap_f64(acc)
}

fn fold_mul(xs: &[Expr], bind: Option<(&SymbolId, f64)>, ep: bool, depth: usize) -> EvalVal {
    let mut acc = 1.0;
    for item in xs {
        match eval_strict(item, bind, ep, depth) {
            EvalVal::Ok(v) => acc *= v,
            other => return other,
        }
    }
    wrap_f64(acc)
}

fn eval_pow_strict(
    b: &Expr,
    e: &Expr,
    bind: Option<(&SymbolId, f64)>,
    ep: bool,
    depth: usize,
) -> EvalVal {
    let bv = match eval_strict(b, bind, ep, depth) {
        EvalVal::Ok(v) => v,
        other => return other,
    };
    if let Some(rat) = exact_eval::constant_rational(e) {
        if (rat.is_negative() || rat.is_zero()) && bv.abs() <= POLE_TOL {
            return EvalVal::OutOfDomain;
        }
        let even_den = rat
            .denom()
            .checked_rem_euclid(&Int::from_i64(2))
            .is_ok_and(|m| m.is_zero());
        let Some(ef) = numeric_eval::rat_to_f64_opt(&rat) else {
            return EvalVal::Overflow;
        };
        if even_den {
            if bv < (if ep { -1e-11 } else { 0.0 }) {
                return EvalVal::OutOfDomain;
            }
            return wrap_f64(bv.max(0.0).powf(ef));
        }
        if bv < 0.0 {
            let mag = (-bv).powf(ef);
            let odd_num = rat
                .numer()
                .checked_rem_euclid(&Int::from_i64(2))
                .is_ok_and(|m| !m.is_zero());
            return wrap_f64(if odd_num { -mag } else { mag });
        }
        return wrap_f64(bv.powf(ef));
    }
    let ev = match eval_strict(e, bind, ep, depth) {
        EvalVal::Ok(v) => v,
        other => return other,
    };
    if bv <= POLE_TOL {
        return EvalVal::OutOfDomain;
    }
    let res = bv.powf(ev);
    if res < 1e-140 {
        return EvalVal::Overflow;
    }
    wrap_f64(res)
}

fn eval_func_strict(
    kind: FuncKind,
    args: &[Expr],
    bind: Option<(&SymbolId, f64)>,
    ep: bool,
    depth: usize,
) -> EvalVal {
    let mut vals = Vec::with_capacity(args.len());
    for a in args {
        match eval_strict(a, bind, ep, depth) {
            EvalVal::Ok(v) => vals.push(v),
            other => return other,
        }
    }
    let rf = if ep { -1e-11 } else { 0.0 };
    match (kind, vals.as_slice()) {
        (FuncKind::Abs, &[u]) => wrap_f64(u.abs()),
        (FuncKind::Sqrt, &[u]) if u < rf => EvalVal::OutOfDomain,
        (FuncKind::Sqrt, &[u]) => wrap_f64(u.max(0.0).sqrt()),
        (FuncKind::Root, &[d, r]) => eval_root_f64(d, r, rf),
        (FuncKind::Ln, &[u]) if u > POLE_TOL => wrap_f64(u.ln()),
        (FuncKind::Log10, &[u]) if u > POLE_TOL => wrap_f64(u.log10()),
        (FuncKind::Log, &[u, b]) if u > POLE_TOL && b > POLE_TOL && (b - 1.0).abs() > POLE_TOL => {
            wrap_f64(u.ln() / b.ln())
        }
        (FuncKind::Ln | FuncKind::Log10 | FuncKind::Log, _) => EvalVal::OutOfDomain,
        (FuncKind::Factorial, &[u]) => eval_factorial_f64(u),
        (FuncKind::Mixed, &[w, n, d]) if d.abs() > POLE_TOL => wrap_f64(w + n / d),
        (FuncKind::Mixed, _) => EvalVal::OutOfDomain,
        (FuncKind::Percent, &[u]) => wrap_f64(u / 100.0),
        _ => EvalVal::Overflow,
    }
}

fn eval_root_f64(d: f64, r: f64, rad_floor: f64) -> EvalVal {
    let n = d.round() as i64;
    if n < 2 || (d - n as f64).abs() > 1e-9 {
        return EvalVal::OutOfDomain;
    }
    if n % 2 == 0 {
        if r < rad_floor {
            EvalVal::OutOfDomain
        } else {
            wrap_f64(r.max(0.0).powf(1.0 / n as f64))
        }
    } else if r < 0.0 {
        wrap_f64(-(-r).powf(1.0 / n as f64))
    } else {
        wrap_f64(r.powf(1.0 / n as f64))
    }
}

fn eval_factorial_f64(u: f64) -> EvalVal {
    let n = u.round() as i64;
    if !(0..=20).contains(&n) || (u - n as f64).abs() > 1e-9 {
        return EvalVal::OutOfDomain;
    }
    wrap_f64((1..=n).fold(1.0_f64, |a, k| a * (k as f64)))
}

fn wrap_f64(v: f64) -> EvalVal {
    if v.is_finite() && v.abs() <= MAX_MAG {
        EvalVal::Ok(v)
    } else {
        EvalVal::Overflow
    }
}

fn int_f64(v: &Int) -> Option<f64> {
    v.to_i64()
        .map(|n| n as f64)
        .or_else(|| v.to_string().parse::<f64>().ok().filter(|x| x.is_finite()))
}
