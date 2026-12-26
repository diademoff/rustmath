//! Independent TCB utilities for extended trigonometric verification:
//! period parsing, linear-angle period computation, and floating-point evaluation.
//! Zero solver or canonicalizer imports.

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};

use crate::ast::{BaseSet, Constraint, Expr, FuncKind, MathConst, SymbolId};
use crate::num::Rat;

use super::super::domain_check::collect_required;
use super::super::exact_eval::constant_rational;

pub(super) use super::scan::{
    tcb_guards_hold, tcb_guards_hold_env, tcb_holds_f64, tcb_point_satisfies, tcb_scan_roots,
};

pub(super) const EQ_TOL: f64 = 1e-7;
pub(super) const POLE_TOL: f64 = 1e-10;

/// Fundamental period unit: `r * pi` or rational `r` (`r > 0`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum TcbPeriod {
    Pi(Rat),
    Rat(Rat),
}

pub(super) fn tcb_is_circ(k: FuncKind) -> bool {
    matches!(
        k,
        FuncKind::Sin
            | FuncKind::Cos
            | FuncKind::Tan
            | FuncKind::Cot
            | FuncKind::Sec
            | FuncKind::Csc
    )
}

pub(super) fn tcb_has_trig_or_inv(e: &Expr) -> bool {
    let own = matches!(
        e,
        Expr::Func(
            FuncKind::Sin
                | FuncKind::Cos
                | FuncKind::Tan
                | FuncKind::Cot
                | FuncKind::Sec
                | FuncKind::Csc
                | FuncKind::Asin
                | FuncKind::Acos
                | FuncKind::Atan
                | FuncKind::Acot,
            _
        )
    );
    own || e.any_child(tcb_has_trig_or_inv)
}

pub(super) fn tcb_has_var_trig(e: &Expr, var: &SymbolId) -> bool {
    let own = matches!(
        e,
        Expr::Func(k, a) if tcb_is_circ(*k) && a.iter().any(|x| x.free_symbols().contains(var))
    );
    own || e.any_child(|c| tcb_has_var_trig(c, var))
}

fn tcb_rat_f64(r: &Rat) -> Option<f64> {
    let n: f64 = r.numer().to_string().parse().ok()?;
    let d: f64 = r.denom().to_string().parse().ok()?;
    (d != 0.0 && (n / d).is_finite()).then_some(n / d)
}

pub(super) fn tcb_period_f64(p: &TcbPeriod) -> Option<f64> {
    match p {
        TcbPeriod::Pi(r) => tcb_rat_f64(r).map(|v| v * core::f64::consts::PI),
        TcbPeriod::Rat(r) => tcb_rat_f64(r),
    }
}

pub(super) fn tcb_parse_period(e: &Expr) -> Option<TcbPeriod> {
    if let Some(r) = tcb_pi_mult(e)
        && r.is_positive()
    {
        return Some(TcbPeriod::Pi(r));
    }
    let r = constant_rational(e)?;
    r.is_positive().then_some(TcbPeriod::Rat(r))
}

fn tcb_pi_mult(e: &Expr) -> Option<Rat> {
    match e {
        Expr::Const(MathConst::Pi) => Some(Rat::one()),
        Expr::Mul(xs) => {
            let (mut coeff, mut seen_pi) = (Rat::one(), false);
            for x in xs {
                if matches!(x, Expr::Const(MathConst::Pi)) && !seen_pi {
                    seen_pi = true;
                } else {
                    coeff = coeff.checked_mul(&constant_rational(x)?).ok()?;
                }
            }
            seen_pi.then_some(coeff)
        }
        _ => None,
    }
}

fn tcb_lcm_rat(a: &Rat, b: &Rat) -> Option<Rat> {
    let (na, da, nb, db) = (a.numer().abs(), a.denom(), b.numer().abs(), b.denom());
    if na.is_zero() || nb.is_zero() {
        return None;
    }
    let num = na
        .checked_div_euclid(&na.gcd(&nb))
        .ok()?
        .checked_mul(&nb)
        .ok()?;
    Rat::new(num, da.gcd(&db)).ok()
}

pub(super) fn tcb_lcm_period(a: &TcbPeriod, b: &TcbPeriod) -> Option<TcbPeriod> {
    match (a, b) {
        (TcbPeriod::Pi(x), TcbPeriod::Pi(y)) => tcb_lcm_rat(x, y).map(TcbPeriod::Pi),
        (TcbPeriod::Rat(x), TcbPeriod::Rat(y)) => tcb_lcm_rat(x, y).map(TcbPeriod::Rat),
        _ => None,
    }
}

/// Independently derives the fundamental period of a purely periodic expression in `var`.
pub(super) fn tcb_compute_period(expr: &Expr, var: &SymbolId) -> Option<TcbPeriod> {
    if !expr.free_symbols().contains(var) {
        return None;
    }
    match expr {
        Expr::Func(k, args) if args.len() == 1 && tcb_is_circ(*k) => {
            let slope = tcb_lin_slope(&args[0], var)?;
            let unit = if matches!(k, FuncKind::Tan | FuncKind::Cot) {
                Rat::one()
            } else {
                Rat::from_i64(2)
            };
            Some(match slope {
                TcbPeriod::Rat(s) => TcbPeriod::Pi(unit.checked_div(&s.abs()).ok()?),
                TcbPeriod::Pi(s) => TcbPeriod::Rat(unit.checked_div(&s.abs()).ok()?),
            })
        }
        Expr::Add(xs) | Expr::Mul(xs) | Expr::Func(_, xs) | Expr::System(xs) => {
            tcb_fold_periods(xs.iter(), var)
        }
        Expr::Pow(a, b) | Expr::Rel(_, a, b) => tcb_fold_periods([a.as_ref(), b.as_ref()], var),
        _ => None,
    }
}

fn tcb_fold_periods<'a>(
    items: impl IntoIterator<Item = &'a Expr>,
    var: &SymbolId,
) -> Option<TcbPeriod> {
    items
        .into_iter()
        .filter(|e| e.free_symbols().contains(var))
        .try_fold(None, |acc, e| {
            let p = tcb_compute_period(e, var)?;
            Some(match acc {
                None => Some(p),
                Some(prev) => Some(tcb_lcm_period(&prev, &p)?),
            })
        })
        .flatten()
}

fn tcb_lin_slope(expr: &Expr, var: &SymbolId) -> Option<TcbPeriod> {
    let (kr, kp) = tcb_lin_coeffs(expr, var)?;
    match (!kr.is_zero(), !kp.is_zero()) {
        (true, false) => Some(TcbPeriod::Rat(kr)),
        (false, true) => Some(TcbPeriod::Pi(kp)),
        _ => None,
    }
}

fn tcb_lin_coeffs(expr: &Expr, var: &SymbolId) -> Option<(Rat, Rat)> {
    if !expr.free_symbols().contains(var) {
        return Some((Rat::zero(), Rat::zero()));
    }
    match expr {
        Expr::Symbol(s) if s == var => Some((Rat::one(), Rat::zero())),
        Expr::Add(xs) => {
            let (mut r, mut p) = (Rat::zero(), Rat::zero());
            for x in xs {
                let (xr, xp) = tcb_lin_coeffs(x, var)?;
                r = r.checked_add(&xr).ok()?;
                p = p.checked_add(&xp).ok()?;
            }
            Some((r, p))
        }
        Expr::Mul(xs) => tcb_mul_lin_coeffs(xs, var),
        _ => None,
    }
}

fn tcb_mul_lin_coeffs(xs: &[Expr], var: &SymbolId) -> Option<(Rat, Rat)> {
    let (mut vr, mut vp, mut seen_v) = (Rat::zero(), Rat::zero(), false);
    let (mut cr, mut seen_pi) = (Rat::one(), false);
    for x in xs {
        if x.free_symbols().contains(var) {
            if seen_v {
                return None;
            }
            seen_v = true;
            (vr, vp) = tcb_lin_coeffs(x, var)?;
        } else if matches!(x, Expr::Const(MathConst::Pi)) && !seen_pi {
            seen_pi = true;
        } else if let Some(pi_c) = tcb_pi_mult(x)
            && !seen_pi
        {
            seen_pi = true;
            cr = cr.checked_mul(&pi_c).ok()?;
        } else {
            cr = cr.checked_mul(&constant_rational(x)?).ok()?;
        }
    }
    if !seen_v {
        return Some((Rat::zero(), Rat::zero()));
    }
    if seen_pi {
        if !vp.is_zero() {
            return None;
        }
        Some((Rat::zero(), vr.checked_mul(&cr).ok()?))
    } else {
        Some((vr.checked_mul(&cr).ok()?, vp.checked_mul(&cr).ok()?))
    }
}

/// Independent floating-point evaluator for TCB checks.
pub(super) fn tcb_eval_var(expr: &Expr, var: &SymbolId, x: f64) -> Option<f64> {
    let mut env = BTreeMap::new();
    env.insert(var.clone(), x);
    tcb_eval_env(expr, &env, 0)
}

pub(super) fn tcb_eval_const(expr: &Expr) -> Option<f64> {
    tcb_eval_env(expr, &BTreeMap::new(), 0)
}

pub(super) fn tcb_eval_env(
    expr: &Expr,
    env: &BTreeMap<SymbolId, f64>,
    depth: usize,
) -> Option<f64> {
    if depth > 64 {
        return None;
    }
    let next = depth + 1;
    let v = match expr {
        Expr::Int(i) => i
            .to_i64()
            .map(|n| n as f64)
            .or_else(|| i.to_string().parse().ok())?,
        Expr::Rat(r) => tcb_rat_f64(r)?,
        Expr::Const(MathConst::Pi) => core::f64::consts::PI,
        Expr::Const(MathConst::E) => core::f64::consts::E,
        Expr::Symbol(s) => *env.get(s)?,
        Expr::Add(xs) => xs
            .iter()
            .try_fold(0.0, |a, x| Some(a + tcb_eval_env(x, env, next)?))?,
        Expr::Mul(xs) => xs
            .iter()
            .try_fold(1.0, |a, x| Some(a * tcb_eval_env(x, env, next)?))?,
        Expr::Pow(b, e) => tcb_eval_pow(b, e, env, next)?,
        Expr::Func(k, a) => super::scan::tcb_eval_fn(*k, a, env, next)?,
        _ => return None,
    };
    (v.is_finite() && v.abs() < 1e120).then_some(v)
}

fn tcb_eval_pow(b: &Expr, e: &Expr, env: &BTreeMap<SymbolId, f64>, depth: usize) -> Option<f64> {
    let bv = tcb_eval_env(b, env, depth)?;
    if let Some(r) = constant_rational(e) {
        if bv == 0.0 && !r.is_positive() {
            return None;
        }
        if bv < 0.0 {
            let d = r.denom().to_i64()?;
            if d % 2 == 0 {
                return None;
            }
            let n = r.numer().to_i64()?;
            let mag = (-bv).powf(n as f64 / d as f64);
            return Some(if n % 2 == 0 { mag } else { -mag });
        }
    }
    let ev = tcb_eval_env(e, env, depth)?;
    if (bv == 0.0 && ev <= 0.0) || (bv < 0.0 && (ev - ev.round()).abs() > POLE_TOL) {
        return None;
    }
    let out = if bv < 0.0 {
        let m = (-bv).powf(ev.round());
        if (ev.round() as i64) % 2 == 0 { m } else { -m }
    } else {
        bv.powf(ev)
    };
    out.is_finite().then_some(out)
}

pub(super) fn tcb_guards(problem: &Expr) -> BTreeSet<Constraint> {
    let mut out = BTreeSet::new();
    collect_required(problem, BaseSet::Real, &mut out);
    out
}
