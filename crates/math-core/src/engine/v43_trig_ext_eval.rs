//! Floating-point evaluation and intrinsic real-domain guard derivation
//! matching `verify::domain_check`.

#![forbid(unsafe_code)]

use core::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet};

use crate::ast::{Constraint, Domain, Expr, FuncKind, MathConst, RelOp, SymbolId};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;

use super::common::{EVAL_TOL, POLE_TOL, eval_const_rat, rat_f64};

const NONNEG_TOL: f64 = 1e-9;

pub(super) use super::build::{
    build_interval_sol, build_no_sol, build_periodic_ineq_sol, build_periodic_sol, build_roots_sol,
    build_sys_no_sol, build_sys_sol, finalize_verified,
};

pub(super) fn eval_f64_var(expr: &Expr, var: &SymbolId, x: f64) -> Option<f64> {
    let mut env = BTreeMap::new();
    env.insert(var.clone(), x);
    eval_f64_env(expr, &env, 0)
}

pub(super) fn eval_f64_const(expr: &Expr) -> Option<f64> {
    eval_f64_env(expr, &BTreeMap::new(), 0)
}

pub(super) fn eval_f64_env(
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
        Expr::Rat(r) => rat_f64(r)?,
        Expr::Const(MathConst::Pi) => core::f64::consts::PI,
        Expr::Const(MathConst::E) => core::f64::consts::E,
        Expr::Symbol(s) => *env.get(s)?,
        Expr::Add(xs) => xs
            .iter()
            .try_fold(0.0, |a, x| Some(a + eval_f64_env(x, env, next)?))?,
        Expr::Mul(xs) => xs
            .iter()
            .try_fold(1.0, |a, x| Some(a * eval_f64_env(x, env, next)?))?,
        Expr::Pow(b, e) => eval_pow_f64(b, e, env, next)?,
        Expr::Func(k, a) => eval_fn_f64(*k, a, env, next)?,
        _ => return None,
    };
    (v.is_finite() && v.abs() < 1e120).then_some(v)
}

fn eval_pow_f64(b: &Expr, e: &Expr, env: &BTreeMap<SymbolId, f64>, depth: usize) -> Option<f64> {
    let bv = eval_f64_env(b, env, depth)?;
    if let Some(r) = eval_const_rat(e) {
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
    let ev = eval_f64_env(e, env, depth)?;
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

fn eval_fn_f64(
    k: FuncKind,
    args: &[Expr],
    env: &BTreeMap<SymbolId, f64>,
    depth: usize,
) -> Option<f64> {
    let vals: Vec<f64> = args
        .iter()
        .map(|a| eval_f64_env(a, env, depth))
        .collect::<Option<_>>()?;
    let u = *vals.first()?;
    eval_trig_fn_f64(k, u).or_else(|| eval_other_fn_f64(k, &vals, u))
}

fn eval_trig_fn_f64(k: FuncKind, u: f64) -> Option<f64> {
    match k {
        FuncKind::Sin => Some(u.sin()),
        FuncKind::Cos => Some(u.cos()),
        FuncKind::Tan => (u.cos().abs() > POLE_TOL).then(|| u.sin() / u.cos()),
        FuncKind::Cot => (u.sin().abs() > POLE_TOL).then(|| u.cos() / u.sin()),
        FuncKind::Sec => (u.cos().abs() > POLE_TOL).then(|| 1.0 / u.cos()),
        FuncKind::Csc => (u.sin().abs() > POLE_TOL).then(|| 1.0 / u.sin()),
        FuncKind::Asin => (-1.0 - POLE_TOL..=1.0 + POLE_TOL)
            .contains(&u)
            .then(|| u.clamp(-1.0, 1.0).asin()),
        FuncKind::Acos => (-1.0 - POLE_TOL..=1.0 + POLE_TOL)
            .contains(&u)
            .then(|| u.clamp(-1.0, 1.0).acos()),
        FuncKind::Atan => Some(u.atan()),
        FuncKind::Acot => Some(core::f64::consts::FRAC_PI_2 - u.atan()),
        _ => None,
    }
}

fn eval_other_fn_f64(k: FuncKind, vals: &[f64], u: f64) -> Option<f64> {
    match k {
        FuncKind::Sqrt => (u >= -NONNEG_TOL).then(|| u.max(0.0).sqrt()),
        FuncKind::Abs => Some(u.abs()),
        FuncKind::Ln => (u > POLE_TOL).then(|| u.ln()),
        FuncKind::Log10 => (u > POLE_TOL).then(|| u.log10()),
        FuncKind::Log => {
            let b = *vals.get(1)?;
            (u > POLE_TOL && b > POLE_TOL && (b - 1.0).abs() > POLE_TOL).then(|| u.ln() / b.ln())
        }
        FuncKind::Root => {
            let rad = *vals.get(1)?;
            let deg = u.round() as i64;
            if deg < 2 || (u - deg as f64).abs() > POLE_TOL {
                return None;
            }
            if deg % 2 == 0 {
                (rad >= -NONNEG_TOL).then(|| rad.max(0.0).powf(1.0 / deg as f64))
            } else if rad < 0.0 {
                Some(-(-rad).powf(1.0 / deg as f64))
            } else {
                Some(rad.powf(1.0 / deg as f64))
            }
        }
        _ => None,
    }
}

pub(super) fn holds_f64(op: RelOp, l: f64, r: f64, tol: f64) -> bool {
    match op {
        RelOp::Lt => l < r - tol,
        RelOp::Le => l <= r + tol,
        RelOp::Gt => l > r + tol,
        RelOp::Ge => l >= r - tol,
        RelOp::Eq => (l - r).abs() <= tol,
        RelOp::Neq => (l - r).abs() > tol,
    }
}

/// Collects intrinsic real-domain guards matching `verify::domain_check`.
pub(super) fn intrinsic_domain(expr: &Expr) -> Domain {
    let mut dom = Domain::real();
    collect_guards(expr, &mut dom.constraints);
    dom
}

fn collect_guards(expr: &Expr, out: &mut BTreeSet<Constraint>) {
    match expr {
        Expr::Pow(b, e) => {
            add_pow_guards(b, e, out);
            collect_guards(b, out);
            collect_guards(e, out);
        }
        Expr::Func(k, args) => {
            add_func_guards(*k, args, out);
            args.iter().for_each(|a| collect_guards(a, out));
        }
        Expr::Add(xs) | Expr::Mul(xs) | Expr::System(xs) => {
            xs.iter().for_each(|x| collect_guards(x, out));
        }
        Expr::Rel(_, l, r) => {
            collect_guards(l, out);
            collect_guards(r, out);
        }
        _ => {}
    }
}

fn add_pow_guards(b: &Expr, e: &Expr, out: &mut BTreeSet<Constraint>) {
    let sym = !b.free_symbols().is_empty();
    let Some(r) = eval_const_rat(e) else {
        if sym || !const_known_pos(b) {
            out.insert(Constraint::positive(b.clone()));
        }
        return;
    };
    if !r.is_positive() && (sym || !const_known_nonzero(b)) {
        out.insert(Constraint::non_zero(b.clone()));
    }
    if r.denom().to_i64().is_some_and(|d| d % 2 == 0) && (sym || !const_known_nonneg(b)) {
        out.insert(Constraint::non_negative(b.clone()));
    }
}

fn const_known_pos(e: &Expr) -> bool {
    matches!(e, Expr::Const(MathConst::E | MathConst::Pi))
        || QuadSurd::try_from_expr(e)
            .ok()
            .flatten()
            .is_some_and(|q| q.sign_real().ok() == Some(Ordering::Greater))
}

fn const_known_nonneg(e: &Expr) -> bool {
    const_known_pos(e)
        || QuadSurd::try_from_expr(e)
            .ok()
            .flatten()
            .is_some_and(|q| q.sign_real().ok() != Some(Ordering::Less))
}

fn const_known_nonzero(e: &Expr) -> bool {
    matches!(e, Expr::Const(MathConst::E | MathConst::Pi))
        || QuadSurd::try_from_expr(e)
            .ok()
            .flatten()
            .is_some_and(|q| !q.is_zero())
}

fn add_func_guards(k: FuncKind, args: &[Expr], out: &mut BTreeSet<Constraint>) {
    match (k, args) {
        (FuncKind::Sqrt, [a]) if !a.free_symbols().is_empty() || !const_known_nonneg(a) => {
            out.insert(Constraint::non_negative(a.clone()));
        }
        (FuncKind::Root, [deg, a])
            if eval_const_rat(deg)
                .and_then(|r| r.is_integer().then(|| r.numer().to_i64()).flatten())
                .is_none_or(|d| d < 2 || d % 2 == 0)
                && (!a.free_symbols().is_empty() || !const_known_nonneg(a)) =>
        {
            out.insert(Constraint::non_negative(a.clone()));
        }
        (FuncKind::Ln | FuncKind::Log10, [a])
            if !a.free_symbols().is_empty() || !const_known_pos(a) =>
        {
            out.insert(Constraint::positive(a.clone()));
        }
        (FuncKind::Log, [a, b]) => add_log_guards(a, b, out),
        (FuncKind::Tan | FuncKind::Sec, [u]) if !u.free_symbols().is_empty() => {
            out.insert(Constraint::non_zero(Expr::func(
                FuncKind::Cos,
                vec![u.clone()],
            )));
        }
        (FuncKind::Cot | FuncKind::Csc, [u]) if !u.free_symbols().is_empty() => {
            out.insert(Constraint::non_zero(Expr::func(
                FuncKind::Sin,
                vec![u.clone()],
            )));
        }
        (FuncKind::Asin | FuncKind::Acos, [u]) if !u.free_symbols().is_empty() => {
            out.insert(Constraint::non_negative(Expr::add(vec![
                Expr::int(1),
                Expr::mul(vec![Expr::int(-1), Expr::pow(u.clone(), Expr::int(2))]),
            ])));
        }
        _ => {}
    }
}

fn add_log_guards(a: &Expr, b: &Expr, out: &mut BTreeSet<Constraint>) {
    if !a.free_symbols().is_empty() || !const_known_pos(a) {
        out.insert(Constraint::positive(a.clone()));
    }
    if matches!(b, Expr::Const(MathConst::E | MathConst::Pi)) {
        return;
    }
    if !b.free_symbols().is_empty() {
        out.insert(Constraint::positive(b.clone()));
        out.insert(Constraint::non_zero(Expr::add(vec![
            b.clone(),
            Expr::int(-1),
        ])));
        return;
    }
    match QuadSurd::try_from_expr(b).ok().flatten() {
        None => {
            out.insert(Constraint::positive(b.clone()));
            out.insert(Constraint::non_zero(Expr::add(vec![
                b.clone(),
                Expr::int(-1),
            ])));
        }
        Some(q) => {
            if q.sign_real().ok() != Some(Ordering::Greater) {
                out.insert(Constraint::positive(b.clone()));
            }
            if q == QuadSurd::from_rat(&Rat::one()) {
                out.insert(Constraint::non_zero(Expr::add(vec![
                    b.clone(),
                    Expr::int(-1),
                ])));
            }
        }
    }
}

pub(super) fn guards_hold_f64(guards: &BTreeSet<Constraint>, var: &SymbolId, x: f64) -> bool {
    let mut env = BTreeMap::new();
    env.insert(var.clone(), x);
    guards_hold_env(guards, &env)
}

pub(super) fn guards_hold_env(
    guards: &BTreeSet<Constraint>,
    env: &BTreeMap<SymbolId, f64>,
) -> bool {
    guards.iter().all(|g| match g {
        Constraint::NonZero(e) => eval_f64_env(e, env, 0).is_some_and(|v| v.abs() > POLE_TOL),
        Constraint::NonNegative(e) => eval_f64_env(e, env, 0).is_some_and(|v| v >= -NONNEG_TOL),
        Constraint::Positive(e) => eval_f64_env(e, env, 0).is_some_and(|v| v > POLE_TOL),
        Constraint::Negative(e) => eval_f64_env(e, env, 0).is_some_and(|v| v < -POLE_TOL),
        Constraint::Zero(e) => eval_f64_env(e, env, 0).is_some_and(|v| v.abs() <= EVAL_TOL),
    })
}
