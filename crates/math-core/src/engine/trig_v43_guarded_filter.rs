//! Periodic-family splitting, intrinsic domain guard collection, filtering,
//! and residue coalescing for guarded trigonometric equations.

#![forbid(unsafe_code)]

use std::collections::BTreeSet;

use crate::ast::{Constraint, Expr, FuncKind, MathConst, RelOp, SymbolId};
use crate::canon::canon;
use crate::num::{Int, Rat};

use super::super::exp_subst_common::eval_const_rat;
use super::super::trig_v43_guarded::pi_mul_expr;

const MAX_RESIDUES: usize = 64;
const MAX_SPLIT: i64 = 24;
const EVAL_TOL: f64 = 1e-8;
const POLE_TOL: f64 = 1e-10;

/// Computes the rational `pi`-multiple fundamental period of a pure trig expression.
pub(crate) fn compute_period_pi(expr: &Expr, var: &SymbolId) -> Option<Rat> {
    let mut ps = Vec::new();
    collect_periods(expr, var, &mut ps)?;
    let mut acc = ps.first()?.clone();
    for p in &ps[1..] {
        acc = lcm_rat(&acc, p)?;
    }
    (acc.is_positive() && acc <= Rat::from_i64(24)).then_some(acc)
}

fn collect_periods(e: &Expr, var: &SymbolId, out: &mut Vec<Rat>) -> Option<()> {
    use FuncKind::{Cos, Cot, Csc, Sec, Sin, Tan};
    match e {
        Expr::Symbol(s) if s == var => return None,
        Expr::Func(k @ (Sin | Cos | Tan | Cot | Sec | Csc), a)
            if a.len() == 1 && a[0].free_symbols().contains(var) =>
        {
            let sl = linear_slope(&a[0], var)?;
            if sl.is_zero() {
                return None;
            }
            let b = if matches!(k, Tan | Cot) {
                Rat::one()
            } else {
                Rat::from_i64(2)
            };
            let p = b.checked_div(&sl.abs()).ok()?;
            if !out.contains(&p) {
                out.push(p);
            }
            return Some(());
        }
        Expr::Add(xs) | Expr::Mul(xs) | Expr::Func(_, xs) => {
            xs.iter().try_for_each(|x| collect_periods(x, var, out))?;
        }
        Expr::Pow(a, b) | Expr::Rel(_, a, b) => {
            collect_periods(a, var, out)?;
            collect_periods(b, var, out)?;
        }
        _ => {}
    }
    Some(())
}

fn linear_slope(e: &Expr, var: &SymbolId) -> Option<Rat> {
    if !e.free_symbols().contains(var) {
        return Some(Rat::zero());
    }
    match e {
        Expr::Symbol(s) if s == var => Some(Rat::one()),
        Expr::Add(xs) => xs.iter().try_fold(Rat::zero(), |a, x| {
            a.checked_add(&linear_slope(x, var)?).ok()
        }),
        Expr::Mul(xs) => {
            let (mut c, mut seen) = (Rat::one(), false);
            for x in xs {
                if x.free_symbols().contains(var) && !seen {
                    seen = true;
                    c = c.checked_mul(&linear_slope(x, var)?).ok()?;
                } else if !x.free_symbols().contains(var) {
                    c = c.checked_mul(&eval_const_rat(x)?).ok()?;
                } else {
                    return None;
                }
            }
            seen.then_some(c)
        }
        _ => None,
    }
}

fn lcm_rat(a: &Rat, b: &Rat) -> Option<Rat> {
    let (n1, d1) = (a.numer().to_i64()?.abs(), a.denom().to_i64()?);
    let (n2, d2) = (b.numer().to_i64()?.abs(), b.denom().to_i64()?);
    if n1 == 0 || n2 == 0 {
        return None;
    }
    let gcd = |mut x: i64, mut y: i64| {
        while y != 0 {
            (x, y) = (y, x % y);
        }
        x
    };
    Rat::new(
        Int::from_i64((n1 / gcd(n1, n2)).checked_mul(n2)?),
        Int::from_i64(gcd(d1, d2).max(1)),
    )
    .ok()
}

/// Collects intrinsic real-domain guards matching `verify::domain_check`.
pub(crate) fn collect_intrinsic_guards(expr: &Expr, out: &mut BTreeSet<Constraint>) {
    match expr {
        Expr::Pow(b, e) => {
            if !b.free_symbols().is_empty() {
                if let Some(r) = eval_const_rat(e) {
                    if !r.is_positive() {
                        out.insert(Constraint::non_zero(b.as_ref().clone()));
                    }
                    if r.denom().to_i64().is_some_and(|d| d % 2 == 0) {
                        out.insert(Constraint::non_negative(b.as_ref().clone()));
                    }
                } else {
                    out.insert(Constraint::positive(b.as_ref().clone()));
                }
            }
            collect_intrinsic_guards(b, out);
            collect_intrinsic_guards(e, out);
        }
        Expr::Func(k, args) => {
            add_func_guards(*k, args, out);
            args.iter().for_each(|a| collect_intrinsic_guards(a, out));
        }
        Expr::Add(xs) | Expr::Mul(xs) => xs.iter().for_each(|x| collect_intrinsic_guards(x, out)),
        Expr::Rel(_, a, b) => {
            collect_intrinsic_guards(a, out);
            collect_intrinsic_guards(b, out);
        }
        _ => {}
    }
}

fn add_func_guards(k: FuncKind, args: &[Expr], out: &mut BTreeSet<Constraint>) {
    match (k, args) {
        (FuncKind::Sqrt, [a]) if !a.free_symbols().is_empty() => {
            out.insert(Constraint::non_negative(a.clone()));
        }
        (FuncKind::Root, [deg, a])
            if !a.free_symbols().is_empty()
                && eval_const_rat(deg)
                    .and_then(|r| r.is_integer().then(|| r.numer().to_i64()).flatten())
                    .is_none_or(|d| d < 2 || d % 2 == 0) =>
        {
            out.insert(Constraint::non_negative(a.clone()));
        }
        (FuncKind::Ln | FuncKind::Log10, [a]) if !a.free_symbols().is_empty() => {
            out.insert(Constraint::positive(a.clone()));
        }
        (FuncKind::Log, [a, b]) => {
            if !a.free_symbols().is_empty() {
                out.insert(Constraint::positive(a.clone()));
            }
            if !b.free_symbols().is_empty() {
                out.insert(Constraint::positive(b.clone()));
                out.insert(Constraint::non_zero(Expr::add(vec![
                    b.clone(),
                    Expr::int(-1),
                ])));
            }
        }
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
        _ => {}
    }
}

pub(crate) type FamilyPairs = Vec<(Expr, Expr)>;

/// Splits families modulo `lcm(period_pi, p_i)`, filters residues, and coalesces.
pub(crate) fn split_and_filter(
    input: &Expr,
    var: &SymbolId,
    raw: FamilyPairs,
    period_pi: &Rat,
    guards: &BTreeSet<Constraint>,
) -> Option<(FamilyPairs, FamilyPairs)> {
    let (mut parsed, mut m_pi) = (Vec::with_capacity(raw.len()), period_pi.clone());
    for (base, period) in raw {
        let p_pi = expr_pi_multiple(&period)?;
        if !p_pi.is_positive() {
            return None;
        }
        m_pi = lcm_rat(&m_pi, &p_pi)?;
        parsed.push((base, p_pi));
    }
    let m_val = rat_f64(&m_pi)? * core::f64::consts::PI;
    let mut unique: Vec<(Expr, f64)> = Vec::new();
    for (base, p_pi) in parsed {
        let ratio = m_pi.checked_div(&p_pi).ok()?;
        let n = ratio
            .is_integer()
            .then(|| ratio.numer().to_i64())
            .flatten()?;
        if !(1..=MAX_SPLIT).contains(&n) {
            return None;
        }
        for r in 0..n {
            let cand = norm_res(&base, &p_pi.checked_mul(&Rat::from_i64(r)).ok()?, &m_pi)?;
            let mut val = eval_f64(&cand, var, 0.0)?.rem_euclid(m_val);
            if (val - m_val).abs() < EVAL_TOL {
                val = 0.0;
            }
            if !unique.iter().any(|(_, v)| (v - val).abs() < 1e-6) {
                if unique.len() >= MAX_RESIDUES {
                    return None;
                }
                unique.push((cand, val));
            }
        }
    }
    let (kept_r, disc_r): (Vec<_>, Vec<_>) = unique
        .into_iter()
        .partition(|(_, v)| residue_ok(input, var, *v, guards));
    Some((
        coalesce(kept_r, &m_pi, m_val),
        coalesce(disc_r, &m_pi, m_val),
    ))
}

fn norm_res(base: &Expr, shift: &Rat, m_pi: &Rat) -> Option<Expr> {
    if let Some(b_pi) = expr_pi_multiple(base) {
        let ratio = b_pi.checked_add(shift).ok()?.checked_div(m_pi).ok()?;
        let rem = ratio.numer().checked_rem_euclid(&ratio.denom()).ok()?;
        let scaled = m_pi.checked_mul(&Rat::new(rem, ratio.denom()).ok()?).ok()?;
        return Some(pi_mul_expr(&scaled));
    }
    let raw = if shift.is_zero() {
        base.clone()
    } else {
        Expr::add(vec![base.clone(), pi_mul_expr(shift)])
    };
    Some(canon(&raw).unwrap_or(raw))
}

fn coalesce(mut items: Vec<(Expr, f64)>, m_pi: &Rat, m_val: f64) -> Vec<(Expr, Expr)> {
    items.sort_by(|a, b| a.1.total_cmp(&b.1).then_with(|| a.0.cmp(&b.0)));
    let (mut used, mut out) = (vec![false; items.len()], Vec::new());
    for i in 0..items.len() {
        if used[i] {
            continue;
        }
        let mut merged = false;
        for d in [8i64, 6, 4, 3, 2] {
            let step = m_val / (d as f64);
            let mut idxs = vec![i];
            for k in 1..d {
                let t = (items[i].1 + (k as f64) * step).rem_euclid(m_val);
                let Some(j) = (0..items.len()).find(|&j| {
                    let df = (items[j].1 - t).abs();
                    !used[j] && (df < 1e-6 || (m_val - df).abs() < 1e-6)
                }) else {
                    break;
                };
                idxs.push(j);
            }
            if idxs.len() == d as usize
                && let Ok(sub_p) = m_pi.checked_div(&Rat::from_i64(d))
            {
                idxs.into_iter().for_each(|idx| used[idx] = true);
                out.push((items[i].0.clone(), pi_mul_expr(&sub_p)));
                merged = true;
                break;
            }
        }
        if !merged {
            used[i] = true;
            out.push((items[i].0.clone(), pi_mul_expr(m_pi)));
        }
    }
    out
}

fn residue_ok(input: &Expr, var: &SymbolId, x: f64, guards: &BTreeSet<Constraint>) -> bool {
    let g_ok = guards.iter().all(|g| match g {
        Constraint::NonZero(e) => eval_f64(e, var, x).is_some_and(|v| v.abs() > POLE_TOL),
        Constraint::NonNegative(e) => eval_f64(e, var, x).is_some_and(|v| v >= -EVAL_TOL),
        Constraint::Positive(e) => eval_f64(e, var, x).is_some_and(|v| v > POLE_TOL),
        Constraint::Negative(e) => eval_f64(e, var, x).is_some_and(|v| v < -POLE_TOL),
        Constraint::Zero(e) => eval_f64(e, var, x).is_some_and(|v| v.abs() <= EVAL_TOL),
    });
    matches!(input, Expr::Rel(RelOp::Eq, l, r) if g_ok && eval_f64(l, var, x)
        .zip(eval_f64(r, var, x))
        .is_some_and(|(a, b)| (a - b).abs() <= EVAL_TOL))
}

fn expr_pi_multiple(expr: &Expr) -> Option<Rat> {
    if matches!(expr, Expr::Const(MathConst::Pi)) {
        return Some(Rat::one());
    }
    if let Some(r) = eval_const_rat(expr) {
        return r.is_zero().then(Rat::zero);
    }
    match expr {
        Expr::Add(xs) => xs.iter().try_fold(Rat::zero(), |a, x| {
            a.checked_add(&expr_pi_multiple(x)?).ok()
        }),
        Expr::Mul(xs) => {
            let (mut c, mut seen) = (Rat::one(), false);
            for x in xs {
                if matches!(x, Expr::Const(MathConst::Pi)) && !seen {
                    seen = true;
                } else {
                    c = c.checked_mul(&eval_const_rat(x)?).ok()?;
                }
            }
            seen.then_some(c)
        }
        _ => None,
    }
}

fn rat_f64(r: &Rat) -> Option<f64> {
    let d = r.denom().to_i64()? as f64;
    (d != 0.0).then_some(r.numer().to_i64()? as f64 / d)
}

fn eval_f64(e: &Expr, var: &SymbolId, x: f64) -> Option<f64> {
    let val = match e {
        Expr::Int(v) => v.to_i64()? as f64,
        Expr::Rat(r) => rat_f64(r)?,
        Expr::Const(MathConst::Pi) => core::f64::consts::PI,
        Expr::Const(MathConst::E) => core::f64::consts::E,
        Expr::Symbol(s) if s == var => x,
        Expr::Add(xs) => xs
            .iter()
            .try_fold(0.0, |a, i| Some(a + eval_f64(i, var, x)?))?,
        Expr::Mul(xs) => xs
            .iter()
            .try_fold(1.0, |a, i| Some(a * eval_f64(i, var, x)?))?,
        Expr::Pow(b, p) => {
            let (bv, ev) = (eval_f64(b, var, x)?, eval_f64(p, var, x)?);
            if bv.abs() <= POLE_TOL && ev <= 0.0 {
                return None;
            }
            if bv >= 0.0 {
                bv.powf(ev)
            } else {
                let r = ev.round();
                if (ev - r).abs() > POLE_TOL {
                    return None;
                }
                let m = bv.abs().powf(r);
                if (r as i64) % 2 == 0 { m } else { -m }
            }
        }
        Expr::Func(k, a) => eval_fn_f64(*k, a, var, x)?,
        _ => return None,
    };
    val.is_finite().then_some(val)
}

fn eval_fn_f64(k: FuncKind, a: &[Expr], var: &SymbolId, x: f64) -> Option<f64> {
    let u = eval_f64(a.first()?, var, x)?;
    match k {
        FuncKind::Sqrt => (u >= -EVAL_TOL).then(|| if u <= 1e-12 { 0.0 } else { u.sqrt() }),
        FuncKind::Abs => Some(u.abs()),
        FuncKind::Sin => Some(u.sin()),
        FuncKind::Cos => Some(u.cos()),
        FuncKind::Tan => (u.cos().abs() > POLE_TOL).then(|| u.sin() / u.cos()),
        FuncKind::Cot => (u.sin().abs() > POLE_TOL).then(|| u.cos() / u.sin()),
        FuncKind::Sec => (u.cos().abs() > POLE_TOL).then(|| 1.0 / u.cos()),
        FuncKind::Csc => (u.sin().abs() > POLE_TOL).then(|| 1.0 / u.sin()),
        FuncKind::Asin => ((-1.0 - EVAL_TOL)..=(1.0 + EVAL_TOL))
            .contains(&u)
            .then(|| u.clamp(-1.0, 1.0).asin()),
        FuncKind::Acos => ((-1.0 - EVAL_TOL)..=(1.0 + EVAL_TOL))
            .contains(&u)
            .then(|| u.clamp(-1.0, 1.0).acos()),
        FuncKind::Atan => Some(u.atan()),
        FuncKind::Acot => Some(core::f64::consts::FRAC_PI_2 - u.atan()),
        FuncKind::Ln => (u > POLE_TOL).then(|| u.ln()),
        FuncKind::Log10 => (u > POLE_TOL).then(|| u.log10()),
        FuncKind::Log => {
            let b = eval_f64(a.get(1)?, var, x)?;
            (u > POLE_TOL && b > POLE_TOL && (b - 1.0).abs() > POLE_TOL).then(|| u.ln() / b.ln())
        }
        _ => None,
    }
}
