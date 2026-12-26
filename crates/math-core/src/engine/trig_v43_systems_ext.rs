//! Shared types, substitution, `pi`-multiple, and exact `QuadSurd` helpers for
//! multivariable trigonometric systems.

#![forbid(unsafe_code)]

use core::cmp::Ordering;
use std::collections::BTreeMap;

use crate::ast::{Expr, FuncKind, MathConst, RelOp, SymbolId};
use crate::canon::surd::QuadSurd;
use crate::canon::{canon, canon_expand};
use crate::num::{Int, Rat};

use super::super::m3_trig_eq_forms::{flatten_add, split_coefficient};
use super::super::m3_trig_eq_values;
use super::super::poly_extract::rat_expr;

pub(super) type Tuple = BTreeMap<SymbolId, Expr>;

#[derive(Debug)]
pub(super) enum TrigOutcome {
    Tuples(Vec<Tuple>, &'static str),
    NoSolution(&'static str),
}

#[derive(Clone, Debug)]
pub(super) enum UnivarSol {
    Periodic { base: Expr, period: Expr },
    Finite(Expr),
}

pub(super) fn fresh_params(problem: &Expr, count: usize) -> Vec<SymbolId> {
    let used = problem.free_symbols();
    let pool = ["k", "m", "n", "k_1", "k_2", "k_3"];
    pool.iter()
        .map(|s| SymbolId::new(*s))
        .filter(|sym| !used.contains(sym))
        .take(count)
        .collect()
}

pub(super) fn sub_var(expr: &Expr, var: &SymbolId, val: &Expr) -> Expr {
    let mut map = BTreeMap::new();
    map.insert(var.clone(), val.clone());
    sub_map(expr, &map)
}

pub(super) fn sub_map(expr: &Expr, map: &BTreeMap<SymbolId, Expr>) -> Expr {
    match expr {
        Expr::Symbol(s) => map.get(s).cloned().unwrap_or_else(|| expr.clone()),
        Expr::Add(xs) => Expr::add(xs.iter().map(|e| sub_map(e, map)).collect()),
        Expr::Mul(xs) => Expr::mul(xs.iter().map(|e| sub_map(e, map)).collect()),
        Expr::Pow(b, e) => Expr::pow(sub_map(b, map), sub_map(e, map)),
        Expr::Func(k, xs) => Expr::func(*k, xs.iter().map(|e| sub_map(e, map)).collect()),
        Expr::Rel(op, l, r) => Expr::rel(*op, sub_map(l, map), sub_map(r, map)),
        other => other.clone(),
    }
}

pub(super) fn replace_expr(expr: &Expr, target: &Expr, with: &Expr) -> Expr {
    if expr == target {
        return with.clone();
    }
    match expr {
        Expr::Add(xs) => Expr::add(xs.iter().map(|e| replace_expr(e, target, with)).collect()),
        Expr::Mul(xs) => Expr::mul(xs.iter().map(|e| replace_expr(e, target, with)).collect()),
        Expr::Pow(b, e) => Expr::pow(replace_expr(b, target, with), replace_expr(e, target, with)),
        Expr::Func(k, xs) => Expr::func(
            *k,
            xs.iter().map(|e| replace_expr(e, target, with)).collect(),
        ),
        Expr::Rel(op, l, r) => Expr::rel(
            *op,
            replace_expr(l, target, with),
            replace_expr(r, target, with),
        ),
        other => other.clone(),
    }
}

pub(super) fn pi_expr(r: &Rat) -> Expr {
    if r.is_zero() {
        Expr::int(0)
    } else if r.is_one() {
        Expr::constant(MathConst::Pi)
    } else {
        Expr::mul(vec![rat_expr(r), Expr::constant(MathConst::Pi)])
    }
}

pub(super) fn pi_multiple(expr: &Expr) -> Option<Rat> {
    let norm = canon(expr).ok()?;
    if matches!(norm, Expr::Const(MathConst::Pi)) {
        return Some(Rat::one());
    }
    if let Some(r) = crate::canon::eval::as_rat(&norm) {
        return r.is_zero().then_some(Rat::zero());
    }
    let Expr::Mul(items) = norm else {
        return None;
    };
    let (mut coeff, mut has_pi) = (Rat::one(), false);
    for item in items {
        if matches!(item, Expr::Const(MathConst::Pi)) && !has_pi {
            has_pi = true;
        } else {
            let r = crate::canon::eval::as_rat(&item)?;
            coeff = coeff.checked_mul(&r).ok()?;
        }
    }
    has_pi.then_some(coeff)
}

pub(super) fn linear_2var(expr: &Expr, x: &SymbolId, y: &SymbolId) -> Option<(Rat, Rat, Expr)> {
    let expanded = canon_expand(expr).ok()?;
    let (mut a, mut b) = (Rat::zero(), Rat::zero());
    let mut rest = Vec::new();
    for term in flatten_add(&expanded) {
        let syms = term.free_symbols();
        if !syms.contains(x) && !syms.contains(y) {
            rest.push(term);
            continue;
        }
        let (coeff, core) = split_coefficient(&term);
        if !coeff.b().is_zero() {
            return None;
        }
        if core == Expr::Symbol(x.clone()) {
            a = a.checked_add(coeff.a()).ok()?;
        } else if core == Expr::Symbol(y.clone()) {
            b = b.checked_add(coeff.a()).ok()?;
        } else {
            return None;
        }
    }
    let shift = if rest.is_empty() {
        Expr::int(0)
    } else {
        canon(&Expr::add(rest)).ok()?
    };
    Some((a, b, shift))
}

pub(super) fn sqrt_surd(val: &QuadSurd) -> Option<QuadSurd> {
    if val.sign_real().ok()? == Ordering::Less {
        return None;
    }
    if val.is_zero() {
        return Some(QuadSurd::from_rat(&Rat::zero()));
    }
    if val.b().is_zero() {
        return QuadSurd::from_sqrt_rat(val.a()).ok();
    }
    let b2d = val
        .b()
        .checked_mul(val.b())
        .ok()?
        .checked_mul(&Rat::from_int(val.d().clone()))
        .ok()?;
    let norm = val.a().checked_mul(val.a()).ok()?.checked_sub(&b2d).ok()?;
    let m = exact_rat_sqrt(&norm)?;
    let two = Rat::from_i64(2);
    for cand in [
        val.a().checked_add(&m).ok()?.checked_div(&two).ok()?,
        val.a().checked_sub(&m).ok()?.checked_div(&two).ok()?,
    ] {
        if let Some(p) = exact_rat_sqrt(&cand)
            && !p.is_zero()
        {
            let q = val.b().checked_div(&p.checked_mul(&two).ok()?).ok()?;
            let s = QuadSurd::new(p, q, val.d().clone()).ok()?;
            if s.sign_real().ok()? != Ordering::Less {
                return Some(s);
            }
            return QuadSurd::from_rat(&Rat::zero()).checked_sub(&s).ok();
        }
    }
    None
}

fn exact_rat_sqrt(r: &Rat) -> Option<Rat> {
    if r.is_negative() {
        return None;
    }
    if r.is_zero() {
        return Some(Rat::zero());
    }
    let s = QuadSurd::from_sqrt_rat(r).ok()?;
    s.b().is_zero().then(|| s.a().clone())
}

pub(super) fn solve_quad_expr(a: &QuadSurd, b: &QuadSurd, c: &QuadSurd) -> Option<Vec<Expr>> {
    let zero = QuadSurd::from_rat(&Rat::zero());
    if a.is_zero() {
        if b.is_zero() {
            return c.is_zero().then(Vec::new);
        }
        let r = zero.checked_sub(c).ok()?.checked_div(b).ok()?;
        return Some(vec![canon(&r.to_expr()).ok()?]);
    }
    let four = QuadSurd::from_rat(&Rat::from_i64(4));
    let two_a = a.checked_mul(&QuadSurd::from_rat(&Rat::from_i64(2))).ok()?;
    let disc = b
        .checked_mul(b)
        .ok()?
        .checked_sub(&four.checked_mul(a).ok()?.checked_mul(c).ok()?)
        .ok()?;
    match disc.sign_real().ok()? {
        Ordering::Less => Some(Vec::new()),
        Ordering::Equal => {
            let r = zero.checked_sub(b).ok()?.checked_div(&two_a).ok()?;
            Some(vec![canon(&r.to_expr()).ok()?])
        }
        Ordering::Greater => solve_pos_disc(&zero, b, &two_a, &disc),
    }
}

fn solve_pos_disc(
    zero: &QuadSurd,
    b: &QuadSurd,
    two_a: &QuadSurd,
    disc: &QuadSurd,
) -> Option<Vec<Expr>> {
    if let Some(sd) = sqrt_surd(disc)
        && let (Ok(n1), Ok(n2)) = (
            zero.checked_sub(b).and_then(|nb| nb.checked_add(&sd)),
            zero.checked_sub(b).and_then(|nb| nb.checked_sub(&sd)),
        )
        && let (Ok(r1), Ok(r2)) = (n1.checked_div(two_a), n2.checked_div(two_a))
    {
        return Some(vec![canon(&r1.to_expr()).ok()?, canon(&r2.to_expr()).ok()?]);
    }
    let nb = zero.checked_sub(b).ok()?.to_expr();
    let sd = Expr::func(FuncKind::Sqrt, vec![disc.to_expr()]);
    let inv = Expr::pow(two_a.to_expr(), Expr::int(-1));
    let r1 = canon(&Expr::mul(vec![
        Expr::add(vec![nb.clone(), sd.clone()]),
        inv.clone(),
    ]))
    .ok()?;
    let r2 = canon(&Expr::mul(vec![
        Expr::add(vec![nb, Expr::mul(vec![Expr::int(-1), sd])]),
        inv,
    ]))
    .ok()?;
    Some(vec![r1, r2])
}

/// Unique angle `theta in (-pi, pi]` with `sin(theta) = s, cos(theta) = c`.
pub(super) fn atan2_exact(s: &QuadSurd, c: &QuadSurd) -> Option<Expr> {
    let pi = Expr::constant(MathConst::Pi);
    let neg_s = QuadSurd::from_rat(&Rat::zero()).checked_sub(s).ok()?;
    match c.sign_real().ok()? {
        Ordering::Greater => Some(m3_trig_eq_values::principal_angle(FuncKind::Sin, s)),
        Ordering::Equal => match s.sign_real().ok()? {
            Ordering::Greater => Some(pi_expr(&Rat::new(Int::one(), Int::from_i64(2)).ok()?)),
            Ordering::Less => Some(pi_expr(
                &Rat::new(Int::from_i64(-1), Int::from_i64(2)).ok()?,
            )),
            Ordering::Equal => None,
        },
        Ordering::Less => {
            let alpha = m3_trig_eq_values::principal_angle(FuncKind::Sin, &neg_s);
            let shifted = match s.sign_real().ok()? {
                Ordering::Less => Expr::add(vec![Expr::mul(vec![Expr::int(-1), pi]), alpha]),
                _ => Expr::add(vec![pi, alpha]),
            };
            canon(&shifted).ok()
        }
    }
}

pub(super) fn extract_quad_coeffs(
    expr: &Expr,
    var: &SymbolId,
) -> Option<(QuadSurd, QuadSurd, QuadSurd)> {
    let z = QuadSurd::from_rat(&Rat::zero());
    let (mut a, mut b, mut c) = (z.clone(), z.clone(), z);
    let sq = Expr::pow(Expr::Symbol(var.clone()), Expr::int(2));
    for term in flatten_add(expr) {
        let (k, core) = split_coefficient(&term);
        if core == Expr::int(1) {
            c = c.checked_add(&k).ok()?;
        } else if core == Expr::Symbol(var.clone()) {
            b = b.checked_add(&k).ok()?;
        } else if core == sq {
            a = a.checked_add(&k).ok()?;
        } else {
            return None;
        }
    }
    Some((a, b, c))
}

const NUM_TOL: f64 = 1e-9;

pub(super) fn eval_f64(expr: &Expr) -> Option<f64> {
    eval_f64_depth(expr, 0)
}

fn eval_f64_depth(expr: &Expr, depth: usize) -> Option<f64> {
    if depth > 64 {
        return None;
    }
    let next = depth + 1;
    let val = match expr {
        Expr::Int(i) => i
            .to_i64()
            .map(|v| v as f64)
            .or_else(|| i.to_string().parse().ok())?,
        Expr::Rat(r) => {
            let n: f64 = r.numer().to_string().parse().ok()?;
            let d: f64 = r.denom().to_string().parse().ok()?;
            n / d
        }
        Expr::Const(MathConst::Pi) => core::f64::consts::PI,
        Expr::Const(MathConst::E) => core::f64::consts::E,
        Expr::Add(xs) => xs
            .iter()
            .try_fold(0.0, |a, x| Some(a + eval_f64_depth(x, next)?))?,
        Expr::Mul(xs) => xs
            .iter()
            .try_fold(1.0, |a, x| Some(a * eval_f64_depth(x, next)?))?,
        Expr::Pow(b, e) => eval_f64_depth(b, next)?.powf(eval_f64_depth(e, next)?),
        Expr::Func(k, a) if a.len() == 1 => eval_func_f64(*k, eval_f64_depth(&a[0], next)?)?,
        _ => return None,
    };
    (val.is_finite() && val.abs() < 1e100).then_some(val)
}

fn eval_func_f64(k: FuncKind, x: f64) -> Option<f64> {
    Some(match k {
        FuncKind::Sin => x.sin(),
        FuncKind::Cos => x.cos(),
        FuncKind::Tan => x.tan(),
        FuncKind::Cot => 1.0 / x.tan(),
        FuncKind::Sec => 1.0 / x.cos(),
        FuncKind::Csc => 1.0 / x.sin(),
        FuncKind::Asin => x.asin(),
        FuncKind::Acos => x.acos(),
        FuncKind::Atan => x.atan(),
        FuncKind::Acot => core::f64::consts::FRAC_PI_2 - x.atan(),
        FuncKind::Sqrt => {
            if x < -NUM_TOL {
                return None;
            }
            x.max(0.0).sqrt()
        }
        FuncKind::Abs => x.abs(),
        _ => return None,
    })
}

pub(super) fn point_satisfies_all(pt: &Tuple, ineqs: &[Expr], extra_guards: &[Expr]) -> bool {
    for ineq in ineqs {
        let Expr::Rel(op, l, r) = ineq else {
            return false;
        };
        if !rel_holds(*op, &sub_map(l, pt), &sub_map(r, pt)) {
            return false;
        }
    }
    extra_guards
        .iter()
        .all(|g| rel_holds(RelOp::Gt, &sub_map(g, pt), &Expr::int(0)))
}

fn rel_holds(op: RelOp, l: &Expr, r: &Expr) -> bool {
    if let (Ok(cl), Ok(cr)) = (canon(l), canon(r))
        && let Some(ord) = crate::verify::compare_verify::prove_real_ordering(&cl, &cr, 0)
    {
        return match op {
            RelOp::Lt => ord == Ordering::Less,
            RelOp::Le => ord != Ordering::Greater,
            RelOp::Gt => ord == Ordering::Greater,
            RelOp::Ge => ord != Ordering::Less,
            RelOp::Eq => ord == Ordering::Equal,
            RelOp::Neq => ord != Ordering::Equal,
        };
    }
    let (Some(lv), Some(rv)) = (eval_f64(l), eval_f64(r)) else {
        return false;
    };
    match op {
        RelOp::Lt => lv < rv - NUM_TOL,
        RelOp::Le => lv <= rv + NUM_TOL,
        RelOp::Gt => lv > rv + NUM_TOL,
        RelOp::Ge => lv >= rv - NUM_TOL,
        RelOp::Eq => (lv - rv).abs() <= NUM_TOL,
        RelOp::Neq => (lv - rv).abs() > NUM_TOL,
    }
}
