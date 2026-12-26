//! Shared period, angle, constant-folding, and AST utilities for extended trig solving.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use crate::ast::{Expr, FuncKind, MathConst, SymbolId};
use crate::canon::{canon, canon_expand};
use crate::num::Rat;

use super::super::poly_extract::rat_expr;
pub(super) use super::fold::{fold_trig_consts, simplify_trig_identities};

pub(super) const EVAL_TOL: f64 = 1e-8;
pub(super) const POLE_TOL: f64 = 1e-10;

/// Fundamental period unit: either `r * pi` or rational `r` (`r > 0`).
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum PeriodUnit {
    Pi(Rat),
    Rat(Rat),
}

/// Affine angle `slope * var + shift`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct AngleLin {
    pub(super) slope: PeriodUnit,
    pub(super) shift: Expr,
}

/// One periodic solution branch `base + period * k`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct Family {
    pub(super) base: Expr,
    pub(super) period: PeriodUnit,
}

/// Evaluates a rational-only constant expression (integers, rationals, `+`, `*`, integer powers).
pub(super) fn eval_const_rat(expr: &Expr) -> Option<Rat> {
    match expr {
        Expr::Int(v) => Some(Rat::from_int(v.clone())),
        Expr::Rat(r) => Some(r.clone()),
        Expr::Add(xs) => xs
            .iter()
            .try_fold(Rat::zero(), |a, x| a.checked_add(&eval_const_rat(x)?).ok()),
        Expr::Mul(xs) => xs
            .iter()
            .try_fold(Rat::one(), |a, x| a.checked_mul(&eval_const_rat(x)?).ok()),
        Expr::Pow(b, e) => {
            let Expr::Int(k) = e.as_ref() else {
                return None;
            };
            let exp = i32::try_from(k.to_i64()?).ok()?;
            (-8..=8)
                .contains(&exp)
                .then(|| eval_const_rat(b)?.checked_pow(exp).ok())
                .flatten()
        }
        _ => None,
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

pub(super) fn period_expr(p: &PeriodUnit) -> Expr {
    match p {
        PeriodUnit::Pi(r) => pi_expr(r),
        PeriodUnit::Rat(r) => rat_expr(r),
    }
}

pub(super) fn period_f64(p: &PeriodUnit) -> Option<f64> {
    match p {
        PeriodUnit::Pi(r) => rat_f64(r).map(|v| v * core::f64::consts::PI),
        PeriodUnit::Rat(r) => rat_f64(r),
    }
}

pub(super) fn rat_f64(r: &Rat) -> Option<f64> {
    let n: f64 = r.numer().to_string().parse().ok()?;
    let d: f64 = r.denom().to_string().parse().ok()?;
    (d != 0.0 && (n / d).is_finite()).then_some(n / d)
}

pub(super) fn neg_expr(e: Expr) -> Expr {
    Expr::mul(vec![Expr::int(-1), e])
}

pub(super) fn diff_expr(l: &Expr, r: &Expr) -> Expr {
    Expr::add(vec![l.clone(), neg_expr(r.clone())])
}

pub(super) fn sum_expr(mut items: Vec<Expr>) -> Expr {
    match items.len() {
        0 => Expr::int(0),
        1 => items.remove(0),
        _ => Expr::add(items),
    }
}

pub(super) fn prod_expr(mut items: Vec<Expr>) -> Expr {
    match items.len() {
        0 => Expr::int(1),
        1 => items.remove(0),
        _ => Expr::mul(items),
    }
}

pub(super) fn flatten_add(expr: &Expr, out: &mut Vec<Expr>) {
    match expr {
        Expr::Add(xs) => xs.iter().for_each(|x| flatten_add(x, out)),
        other => out.push(other.clone()),
    }
}

pub(super) fn flatten_mul(expr: &Expr, out: &mut Vec<Expr>) {
    match expr {
        Expr::Mul(xs) => xs.iter().for_each(|x| flatten_mul(x, out)),
        other => out.push(other.clone()),
    }
}

pub(super) fn is_circ(k: FuncKind) -> bool {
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

pub(super) fn has_trig_or_inv(e: &Expr) -> bool {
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
    own || e.any_child(has_trig_or_inv)
}

pub(super) fn has_var_trig(e: &Expr, var: &SymbolId) -> bool {
    let own = matches!(
        e,
        Expr::Func(k, a) if is_circ(*k) && a.iter().any(|x| x.free_symbols().contains(var))
    );
    own || e.any_child(|c| has_var_trig(c, var))
}

pub(super) fn map_expr(e: &Expr, f: &mut impl FnMut(&Expr) -> Option<Expr>) -> Expr {
    if let Some(rw) = f(e) {
        return rw;
    }
    match e {
        Expr::Add(xs) => Expr::add(xs.iter().map(|x| map_expr(x, f)).collect()),
        Expr::Mul(xs) => Expr::mul(xs.iter().map(|x| map_expr(x, f)).collect()),
        Expr::Pow(b, ex) => Expr::pow(map_expr(b, f), map_expr(ex, f)),
        Expr::Func(k, a) => Expr::func(*k, a.iter().map(|x| map_expr(x, f)).collect()),
        Expr::Rel(op, l, r) => Expr::rel(*op, map_expr(l, f), map_expr(r, f)),
        Expr::System(xs) => Expr::system(xs.iter().map(|x| map_expr(x, f)).collect()),
        _ => e.clone(),
    }
}

pub(super) fn sub_var(expr: &Expr, var: &SymbolId, val: &Expr) -> Expr {
    let mut map = BTreeMap::new();
    map.insert(var.clone(), val.clone());
    sub_map(expr, &map)
}

fn sub_map(expr: &Expr, map: &BTreeMap<SymbolId, Expr>) -> Expr {
    map_expr(expr, &mut |e| match e {
        Expr::Symbol(s) => map.get(s).cloned(),
        _ => None,
    })
}

pub(super) fn fresh_param(base: &str, problem: &Expr) -> SymbolId {
    let used = problem.free_symbols();
    let mut name = base.to_owned();
    while used.contains(&SymbolId::new(&name)) {
        name.push('1');
    }
    SymbolId::new(name)
}

pub(super) fn fresh_params(problem: &Expr, count: usize) -> Vec<SymbolId> {
    let used = problem.free_symbols();
    ["k", "m", "n", "k_1", "k_2", "k_3"]
        .iter()
        .map(|s| SymbolId::new(*s))
        .filter(|sym| !used.contains(sym))
        .take(count)
        .collect()
}

/// Parses `r * pi` for rational `r`.
pub(super) fn pi_multiple(expr: &Expr) -> Option<Rat> {
    let norm = canon(expr).ok()?;
    if matches!(norm, Expr::Const(MathConst::Pi)) {
        return Some(Rat::one());
    }
    if let Some(r) = eval_const_rat(&norm) {
        return r.is_zero().then_some(Rat::zero());
    }
    let Expr::Mul(items) = norm else {
        return None;
    };
    let (mut coeff, mut seen_pi) = (Rat::one(), false);
    for item in items {
        if matches!(item, Expr::Const(MathConst::Pi)) && !seen_pi {
            seen_pi = true;
        } else {
            coeff = coeff.checked_mul(&eval_const_rat(&item)?).ok()?;
        }
    }
    seen_pi.then_some(coeff)
}

/// Parses `(k or k*pi) * var + shift` with nonzero rational `k`.
pub(super) fn linear_angle(expr: &Expr, var: &SymbolId) -> Option<AngleLin> {
    let expanded = canon_expand(&fold_trig_consts(expr)).ok()?;
    let mut terms = Vec::new();
    flatten_add(&expanded, &mut terms);
    let (mut k_rat, mut k_pi, mut rest) = (Rat::zero(), Rat::zero(), Vec::new());
    for t in terms {
        if !t.free_symbols().contains(var) {
            rest.push(t);
            continue;
        }
        let (cr, cp) = extract_var_coeff(&t, var)?;
        k_rat = k_rat.checked_add(&cr).ok()?;
        k_pi = k_pi.checked_add(&cp).ok()?;
    }
    let slope = match (!k_rat.is_zero(), !k_pi.is_zero()) {
        (true, false) => PeriodUnit::Rat(k_rat),
        (false, true) => PeriodUnit::Pi(k_pi),
        _ => return None,
    };
    let shift = canon(&sum_expr(rest)).ok()?;
    Some(AngleLin { slope, shift })
}

fn extract_var_coeff(term: &Expr, var: &SymbolId) -> Option<(Rat, Rat)> {
    let mut factors = Vec::new();
    flatten_mul(term, &mut factors);
    let (mut coeff, mut seen_var, mut seen_pi) = (Rat::one(), false, false);
    for f in factors {
        match f {
            Expr::Symbol(s) if s == *var && !seen_var => seen_var = true,
            Expr::Const(MathConst::Pi) if !seen_pi => seen_pi = true,
            other => coeff = coeff.checked_mul(&eval_const_rat(&other)?).ok()?,
        }
    }
    seen_var.then(|| {
        if seen_pi {
            (Rat::zero(), coeff)
        } else {
            (coeff, Rat::zero())
        }
    })
}

fn lcm_rat(a: &Rat, b: &Rat) -> Option<Rat> {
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

pub(super) fn lcm_period(a: &PeriodUnit, b: &PeriodUnit) -> Option<PeriodUnit> {
    match (a, b) {
        (PeriodUnit::Pi(x), PeriodUnit::Pi(y)) => lcm_rat(x, y).map(PeriodUnit::Pi),
        (PeriodUnit::Rat(x), PeriodUnit::Rat(y)) => lcm_rat(x, y).map(PeriodUnit::Rat),
        _ => None,
    }
}

/// Computes the fundamental period of a purely periodic trig expression in `var`.
pub(super) fn compute_period(expr: &Expr, var: &SymbolId) -> Option<PeriodUnit> {
    if !expr.free_symbols().contains(var) {
        return None;
    }
    match expr {
        Expr::Func(k, args) if args.len() == 1 && is_circ(*k) => {
            let lin = linear_angle(&args[0], var)?;
            let unit = if matches!(k, FuncKind::Tan | FuncKind::Cot) {
                Rat::one()
            } else {
                Rat::from_i64(2)
            };
            Some(match lin.slope {
                PeriodUnit::Rat(s) => PeriodUnit::Pi(unit.checked_div(&s.abs()).ok()?),
                PeriodUnit::Pi(s) => PeriodUnit::Rat(unit.checked_div(&s.abs()).ok()?),
            })
        }
        Expr::Add(xs) | Expr::Mul(xs) | Expr::Func(_, xs) | Expr::System(xs) => {
            fold_periods(xs.iter(), var)
        }
        Expr::Pow(a, b) | Expr::Rel(_, a, b) => fold_periods([a.as_ref(), b.as_ref()], var),
        _ => None,
    }
}

fn fold_periods<'a>(
    items: impl IntoIterator<Item = &'a Expr>,
    var: &SymbolId,
) -> Option<PeriodUnit> {
    items
        .into_iter()
        .filter(|e| e.free_symbols().contains(var))
        .try_fold(None, |acc, e| {
            let p = compute_period(e, var)?;
            Some(match acc {
                None => Some(p),
                Some(prev) => Some(lcm_period(&prev, &p)?),
            })
        })
        .flatten()
}
