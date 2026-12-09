//! Equal-function and cofunction linear-argument trigonometric equations.
//!
//! Solves `sin(u) = ±sin(v)`, `cos(u) = ±cos(v)`, and `sin(u) = ±cos(v)`
//! for rational linear arguments `u = k1*x + b1`, `v = k2*x + b2`.

#![forbid(unsafe_code)]

use crate::ast::{Expr, FuncKind, MathConst, SymbolId};
use crate::canon::canon;
use crate::num::Rat;

use super::m3_trig_eq_forms::{
    TrigEqForm, flatten_add, linear_argument, rational, split_coefficient,
};
use super::poly_extract::rat_expr;

type LinearArg = (Rat, Expr);

#[derive(Clone, Debug)]
struct TrigTerm {
    coeff: Rat,
    kind: FuncKind,
    k: Rat,
    b: Expr,
}

/// Classifies `c1*f(k1*x + b1) + c2*g(k2*x + b2) = 0` with `|c1| = |c2|`.
pub(super) fn classify_equal_trig(expanded: &Expr, var: &SymbolId) -> Option<TrigEqForm> {
    let terms = flatten_add(expanded);
    let [first, second] = terms.as_slice() else {
        return None;
    };
    let lhs = parse_term(first, var)?;
    let rhs = parse_term(second, var)?;
    if lhs.coeff.abs() != rhs.coeff.abs() {
        return None;
    }
    let same_sign = lhs.coeff != rhs.coeff;
    let (kind, u, v) = normalize_pair(lhs, rhs, same_sign)?;
    let branches = solve_equal_pair(kind, &u, &v)?;
    if branches.is_empty() {
        return Some(TrigEqForm::NoSolution);
    }
    Some(TrigEqForm::LinearFamilies {
        families: prune_families(branches),
    })
}

fn parse_term(term: &Expr, var: &SymbolId) -> Option<TrigTerm> {
    let (surd, core) = split_coefficient(term);
    let coeff = rational(&surd)?;
    if coeff.is_zero() {
        return None;
    }
    let Expr::Func(kind, args) = core else {
        return None;
    };
    if !matches!(kind, FuncKind::Sin | FuncKind::Cos) {
        return None;
    }
    let [arg] = args.as_slice() else {
        return None;
    };
    let (k, b) = linear_argument(arg, var)?;
    Some(TrigTerm { coeff, kind, k, b })
}

/// Reduces `f(u) = ±g(v)` to `kind(u') = kind(v')` with `kind ∈ {Sin, Cos}`.
fn normalize_pair(
    lhs: TrigTerm,
    rhs: TrigTerm,
    positive: bool,
) -> Option<(FuncKind, LinearArg, LinearArg)> {
    let pi = Expr::constant(MathConst::Pi);
    let half_pi = Expr::mul(vec![Expr::rat(1, 2), pi.clone()]);
    let neg_expr = |e: Expr| Expr::mul(vec![Expr::int(-1), e]);
    let sub_expr = |a: Expr, b: Expr| Expr::add(vec![a, neg_expr(b)]);
    let pair = match (lhs.kind, rhs.kind, positive) {
        (FuncKind::Sin, FuncKind::Sin, true) => (FuncKind::Sin, (lhs.k, lhs.b), (rhs.k, rhs.b)),
        (FuncKind::Sin, FuncKind::Sin, false) => (
            FuncKind::Sin,
            (lhs.k, lhs.b),
            (rhs.k.neg_val(), neg_expr(rhs.b)),
        ),
        (FuncKind::Cos, FuncKind::Cos, true) => (FuncKind::Cos, (lhs.k, lhs.b), (rhs.k, rhs.b)),
        (FuncKind::Cos, FuncKind::Cos, false) => (
            FuncKind::Cos,
            (lhs.k, lhs.b),
            (rhs.k.neg_val(), sub_expr(pi, rhs.b)),
        ),
        (FuncKind::Sin, FuncKind::Cos, true) => (
            FuncKind::Sin,
            (lhs.k, lhs.b),
            (rhs.k.neg_val(), sub_expr(half_pi, rhs.b)),
        ),
        (FuncKind::Sin, FuncKind::Cos, false) => (
            FuncKind::Sin,
            (lhs.k, lhs.b),
            (rhs.k, sub_expr(rhs.b, half_pi)),
        ),
        (FuncKind::Cos, FuncKind::Sin, true) => (
            FuncKind::Sin,
            (rhs.k, rhs.b),
            (lhs.k.neg_val(), sub_expr(half_pi, lhs.b)),
        ),
        (FuncKind::Cos, FuncKind::Sin, false) => (
            FuncKind::Sin,
            (rhs.k, rhs.b),
            (lhs.k, sub_expr(lhs.b, half_pi)),
        ),
        _ => return None,
    };
    Some(pair)
}

fn solve_equal_pair(kind: FuncKind, u: &(Rat, Expr), v: &(Rat, Expr)) -> Option<Vec<(Expr, Expr)>> {
    let pi = Expr::constant(MathConst::Pi);
    let neg = |e: &Expr| Expr::mul(vec![Expr::int(-1), e.clone()]);
    let diff_slope = u.0.checked_sub(&v.0).ok()?;
    let diff_rhs = canon(&Expr::add(vec![v.1.clone(), neg(&u.1)])).ok()?;
    let sum_slope = u.0.checked_add(&v.0).ok()?;
    let sum_rhs = match kind {
        FuncKind::Sin => canon(&Expr::add(vec![pi, neg(&u.1), neg(&v.1)])).ok()?,
        FuncKind::Cos => canon(&Expr::add(vec![neg(&u.1), neg(&v.1)])).ok()?,
        _ => return None,
    };
    let mut families = Vec::new();
    for (slope, rhs) in [(diff_slope, diff_rhs), (sum_slope, sum_rhs)] {
        if let Some(family) = solve_branch(&slope, &rhs)? {
            families.push(family);
        }
    }
    Some(families)
}

/// Solves `slope * x = rhs + 2*pi*k`. Returns `None` on identity or ambiguity.
fn solve_branch(slope: &Rat, rhs: &Expr) -> Option<Option<(Expr, Expr)>> {
    let two_pi = Expr::mul(vec![Expr::int(2), Expr::constant(MathConst::Pi)]);
    if slope.is_zero() {
        let multiple = pi_multiple(rhs)?;
        let half = multiple.checked_div(&Rat::from_i64(2)).ok()?;
        return (!half.is_integer()).then_some(None);
    }
    let inv = Rat::one().checked_div(slope).ok()?;
    let period_scale = Rat::one().checked_div(&slope.abs()).ok()?;
    let raw_base = canon(&Expr::mul(vec![rhs.clone(), rat_expr(&inv)])).ok()?;
    let period = canon(&Expr::mul(vec![two_pi, rat_expr(&period_scale)])).ok()?;
    let base = normalize_pi_base(&raw_base, &period).unwrap_or(raw_base);
    Some(Some((base, period)))
}

fn normalize_pi_base(base: &Expr, period: &Expr) -> Option<Expr> {
    let b = pi_multiple(base)?;
    let p = pi_multiple(period)?;
    if !p.is_positive() {
        return None;
    }
    let ratio = b.checked_div(&p).ok()?;
    let denom = ratio.denom();
    let rem = ratio.numer().checked_rem_euclid(&denom).ok()?;
    let frac = Rat::new(rem, denom).ok()?;
    let reduced = frac.checked_mul(&p).ok()?;
    if reduced.is_zero() {
        return Some(Expr::int(0));
    }
    canon(&Expr::mul(vec![
        rat_expr(&reduced),
        Expr::constant(MathConst::Pi),
    ]))
    .ok()
}

/// Drops duplicate families and families wholly contained in another family.
fn prune_families(families: Vec<(Expr, Expr)>) -> Vec<(Expr, Expr)> {
    let mut kept = Vec::new();
    for (i, candidate) in families.iter().enumerate() {
        let redundant = families.iter().enumerate().any(|(j, other)| {
            if i == j {
                return false;
            }
            if family_subset(candidate, other) {
                !family_subset(other, candidate) || j < i
            } else {
                false
            }
        });
        if !redundant {
            kept.push(candidate.clone());
        }
    }
    kept
}

/// True when `sub = b1 + p1*Z` is a subset of `sup = b2 + p2*Z`.
fn family_subset(sub: &(Expr, Expr), sup: &(Expr, Expr)) -> bool {
    if sub.0 == sup.0 && sub.1 == sup.1 {
        return true;
    }
    let (Some(b1), Some(p1), Some(b2), Some(p2)) = (
        pi_multiple(&sub.0),
        pi_multiple(&sub.1),
        pi_multiple(&sup.0),
        pi_multiple(&sup.1),
    ) else {
        return false;
    };
    if !p1.is_positive() || !p2.is_positive() {
        return false;
    }
    let Ok(period_ratio) = p1.checked_div(&p2) else {
        return false;
    };
    if !period_ratio.is_integer() || !period_ratio.is_positive() {
        return false;
    }
    b1.checked_sub(&b2)
        .and_then(|diff| diff.checked_div(&p2))
        .is_ok_and(|shift| shift.is_integer())
}

fn pi_multiple(expr: &Expr) -> Option<Rat> {
    match expr {
        Expr::Int(v) if v.is_zero() => Some(Rat::zero()),
        Expr::Rat(v) if v.is_zero() => Some(Rat::zero()),
        Expr::Const(MathConst::Pi) => Some(Rat::one()),
        Expr::Add(items) => {
            let mut total = Rat::zero();
            for item in items {
                total = total.checked_add(&pi_multiple(item)?).ok()?;
            }
            Some(total)
        }
        Expr::Mul(items) => {
            let mut coeff = Rat::one();
            let mut seen_pi = false;
            for item in items {
                match item {
                    Expr::Const(MathConst::Pi) if !seen_pi => seen_pi = true,
                    Expr::Int(v) => coeff = coeff.checked_mul(&Rat::from_int(v.clone())).ok()?,
                    Expr::Rat(v) => coeff = coeff.checked_mul(v).ok()?,
                    _ => return None,
                }
            }
            (seen_pi || coeff.is_zero()).then_some(coeff)
        }
        _ => None,
    }
}
