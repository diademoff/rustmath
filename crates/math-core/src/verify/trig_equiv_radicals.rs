//! Domain-checked radical equivalence for the compositional M3 checkers.
//!
//! Unifies even powers of positive radicals: `(sqrt(u))^(2k) -> u^k` and
//! `root(d, u)^(d*k) -> u^k` for even `d`, but only when `u` is provably
//! non-negative under the active domain. Negative constant radicands under an
//! even root are rejected outright.

use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet};

use crate::ast::{BaseSet, Constraint, Domain, Expr, FuncKind, SymbolId};
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;

use super::domain_check_imply::covers_set;
use super::{exact_eval, trig_equiv};

/// Maximum rewrite passes; keeps mutually nested radicals bounded.
const MAX_PASSES: usize = 4;
const MAX_RADICAL_TERMS: usize = 256;

/// Proves `a == b` up to sound even-radical reduction.
pub(crate) fn equivalent_with_radicals(
    a: &Expr,
    b: &Expr,
    active: &Domain,
    base_set: BaseSet,
) -> bool {
    let Ok(Some(left)) = normalize_fully(a, active, base_set) else {
        return false;
    };
    let Ok(Some(right)) = normalize_fully(b, active, base_set) else {
        return false;
    };
    if trig_equiv::equivalent(&left, &right) {
        return true;
    }
    conjugate_poly_equiv(&left, &right, active, base_set).unwrap_or(false)
}

fn normalize_fully(expr: &Expr, active: &Domain, base_set: BaseSet) -> Result<Option<Expr>, ()> {
    let mut current = expr.clone();
    for _ in 0..MAX_PASSES {
        let (next, changed) = normalize(&current, active, base_set)?;
        current = next;
        if !changed {
            return Ok(Some(current));
        }
    }
    Ok(Some(current))
}

fn normalize(expr: &Expr, active: &Domain, base_set: BaseSet) -> Result<(Expr, bool), ()> {
    match expr {
        Expr::Pow(base, exponent) => {
            let (base, base_changed) = normalize(base, active, base_set)?;
            let (exponent, exponent_changed) = normalize(exponent, active, base_set)?;
            if let Some(rewritten) = rewrite_power(&base, &exponent, active, base_set)? {
                return Ok((rewritten, true));
            }
            Ok((Expr::pow(base, exponent), base_changed || exponent_changed))
        }
        Expr::Func(kind, args) => {
            let mut changed = false;
            let mut normalized = Vec::with_capacity(args.len());
            for arg in args {
                let (value, arg_changed) = normalize(arg, active, base_set)?;
                changed |= arg_changed;
                normalized.push(value);
            }
            if matches!(kind, FuncKind::Sqrt) {
                check_constant_radicand(&normalized, 2, base_set)?;
            }
            if matches!(kind, FuncKind::Root) {
                let degree = root_degree(&normalized);
                check_constant_radicand(&normalized, degree.unwrap_or(2), base_set)?;
            }
            Ok((Expr::func(*kind, normalized), changed))
        }
        Expr::Add(items) => normalize_list(items, active, base_set, Expr::add),
        Expr::Mul(items) => normalize_list(items, active, base_set, Expr::mul),
        other => Ok((other.clone(), false)),
    }
}

fn normalize_list(
    items: &[Expr],
    active: &Domain,
    base_set: BaseSet,
    build: fn(Vec<Expr>) -> Expr,
) -> Result<(Expr, bool), ()> {
    let mut changed = false;
    let mut normalized = Vec::with_capacity(items.len());
    for item in items {
        let (value, item_changed) = normalize(item, active, base_set)?;
        changed |= item_changed;
        normalized.push(value);
    }
    Ok((build(normalized), changed))
}

fn rewrite_power(
    base: &Expr,
    exponent: &Expr,
    active: &Domain,
    base_set: BaseSet,
) -> Result<Option<Expr>, ()> {
    let Some(power) = exact_eval::constant_rational(exponent) else {
        return Ok(None);
    };
    let Some(n) = power.is_integer().then(|| power.numer().to_i64()).flatten() else {
        return Ok(None);
    };
    if n <= 0 {
        return Ok(None);
    }
    let (radicand, degree) = match base {
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => (&args[0], 2),
        Expr::Func(FuncKind::Root, args) => match args.as_slice() {
            [_degree, argument] => (argument, root_degree(args).unwrap_or(0)),
            _ => return Ok(None),
        },
        _ => return Ok(None),
    };
    if degree < 2 || n % degree != 0 {
        return Ok(None);
    }
    if !radicand_nonnegative(radicand, active, base_set)? {
        return Ok(None);
    }
    Ok(Some(Expr::pow(radicand.clone(), Expr::int(n / degree))))
}

fn radicand_nonnegative(radicand: &Expr, active: &Domain, base_set: BaseSet) -> Result<bool, ()> {
    if !matches!(base_set, BaseSet::Real | BaseSet::Integer) {
        return Ok(false);
    }
    if let Some(value) = exact_eval::constant_expr_value(radicand) {
        return Ok(value.sign_real().ok() != Some(Ordering::Less));
    }
    let mut required = BTreeSet::new();
    required.insert(Constraint::NonNegative(radicand.clone()));
    Ok(covers_set(active, &required).is_ok())
}

fn check_constant_radicand(args: &[Expr], degree: i64, base_set: BaseSet) -> Result<(), ()> {
    if !matches!(base_set, BaseSet::Real | BaseSet::Integer) {
        return Ok(());
    }
    if degree < 2 || degree % 2 != 0 {
        return Ok(());
    }
    let Some(radicand) = args.last() else {
        return Ok(());
    };
    if let Some(value) = exact_eval::constant_expr_value(radicand)
        && value.sign_real().ok() == Some(Ordering::Less)
    {
        return Err(());
    }
    Ok(())
}

fn root_degree(args: &[Expr]) -> Option<i64> {
    let degree = args.first()?;
    exact_eval::constant_rational(degree)
        .filter(|value| value.is_integer())
        .and_then(|value| value.numer().to_i64())
}

type Frac = (MultiPoly, MultiPoly);

/// Proves rational equivalence modulo `r_i^2 = u_i` for provably non-negative `sqrt(u_i)`.
fn conjugate_poly_equiv(
    left: &Expr,
    right: &Expr,
    active: &Domain,
    base_set: BaseSet,
) -> Option<bool> {
    if !matches!(base_set, BaseSet::Real | BaseSet::Integer) {
        return None;
    }
    let mut rad_map: BTreeMap<SymbolId, MultiPoly> = BTreeMap::new();
    let lhs = to_rad_frac(left, active, base_set, &mut rad_map, 0)?;
    let rhs = to_rad_frac(right, active, base_set, &mut rad_map, 0)?;
    if rad_map.is_empty() {
        return None;
    }
    let lhs_den = reduce_radicals(&lhs.1, &rad_map)?;
    let rhs_den = reduce_radicals(&rhs.1, &rad_map)?;
    if lhs_den.is_zero() || rhs_den.is_zero() {
        return Some(false);
    }
    let cross_l = lhs.0.checked_mul(&rhs.1).ok()?;
    let cross_r = rhs.0.checked_mul(&lhs.1).ok()?;
    let diff = cross_l.checked_sub(&cross_r).ok()?;
    Some(reduce_radicals(&diff, &rad_map)?.is_zero())
}

fn to_rad_frac(
    expr: &Expr,
    active: &Domain,
    base_set: BaseSet,
    rad_map: &mut BTreeMap<SymbolId, MultiPoly>,
    depth: usize,
) -> Option<Frac> {
    if depth > 48 {
        return None;
    }
    let next = depth + 1;
    match expr {
        Expr::Int(v) => Some((
            MultiPoly::constant(Rat::from_int(v.clone())),
            MultiPoly::one(),
        )),
        Expr::Rat(v) => Some((MultiPoly::constant(v.clone()), MultiPoly::one())),
        Expr::Symbol(s) => Some((MultiPoly::var(s.clone()), MultiPoly::one())),
        Expr::Add(items) => {
            let mut acc = (MultiPoly::zero(), MultiPoly::one());
            for item in items {
                let term = to_rad_frac(item, active, base_set, rad_map, next)?;
                let num = bounded_poly(
                    acc.0
                        .checked_mul(&term.1)
                        .ok()?
                        .checked_add(&term.0.checked_mul(&acc.1).ok()?)
                        .ok()?,
                )?;
                let den = bounded_poly(acc.1.checked_mul(&term.1).ok()?)?;
                acc = (num, den);
            }
            Some(acc)
        }
        Expr::Mul(items) => {
            let mut acc = (MultiPoly::one(), MultiPoly::one());
            for item in items {
                let term = to_rad_frac(item, active, base_set, rad_map, next)?;
                acc = (
                    bounded_poly(acc.0.checked_mul(&term.0).ok()?)?,
                    bounded_poly(acc.1.checked_mul(&term.1).ok()?)?,
                );
            }
            Some(acc)
        }
        Expr::Pow(base, exp) => rad_pow(base, exp, active, base_set, rad_map, next),
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => {
            if !radicand_nonnegative(&args[0], active, base_set).ok()? {
                return None;
            }
            let (u_num, u_den) = to_rad_frac(&args[0], active, base_set, rad_map, next)?;
            if u_den != MultiPoly::one() {
                return None;
            }
            let key = SymbolId::new(format!("\u{1}sqrt\u{1}{u_num:?}"));
            rad_map.entry(key.clone()).or_insert(u_num);
            Some((MultiPoly::var(key), MultiPoly::one()))
        }
        _ => None,
    }
}

fn rad_pow(
    base: &Expr,
    exp: &Expr,
    active: &Domain,
    base_set: BaseSet,
    rad_map: &mut BTreeMap<SymbolId, MultiPoly>,
    depth: usize,
) -> Option<Frac> {
    let power = exact_eval::constant_rational(exp)?;
    let n = power
        .is_integer()
        .then(|| power.numer().to_i64())
        .flatten()?;
    if n.unsigned_abs() > 8 {
        return None;
    }
    let (num, den) = to_rad_frac(base, active, base_set, rad_map, depth)?;
    let k = u32::try_from(n.unsigned_abs()).ok()?;
    let np = bounded_poly(num.checked_pow(k).ok()?)?;
    let dp = bounded_poly(den.checked_pow(k).ok()?)?;
    if n < 0 {
        (!np.is_zero()).then_some((dp, np))
    } else {
        Some((np, dp))
    }
}

fn reduce_radicals(poly: &MultiPoly, rad_map: &BTreeMap<SymbolId, MultiPoly>) -> Option<MultiPoly> {
    let mut total = MultiPoly::zero();
    for (monomial, coeff) in poly.terms() {
        let mut term = MultiPoly::constant(coeff.clone());
        for (var, exp) in monomial {
            if let Some(radicand) = rad_map.get(var) {
                let even = bounded_poly(radicand.checked_pow(*exp / 2).ok()?)?;
                term = bounded_poly(term.checked_mul(&even).ok()?)?;
                if exp % 2 == 1 {
                    term = bounded_poly(term.checked_mul(&MultiPoly::var(var.clone())).ok()?)?;
                }
            } else {
                let factor = bounded_poly(MultiPoly::var(var.clone()).checked_pow(*exp).ok()?)?;
                term = bounded_poly(term.checked_mul(&factor).ok()?)?;
            }
        }
        total = bounded_poly(total.checked_add(&term).ok()?)?;
    }
    Some(total)
}

fn bounded_poly(poly: MultiPoly) -> Option<MultiPoly> {
    (poly.terms().len() <= MAX_RADICAL_TERMS).then_some(poly)
}
