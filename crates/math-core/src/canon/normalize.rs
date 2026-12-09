//! Deterministic, domain-preserving normalization of [`Expr`].

use std::collections::BTreeMap;

use crate::ast::{Expr, FuncKind, MathConst, Unsupported};
use crate::num::{Int, Rat};

use super::eval::{as_int, fold_pow, is_total, rat_to_expr, to_unsupported};
use super::normalize_collect::{collect_product, collect_sum};
use super::powers_logs;
use super::{MAX_EXPAND_TERMS, MAX_EXPR_DEPTH};

/// Largest positive power expanded for a sum base by [`canon_expand`].
const MAX_EXPAND_POWER: usize = 16;

pub(crate) fn canon(expr: &Expr) -> Result<Expr, Unsupported> {
    canon_at(expr, 0)
}

pub(super) fn canon_at(expr: &Expr, depth: usize) -> Result<Expr, Unsupported> {
    if depth > MAX_EXPR_DEPTH {
        return Err(Unsupported::OutOfScope("expr_depth_exceeded"));
    }
    let next = depth + 1;
    match expr {
        Expr::Int(_) => Ok(expr.clone()),
        Expr::Rat(value) => Ok(rat_to_expr(value)),
        Expr::Const(_) | Expr::Symbol(_) | Expr::Opaque(_) => Ok(expr.clone()),
        Expr::Add(items) => canon_add(items, next),
        Expr::Mul(items) => canon_mul(items, next),
        Expr::Pow(base, exponent) => canon_pow(base, exponent, next),
        Expr::Func(kind, args) => canon_func(*kind, args, next),
        Expr::Rel(op, left, right) => Ok(Expr::rel(
            *op,
            canon_at(left, next)?,
            canon_at(right, next)?,
        )),
        Expr::System(items) => Ok(Expr::system(
            items
                .iter()
                .map(|item| canon_at(item, next))
                .collect::<Result<Vec<_>, _>>()?,
        )),
        Expr::Deriv { .. } | Expr::Limit { .. } | Expr::Integral { .. } | Expr::EvalBar { .. } => {
            super::normalize_m3::canon(expr, next)
        }
        Expr::Sum { .. } | Expr::Matrix(_) | Expr::Det(_) | Expr::FuncCall { .. } => {
            super::normalize_m4::canon(expr, next)
        }
    }
}
fn canon_add(items: &[Expr], depth: usize) -> Result<Expr, Unsupported> {
    let mut flat = Vec::new();
    for item in items {
        match canon_at(item, depth)? {
            Expr::Add(terms) => flat.extend(terms),
            other => flat.push(other),
        }
    }
    if let Some(result) = super::normalize_m3::canon_add_infinity(&flat, depth)? {
        return Ok(result);
    }
    let mut coefficients: BTreeMap<Expr, Rat> = BTreeMap::new();
    for term in flat {
        let (coefficient, core) = split_coefficient(term)?;
        let slot = coefficients.entry(core).or_insert_with(Rat::zero);
        *slot = slot.checked_add(&coefficient).map_err(to_unsupported)?;
    }
    let mut terms = Vec::new();
    for (core, coefficient) in coefficients {
        if !coefficient.is_zero() {
            terms.push(scale(core, &coefficient));
        }
    }
    terms.sort();
    Ok(collect_sum(terms))
}
fn split_coefficient(term: Expr) -> Result<(Rat, Expr), Unsupported> {
    match term {
        Expr::Int(value) => Ok((Rat::from_int(value), Expr::int(1))),
        Expr::Rat(value) => Ok((value, Expr::int(1))),
        Expr::Mul(mut factors) => {
            let coefficient = match factors.first() {
                Some(Expr::Int(value)) => Some(Rat::from_int(value.clone())),
                Some(Expr::Rat(value)) => Some(value.clone()),
                _ => None,
            };
            match coefficient {
                Some(value) => {
                    factors.remove(0);
                    Ok((value, collect_product(factors)))
                }
                None => Ok((Rat::one(), collect_product(factors))),
            }
        }
        other => Ok((Rat::one(), other)),
    }
}
fn scale(core: Expr, coefficient: &Rat) -> Expr {
    if core == Expr::int(1) {
        return rat_to_expr(coefficient);
    }
    if coefficient.is_one() {
        return core;
    }
    let scaled = rat_to_expr(coefficient);
    match core {
        Expr::Mul(mut factors) => {
            factors.push(scaled);
            factors.sort();
            Expr::mul(factors)
        }
        other => Expr::mul(vec![scaled, other]),
    }
}

fn canon_mul(items: &[Expr], depth: usize) -> Result<Expr, Unsupported> {
    let mut flat = Vec::new();
    for item in items {
        match canon_at(item, depth)? {
            Expr::Mul(factors) => flat.extend(factors),
            other => flat.push(other),
        }
    }
    if let Some(result) = super::normalize_m3::canon_mul_infinity(&flat, depth)? {
        return Ok(result);
    }
    if flat.iter().any(|factor| matches!(factor, Expr::Matrix(_))) {
        return super::normalize_m4::canon_mul_matrix(flat, depth);
    }
    let mut coefficient = Rat::one();
    let mut powers: BTreeMap<Expr, Rat> = BTreeMap::new();
    let mut others = Vec::new();
    let mut total = true;
    for factor in flat {
        match factor {
            Expr::Int(value) => {
                coefficient = coefficient
                    .checked_mul(&Rat::from_int(value))
                    .map_err(to_unsupported)?;
            }
            Expr::Rat(value) => {
                coefficient = coefficient.checked_mul(&value).map_err(to_unsupported)?;
            }
            other => {
                total = total && is_total(&other);
                match powers_logs::split_combining_power(&other) {
                    Some((base, exponent)) => accumulate(&mut powers, base, exponent)?,
                    None => match other {
                        Expr::Pow(base, exponent) => match positive_power(&exponent) {
                            Some(power) => accumulate(&mut powers, *base, power)?,
                            None => others.push(Expr::Pow(base, exponent)),
                        },
                        leaf => accumulate(&mut powers, leaf, Rat::one())?,
                    },
                }
            }
        }
    }
    let mut factors = others;
    for (base, exponent) in powers {
        absorb(
            canon_at(&Expr::pow(base, rat_to_expr(&exponent)), depth)?,
            &mut coefficient,
            &mut factors,
        )?;
    }
    if coefficient.is_zero() && total {
        return Ok(Expr::int(0));
    }
    if !coefficient.is_one() {
        factors.push(rat_to_expr(&coefficient));
    }
    factors.sort();
    Ok(collect_product(factors))
}

fn absorb(value: Expr, coefficient: &mut Rat, factors: &mut Vec<Expr>) -> Result<(), Unsupported> {
    match value {
        Expr::Int(value) => {
            *coefficient = coefficient
                .checked_mul(&Rat::from_int(value))
                .map_err(to_unsupported)?;
        }
        Expr::Rat(value) => {
            *coefficient = coefficient.checked_mul(&value).map_err(to_unsupported)?;
        }
        other => factors.push(other),
    }
    Ok(())
}

fn accumulate(powers: &mut BTreeMap<Expr, Rat>, base: Expr, power: Rat) -> Result<(), Unsupported> {
    let slot = powers.entry(base).or_insert_with(Rat::zero);
    *slot = slot.checked_add(&power).map_err(to_unsupported)?;
    Ok(())
}

fn is_finite_real_const(expr: &Expr, depth: usize) -> bool {
    if depth > 64 {
        return false;
    }
    let next = depth + 1;
    match expr {
        Expr::Int(_) | Expr::Rat(_) | Expr::Const(MathConst::Pi | MathConst::E) => true,
        Expr::Add(items) | Expr::Mul(items) => {
            items.iter().all(|item| is_finite_real_const(item, next))
        }
        Expr::Pow(base, exp) => {
            is_finite_real_const(base, next)
                && is_finite_real_const(exp, next)
                && (is_positive_const_literal(base, next) || is_pos_int_literal(exp))
        }
        _ => false,
    }
}

fn is_positive_const_literal(expr: &Expr, depth: usize) -> bool {
    if depth > 64 {
        return false;
    }
    match expr {
        Expr::Int(v) => v.is_positive(),
        Expr::Rat(v) => v.is_positive(),
        Expr::Const(MathConst::Pi | MathConst::E) => true,
        Expr::Pow(base, exp) => {
            is_positive_const_literal(base, depth + 1) && is_finite_real_const(exp, depth + 1)
        }
        _ => false,
    }
}

fn is_pos_int_literal(expr: &Expr) -> bool {
    matches!(expr, Expr::Int(v) if v.is_positive())
}

fn positive_power(exponent: &Expr) -> Option<Rat> {
    let value = as_int(exponent)?;
    if !value.is_positive() {
        return None;
    }
    let power = value.to_i64().and_then(|n| u32::try_from(n).ok())?;
    Some(Rat::from_int(Int::from_u64(u64::from(power))))
}

fn canon_pow(base: &Expr, exponent: &Expr, depth: usize) -> Result<Expr, Unsupported> {
    let base = canon_at(base, depth)?;
    if matches!(&base, Expr::Int(value) if value.is_one()) && is_finite_real_const(exponent, 0) {
        return Ok(Expr::int(1));
    }
    if matches!(&base, Expr::Int(value) if value.is_zero())
        && is_positive_const_literal(exponent, 0)
    {
        return Ok(Expr::int(0));
    }
    let exponent = canon_at(exponent, depth)?;
    if let Some(result) = super::normalize_m3::canon_pow_infinity(&base, &exponent)? {
        return Ok(result);
    }
    if let Some(folded) = fold_pow(&base, &exponent)? {
        return Ok(folded);
    }
    if let Some(folded) = powers_logs::canon_pow(&base, &exponent)? {
        return Ok(folded);
    }
    if matches!(&exponent, Expr::Int(value) if value.is_one()) {
        return Ok(base);
    }
    Ok(Expr::pow(base, exponent))
}

fn canon_func(kind: FuncKind, args: &[Expr], depth: usize) -> Result<Expr, Unsupported> {
    let args = args
        .iter()
        .map(|arg| canon_at(arg, depth))
        .collect::<Result<Vec<_>, _>>()?;
    match super::trig::canon_func(kind, &args)? {
        Some(folded) if folded != Expr::func(kind, args.clone()) => canon_at(&folded, depth),
        _ => Ok(Expr::func(kind, args)),
    }
}

pub(crate) fn canon_expand(expr: &Expr) -> Result<Expr, Unsupported> {
    let base = canon(expr)?;
    let expanded = expand_expr(&base, 0)?;
    canon(&expanded)
}

pub(super) fn expand_expr(expr: &Expr, depth: usize) -> Result<Expr, Unsupported> {
    if depth > MAX_EXPR_DEPTH {
        return Err(Unsupported::OutOfScope("expr_depth_exceeded"));
    }
    let next = depth + 1;
    match expr {
        Expr::Add(items) => {
            let expanded = items
                .iter()
                .map(|item| expand_expr(item, next))
                .collect::<Result<Vec<_>, _>>()?;
            canon(&Expr::add(expanded))
        }
        Expr::Mul(items) => expand_product(items, next),
        Expr::Pow(base, exponent) => expand_power(base, exponent, next),
        Expr::Func(kind, args) => {
            let expanded = args
                .iter()
                .map(|arg| expand_expr(arg, next))
                .collect::<Result<Vec<_>, _>>()?;
            canon_func(*kind, &expanded, next)
        }
        Expr::Rel(op, left, right) => Ok(Expr::rel(
            *op,
            expand_expr(left, next)?,
            expand_expr(right, next)?,
        )),
        Expr::System(items) => Ok(Expr::system(
            items
                .iter()
                .map(|item| expand_expr(item, next))
                .collect::<Result<Vec<_>, _>>()?,
        )),
        Expr::Deriv { .. } | Expr::Limit { .. } | Expr::Integral { .. } | Expr::EvalBar { .. } => {
            super::normalize_m3::expand(expr, next)
        }
        Expr::Sum { .. } | Expr::Matrix(_) | Expr::Det(_) | Expr::FuncCall { .. } => {
            super::normalize_m4::expand(expr, next)
        }
        Expr::Int(_) | Expr::Rat(_) | Expr::Const(_) | Expr::Symbol(_) | Expr::Opaque(_) => {
            Ok(expr.clone())
        }
    }
}

fn expand_product(items: &[Expr], depth: usize) -> Result<Expr, Unsupported> {
    let mut product = Expr::int(1);
    let mut budget = MAX_EXPAND_TERMS;
    for item in items {
        let factor = expand_expr(item, depth)?;
        product = distribute(&product, &factor, &mut budget)?;
        product = canon(&product)?;
    }
    Ok(product)
}

fn expand_power(base: &Expr, exponent: &Expr, depth: usize) -> Result<Expr, Unsupported> {
    let base = expand_expr(base, depth)?;
    let exponent = expand_expr(exponent, depth)?;
    if !matches!(base, Expr::Add(_)) {
        return canon(&Expr::pow(base, exponent));
    }
    let power = as_int(&exponent).and_then(|value| {
        value
            .to_i64()
            .and_then(|n| usize::try_from(n).ok())
            .filter(|n| *n > 0)
    });
    let Some(power) = power else {
        return canon(&Expr::pow(base, exponent));
    };
    if power > MAX_EXPAND_POWER {
        return Err(Unsupported::OutOfScope("expand_term_budget_exceeded"));
    }
    let mut product = Expr::int(1);
    let mut budget = MAX_EXPAND_TERMS;
    for _ in 0..power {
        product = distribute(&product, &base, &mut budget)?;
        product = canon(&product)?;
    }
    Ok(product)
}

fn distribute(left: &Expr, right: &Expr, budget: &mut usize) -> Result<Expr, Unsupported> {
    match (left, right) {
        (Expr::Add(terms), _) => {
            let mut out = Vec::with_capacity(terms.len());
            for term in terms {
                out.push(distribute(term, right, budget)?);
            }
            Ok(Expr::add(out))
        }
        (_, Expr::Add(terms)) => {
            let mut out = Vec::with_capacity(terms.len());
            for term in terms {
                out.push(distribute(left, term, budget)?);
            }
            Ok(Expr::add(out))
        }
        _ => {
            if *budget == 0 {
                return Err(Unsupported::OutOfScope("expand_term_budget_exceeded"));
            }
            *budget -= 1;
            Ok(Expr::mul(vec![left.clone(), right.clone()]))
        }
    }
}
