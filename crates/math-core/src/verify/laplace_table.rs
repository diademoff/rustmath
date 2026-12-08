//! Independent closed Laplace table used by the certificate checker.

use crate::ast::{Expr, FuncKind, MathConst, SymbolId};
use crate::num::Rat;

use super::diff;
use super::tcb_gates_v3::{laplace_func_kind_allowed, laplace_power_shift_ok};

pub(super) fn direct_table(time: &Expr, t: &SymbolId, s: &SymbolId) -> Option<Expr> {
    if let Expr::Add(items) = time {
        let terms = items
            .iter()
            .map(|item| direct_table(item, t, s))
            .collect::<Option<Vec<_>>>()?;
        return Some(Expr::add(terms));
    }
    if let Expr::Mul(items) = time {
        return product(items, t, s);
    }
    if !time.free_symbols().contains(t) {
        return Some(Expr::mul(vec![
            time.clone(),
            Expr::pow(Expr::Symbol(s.clone()), Expr::int(-1)),
        ]));
    }
    if let Some(power) = power(time, t) {
        return factorial(power, s);
    }
    if let Expr::Pow(base, exponent) = time
        && base.as_ref() == &Expr::constant(MathConst::E)
    {
        let rate = rate(exponent, t)?;
        let denominator = Expr::add(vec![
            Expr::Symbol(s.clone()),
            Expr::mul(vec![Expr::int(-1), number(&rate)]),
        ]);
        return Some(Expr::pow(denominator, Expr::int(-1)));
    }
    if let Expr::Func(kind, args) = time
        && let [argument] = args.as_slice()
        && let Some(rate) = rate(argument, t)
    {
        return partition(*kind, &rate, s);
    }
    None
}

fn product(items: &[Expr], t: &SymbolId, s: &SymbolId) -> Option<Expr> {
    let mut constants = Vec::new();
    let mut rate_value: Option<Rat> = None;
    let mut power_value: u32 = 0;
    let mut core = Vec::new();
    for item in items {
        if !item.free_symbols().contains(t) {
            constants.push(item.clone());
        } else if let Expr::Pow(base, exponent) = item
            && base.as_ref() == &Expr::constant(MathConst::E)
        {
            let next = rate(exponent, t)?;
            rate_value = Some(match rate_value {
                Some(prev) => prev.checked_add(&next).ok()?,
                None => next,
            });
        } else if let Some(value) = power(item, t) {
            power_value = power_value.checked_add(value)?;
            if !laplace_power_shift_ok(power_value) {
                return None;
            }
        } else {
            core.push(item.clone());
        }
    }
    let mut result = if core.is_empty() {
        factorial(power_value, s)?
    } else if core.len() == 1 {
        let core = direct_table(&core[0], t, s)?;
        power_shift(&core, power_value, s)?
    } else {
        return None;
    };
    if let Some(rate) = rate_value {
        let shifted = Expr::add(vec![
            Expr::Symbol(s.clone()),
            Expr::mul(vec![Expr::int(-1), number(&rate)]),
        ]);
        result = substitute(&result, &Expr::Symbol(s.clone()), &shifted);
    }
    Some(Expr::mul(vec![Expr::mul(constants), result]))
}

fn power_shift(expr: &Expr, power: u32, s: &SymbolId) -> Option<Expr> {
    let mut current = expr.clone();
    for _ in 0..power {
        current = diff::differentiate(&current, s).ok()?;
        current = Expr::mul(vec![Expr::int(-1), current]);
    }
    Some(current)
}

fn power(expr: &Expr, t: &SymbolId) -> Option<u32> {
    match expr {
        Expr::Symbol(name) if name == t => Some(1),
        Expr::Pow(base, exponent) if base.as_ref() == &Expr::Symbol(t.clone()) => {
            let Expr::Int(value) = exponent.as_ref() else {
                return None;
            };
            let integer = value.to_i64()?;
            (integer >= 0)
                .then(|| u32::try_from(integer).ok())
                .flatten()
        }
        _ => None,
    }
}

fn factorial(power: u32, s: &SymbolId) -> Option<Expr> {
    let mut value = Rat::one();
    for factor in 1..=power {
        value = value.checked_mul(&Rat::from_i64(i64::from(factor))).ok()?;
    }
    Some(Expr::mul(vec![
        number(&value),
        Expr::pow(
            Expr::pow(Expr::Symbol(s.clone()), Expr::int(i64::from(power) + 1)),
            Expr::int(-1),
        ),
    ]))
}

fn rate(expr: &Expr, t: &SymbolId) -> Option<Rat> {
    match expr {
        Expr::Symbol(name) if name == t => Some(Rat::one()),
        Expr::Mul(items) => {
            let mut coefficient = Rat::one();
            let mut found = false;
            for item in items {
                if item == &Expr::Symbol(t.clone()) {
                    found = true;
                } else if !item.free_symbols().contains(t) {
                    coefficient = coefficient.checked_mul(&rat_constant(item)?).ok()?;
                } else {
                    return None;
                }
            }
            found.then_some(coefficient)
        }
        _ => None,
    }
}

fn partition(kind: FuncKind, rate: &Rat, s: &SymbolId) -> Option<Expr> {
    let s = Expr::Symbol(s.clone());
    let w = number(rate);
    let square = Expr::pow(s.clone(), Expr::int(2));
    let w_square = Expr::pow(w.clone(), Expr::int(2));
    if !laplace_func_kind_allowed(kind) {
        return None;
    }
    let (numerator, denominator) = match kind {
        FuncKind::Sin => (w, Expr::add(vec![square, w_square])),
        FuncKind::Cos => (s, Expr::add(vec![square, w_square])),
        FuncKind::Sinh => (
            w,
            Expr::add(vec![square, Expr::mul(vec![Expr::int(-1), w_square])]),
        ),
        FuncKind::Cosh => (
            s,
            Expr::add(vec![square, Expr::mul(vec![Expr::int(-1), w_square])]),
        ),
        _ => return None,
    };
    Some(Expr::mul(vec![
        numerator,
        Expr::pow(denominator, Expr::int(-1)),
    ]))
}

fn number(value: &Rat) -> Expr {
    if value.is_integer() {
        Expr::Int(value.numer())
    } else {
        Expr::Rat(value.clone())
    }
}

fn substitute(expr: &Expr, target: &Expr, value: &Expr) -> Expr {
    if expr == target {
        return value.clone();
    }
    match expr {
        Expr::Add(items) => Expr::add(
            items
                .iter()
                .map(|item| substitute(item, target, value))
                .collect(),
        ),
        Expr::Mul(items) => Expr::mul(
            items
                .iter()
                .map(|item| substitute(item, target, value))
                .collect(),
        ),
        Expr::Pow(base, exponent) => Expr::pow(
            substitute(base, target, value),
            substitute(exponent, target, value),
        ),
        Expr::Func(kind, args) => Expr::func(
            *kind,
            args.iter()
                .map(|arg| substitute(arg, target, value))
                .collect(),
        ),
        other => other.clone(),
    }
}

fn rat_constant(expr: &Expr) -> Option<Rat> {
    let value = super::eval::constant_value(expr)?;
    value.b().is_zero().then(|| value.a().clone())
}
