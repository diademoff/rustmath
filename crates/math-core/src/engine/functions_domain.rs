//! Function domain collection and exact constraint evaluation.

use std::collections::BTreeSet;

use crate::ast::{Constraint, Domain, Expr, FuncKind, SymbolId};

use super::functions_extrema::value_at;

pub(super) fn minus_one(expr: Expr) -> Expr {
    Expr::add(vec![expr, Expr::int(-1)])
}

fn one_minus_square(expr: &Expr) -> Expr {
    Expr::add(vec![
        Expr::int(1),
        Expr::mul(vec![Expr::int(-1), Expr::pow(expr.clone(), Expr::int(2))]),
    ])
}

fn symbolic(expr: &Expr) -> bool {
    !expr.free_symbols().is_empty()
}

pub(super) fn collect_domain(expr: &Expr, out: &mut BTreeSet<Constraint>) {
    match expr {
        Expr::Pow(base, exponent) => {
            power_guard(base, exponent, out);
            collect_domain(base, out);
            collect_domain(exponent, out);
        }
        Expr::Func(kind, args) => {
            function_guard(*kind, args, out);
            for arg in args {
                collect_domain(arg, out);
            }
        }
        Expr::Mul(items) | Expr::Add(items) | Expr::System(items) => {
            for item in items {
                collect_domain(item, out);
            }
        }
        Expr::Rel(_, left, right) => {
            collect_domain(left, out);
            collect_domain(right, out);
        }
        _ => {}
    }
}

fn power_guard(base: &Expr, exponent: &Expr, out: &mut BTreeSet<Constraint>) {
    match exponent {
        Expr::Int(value) if value.is_negative() && symbolic(base) => {
            out.insert(Constraint::non_zero(base.clone()));
        }
        Expr::Rat(value) if symbolic(base) => {
            if value.denom().to_i64().is_some_and(|denom| denom % 2 == 0) {
                out.insert(Constraint::non_negative(base.clone()));
            }
            if value.is_negative() {
                out.insert(Constraint::non_zero(base.clone()));
            }
        }
        _ => {}
    }
}

fn function_guard(kind: FuncKind, args: &[Expr], out: &mut BTreeSet<Constraint>) {
    let Some(argument) = args.first() else {
        return;
    };
    match kind {
        FuncKind::Sqrt => {
            if symbolic(argument) {
                out.insert(Constraint::non_negative(argument.clone()));
            }
        }
        FuncKind::Root => {
            if let [degree, radicand] = args
                && symbolic(radicand)
                && match degree {
                    Expr::Int(value) => value
                        .to_i64()
                        .is_none_or(|value| value < 2 || value % 2 == 0),
                    _ => true,
                }
            {
                out.insert(Constraint::non_negative(radicand.clone()));
            }
        }
        FuncKind::Ln | FuncKind::Log10 => {
            out.insert(Constraint::positive(argument.clone()));
        }
        FuncKind::Log => {
            out.insert(Constraint::positive(argument.clone()));
            if let Some(base) = args.get(1)
                && symbolic(base)
            {
                out.insert(Constraint::positive(base.clone()));
                out.insert(Constraint::non_zero(minus_one(base.clone())));
            }
        }
        FuncKind::Tan | FuncKind::Sec => {
            out.insert(Constraint::non_zero(Expr::func(
                FuncKind::Cos,
                vec![argument.clone()],
            )));
        }
        FuncKind::Cot | FuncKind::Csc => {
            out.insert(Constraint::non_zero(Expr::func(
                FuncKind::Sin,
                vec![argument.clone()],
            )));
        }
        FuncKind::Asin | FuncKind::Acos => {
            out.insert(Constraint::non_negative(one_minus_square(argument)));
        }
        _ => {}
    }
}

fn constraint_holds(constraint: &Constraint, var: &SymbolId, point: &Expr) -> Option<bool> {
    let (expr, check): (&Expr, fn(core::cmp::Ordering) -> bool) = match constraint {
        Constraint::NonZero(expr) => (expr, |sign| sign != core::cmp::Ordering::Equal),
        Constraint::NonNegative(expr) => (expr, |sign| sign != core::cmp::Ordering::Less),
        Constraint::Positive(expr) => (expr, |sign| sign == core::cmp::Ordering::Greater),
        Constraint::Negative(expr) => (expr, |sign| sign == core::cmp::Ordering::Less),
        Constraint::Zero(expr) => (expr, |sign| sign == core::cmp::Ordering::Equal),
    };
    let value = value_at(expr, var, point)?;
    Some(check(value.sign_real().ok()?))
}

pub(super) fn in_domain(domain: &Domain, var: &SymbolId, point: &Expr) -> bool {
    domain
        .constraints
        .iter()
        .all(|item| constraint_holds(item, var, point) == Some(true))
}
