//! Constant sentinels and expression mapping for literal formulas.

use std::collections::BTreeMap;

use crate::ast::{Answer, Condition, Constraint, Expr, Guard, MathConst, Root, SymbolId};

pub(super) const PI_SYM: &str = "\u{1}lit_pi";
pub(super) const E_SYM: &str = "\u{1}lit_e";

pub(super) fn replace_constants(
    expr: &Expr,
    constants: &mut BTreeMap<SymbolId, MathConst>,
) -> Expr {
    match expr {
        Expr::Const(MathConst::Pi) => sentinel(PI_SYM, MathConst::Pi, constants),
        Expr::Const(MathConst::E) => sentinel(E_SYM, MathConst::E, constants),
        Expr::Pow(base, exponent) => Expr::pow(
            replace_constants(base, constants),
            replace_constants(exponent, constants),
        ),
        Expr::Add(items) => Expr::add(
            items
                .iter()
                .map(|item| replace_constants(item, constants))
                .collect(),
        ),
        Expr::Mul(items) => Expr::mul(
            items
                .iter()
                .map(|item| replace_constants(item, constants))
                .collect(),
        ),
        Expr::Func(kind, args) => Expr::func(
            *kind,
            args.iter()
                .map(|arg| replace_constants(arg, constants))
                .collect(),
        ),
        _ => expr.clone(),
    }
}

fn sentinel(name: &str, value: MathConst, constants: &mut BTreeMap<SymbolId, MathConst>) -> Expr {
    let symbol = SymbolId::new(name);
    constants.insert(symbol.clone(), value);
    Expr::Symbol(symbol)
}

pub(super) fn map_expr(expr: &Expr, constants: &BTreeMap<SymbolId, MathConst>) -> Expr {
    match expr {
        Expr::Symbol(name) if constants.contains_key(name) => Expr::constant(constants[name]),
        Expr::Pow(base, exponent) => {
            Expr::pow(map_expr(base, constants), map_expr(exponent, constants))
        }
        Expr::Add(items) => Expr::add(items.iter().map(|item| map_expr(item, constants)).collect()),
        Expr::Mul(items) => Expr::mul(items.iter().map(|item| map_expr(item, constants)).collect()),
        Expr::Func(kind, args) => Expr::func(
            *kind,
            args.iter().map(|arg| map_expr(arg, constants)).collect(),
        ),
        _ => expr.clone(),
    }
}

pub(super) fn map_answer(answer: &Answer, constants: &BTreeMap<SymbolId, MathConst>) -> Answer {
    match answer {
        Answer::RootSet {
            roots,
            completeness,
        } => Answer::RootSet {
            roots: roots
                .iter()
                .map(|root| Root {
                    expr: map_expr(&root.expr, constants),
                    multiplicity: root.multiplicity,
                })
                .collect(),
            completeness: *completeness,
        },
        other => other.clone(),
    }
}

pub(super) fn map_condition(
    condition: &Condition,
    constants: &BTreeMap<SymbolId, MathConst>,
) -> Condition {
    Condition::from_guards(
        condition
            .guards()
            .iter()
            .map(|guard| Guard::new(guard.op(), map_expr(guard.lhs(), constants))),
    )
}

pub(super) fn map_constraint(
    constraint: &Constraint,
    constants: &BTreeMap<SymbolId, MathConst>,
) -> Constraint {
    match constraint {
        Constraint::NonZero(expr) => Constraint::non_zero(map_expr(expr, constants)),
        Constraint::NonNegative(expr) => Constraint::non_negative(map_expr(expr, constants)),
        Constraint::Positive(expr) => Constraint::positive(map_expr(expr, constants)),
        Constraint::Negative(expr) => Constraint::negative(map_expr(expr, constants)),
        Constraint::Zero(expr) => Constraint::zero(map_expr(expr, constants)),
    }
}
