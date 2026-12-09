//! Domain implication helpers for the compositional M3 checkers.
//!
//! Extends the structural guard check with a small set of sound implications
//! (`NonZero(a*b)`, `Positive(|u|)`, `NonZero(ln(c))`, `Positive(u^2 + c)`) so a
//! step can reuse facts the scope already established without trusting rule
//! metadata.

use std::cmp::Ordering;
use std::collections::BTreeSet;

use crate::ast::{BaseSet, Constraint, Domain, Expr, FuncKind, MathConst, VerifyFailure};
use crate::num::Int;

use super::domain_check;
use super::{eval, exact_eval};

pub(crate) use super::domain_check_const::reject_unsatisfiable_const;

/// Maximum implication nesting before the checker gives up.
const MAX_IMPLY_DEPTH: usize = 4;

/// Checks that `active` covers every constraint in `required`.
pub(crate) fn covers_set(
    active: &Domain,
    required: &BTreeSet<Constraint>,
) -> Result<(), VerifyFailure> {
    for constraint in required {
        if !implies(active, constraint, 0) {
            return Err(VerifyFailure::MissingDomainGuard(constraint.clone()));
        }
    }
    Ok(())
}

fn implies(active: &Domain, needed: &Constraint, depth: usize) -> bool {
    if depth > MAX_IMPLY_DEPTH {
        return false;
    }
    if domain_check::covers(active, needed) {
        return true;
    }
    let next = depth + 1;
    match needed {
        Constraint::NonZero(expr) => implies_nonzero(active, expr, next),
        Constraint::Positive(expr) => implies_positive(active, expr, next),
        Constraint::NonNegative(expr) => implies_nonnegative(active, expr, next),
        Constraint::Negative(_) | Constraint::Zero(_) => false,
    }
}

fn implies_nonzero(active: &Domain, expr: &Expr, depth: usize) -> bool {
    if let Expr::Mul(items) = expr {
        return items
            .iter()
            .all(|item| implies(active, &Constraint::NonZero(item.clone()), depth));
    }
    if let Expr::Pow(base, exponent) = expr
        && exact_eval::constant_rational(exponent).is_some_and(|value| value.is_integer())
    {
        return implies(active, &Constraint::NonZero(base.as_ref().clone()), depth);
    }
    if let Some(inner) = negated(expr)
        && implies(active, &Constraint::NonZero(inner.clone()), depth)
    {
        return true;
    }
    for constraint in &active.constraints {
        let Constraint::NonZero(present) = constraint else {
            continue;
        };
        if let Some(factors) = product_factors(present)
            && factors.iter().any(|factor| eval::equivalent(factor, expr))
        {
            return true;
        }
    }
    if let Expr::Func(FuncKind::Ln, args) = expr
        && let [argument] = args.as_slice()
    {
        let positive = implies(active, &Constraint::Positive(argument.clone()), depth);
        let away_from_one = implies(
            active,
            &Constraint::NonZero(Expr::add(vec![argument.clone(), Expr::int(-1)])),
            depth,
        );
        return positive && away_from_one;
    }
    if let Expr::Func(FuncKind::Abs, args) = expr
        && let [argument] = args.as_slice()
    {
        return implies(active, &Constraint::NonZero(argument.clone()), depth);
    }
    if rational_fraction_nonzero(active, expr, depth) {
        return true;
    }
    constant_nonzero(expr)
}

fn rational_fraction_nonzero(active: &Domain, expr: &Expr, depth: usize) -> bool {
    let symbols = expr.free_symbols();
    if symbols.len() != 1 {
        return false;
    }
    let Some(var) = symbols.into_iter().next() else {
        return false;
    };
    let Some((numer, denom)) = super::rational_eval::univariate_fraction(expr, &Expr::int(0), &var)
    else {
        return false;
    };
    if !denom.degree().is_some_and(|degree| degree >= 1) || numer.is_zero() {
        return false;
    }
    implies(active, &Constraint::NonZero(numer.to_expr(&var)), depth)
        && implies(active, &Constraint::NonZero(denom.to_expr(&var)), depth)
}

fn implies_positive(active: &Domain, expr: &Expr, depth: usize) -> bool {
    if constant_positive(expr) {
        return true;
    }
    if !matches!(active.base_set, BaseSet::Real | BaseSet::Integer) {
        return false;
    }
    if let Expr::Func(FuncKind::Abs, args) = expr
        && let [argument] = args.as_slice()
        && implies(active, &Constraint::NonZero(argument.clone()), depth)
    {
        return true;
    }
    if is_positive_square(active, expr, depth) {
        return true;
    }
    match expr {
        Expr::Add(items) => {
            !items.is_empty()
                && items
                    .iter()
                    .all(|item| is_square(item) || constant_nonnegative(item))
                && items
                    .iter()
                    .any(|item| constant_positive(item) || is_positive_square(active, item, depth))
        }
        _ => false,
    }
}

fn implies_nonnegative(active: &Domain, expr: &Expr, depth: usize) -> bool {
    if !matches!(active.base_set, BaseSet::Real | BaseSet::Integer) {
        return false;
    }
    if matches!(expr, Expr::Func(FuncKind::Abs, args) if args.len() == 1) {
        return true;
    }
    if constant_nonnegative(expr) || is_square(expr) {
        return true;
    }
    match expr {
        Expr::Add(items) => items
            .iter()
            .all(|item| is_square(item) || constant_nonnegative(item)),
        Expr::Pow(_, _) => is_positive_square(active, expr, depth),
        _ => false,
    }
}

fn is_positive_square(active: &Domain, expr: &Expr, depth: usize) -> bool {
    let Expr::Pow(base, exponent) = expr else {
        return false;
    };
    is_even_positive(exponent)
        && implies(active, &Constraint::NonZero(base.as_ref().clone()), depth)
}

fn is_square(expr: &Expr) -> bool {
    matches!(expr, Expr::Pow(_, exponent) if is_even_positive(exponent))
}

fn is_even_positive(exponent: &Expr) -> bool {
    exact_eval::constant_rational(exponent).is_some_and(|value| {
        value.is_integer() && value.numer().to_i64().is_some_and(|n| n > 0 && n % 2 == 0)
    })
}

fn product_factors(expr: &Expr) -> Option<Vec<&Expr>> {
    let Expr::Mul(items) = expr else {
        return None;
    };
    Some(items.iter().filter(|item| !is_minus_one(item)).collect())
}

fn negated(expr: &Expr) -> Option<&Expr> {
    let Expr::Mul(items) = expr else {
        return None;
    };
    match items.as_slice() {
        [first, second] if is_minus_one(first) => Some(second),
        _ => None,
    }
}

fn is_minus_one(expr: &Expr) -> bool {
    matches!(expr, Expr::Int(value) if *value == Int::from_i64(-1))
}

fn constant_nonzero(expr: &Expr) -> bool {
    exact_eval::constant_expr_value(expr).is_some_and(|value| value != eval::zero_surd())
}

fn constant_positive(expr: &Expr) -> bool {
    if matches!(expr, Expr::Const(MathConst::E | MathConst::Pi)) {
        return true;
    }
    exact_eval::constant_expr_value(expr)
        .is_some_and(|value| value.sign_real().ok() == Some(Ordering::Greater))
}

fn constant_nonnegative(expr: &Expr) -> bool {
    exact_eval::constant_expr_value(expr).is_some_and(|value| {
        matches!(
            value.sign_real().ok(),
            Some(Ordering::Greater | Ordering::Equal)
        )
    })
}
