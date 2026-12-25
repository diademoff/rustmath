//! Sign, factor and parenthesization analysis shared by the display writers.

use super::super::Expr;
use crate::num::Int;

impl Expr {
    // A determinant is scalar even though its operand is a matrix.
    pub(crate) fn is_matrix_valued(&self) -> bool {
        match self {
            Self::Matrix(_) => true,
            Self::Pow(base, _) => base.is_matrix_valued(),
            Self::Add(items) | Self::Mul(items) => items.iter().any(Self::is_matrix_valued),
            _ => false,
        }
    }
}

pub(super) fn split_leading_sign(items: &[Expr]) -> (bool, Option<Expr>, &[Expr]) {
    match items.split_first() {
        Some((Expr::Int(value), rest)) if value.is_negative() => {
            (true, Some(Expr::Int(value.abs())), rest)
        }
        Some((Expr::Rat(value), rest)) if value.is_negative() => {
            (true, Some(Expr::Rat(value.abs())), rest)
        }
        _ => (false, None, items),
    }
}

pub(super) fn flatten_mul(items: &[Expr], out: &mut Vec<Expr>) {
    for item in items {
        if let Expr::Mul(inner) = item {
            flatten_mul(inner, out);
        } else {
            out.push(item.clone());
        }
    }
}

pub(super) fn drop_identity_factors(factors: &[Expr]) -> Vec<Expr> {
    let mut kept: Vec<Expr> = factors
        .iter()
        .filter(|factor| !is_one(factor))
        .cloned()
        .collect();
    if kept.is_empty() && !factors.is_empty() {
        kept.push(Expr::int(1));
    }
    kept
}

/// Resolves every leading unary minus, toggling the sign for double negation.
pub(super) fn resolve_sign(expr: &Expr, negative: bool) -> (bool, Expr) {
    match positive_magnitude(expr) {
        Some(magnitude) => resolve_sign(&magnitude, !negative),
        None => (negative, expr.clone()),
    }
}

/// Returns the positive magnitude of a term that carries a leading minus.
fn positive_magnitude(expr: &Expr) -> Option<Expr> {
    match expr {
        Expr::Int(value) if value.is_negative() => Some(Expr::Int(value.abs())),
        Expr::Rat(value) if value.is_negative() => Some(Expr::Rat(value.abs())),
        Expr::Mul(items) => {
            let mut flattened = Vec::with_capacity(items.len());
            flatten_mul(items, &mut flattened);
            let (negative, coefficient, rest) = split_leading_sign(&flattened);
            if !negative {
                return None;
            }
            let mut factors = Vec::with_capacity(rest.len() + 1);
            if let Some(coefficient) = coefficient
                && !is_one(&coefficient)
            {
                factors.push(coefficient);
            }
            factors.extend_from_slice(rest);
            Some(match factors.len() {
                0 => Expr::int(1),
                1 => factors.remove(0),
                _ => Expr::mul(factors),
            })
        }
        _ => None,
    }
}

pub(super) fn negative_exponent(expr: &Expr) -> Option<Int> {
    match expr {
        Expr::Int(value) if value.is_negative() => Some(value.clone()),
        Expr::Mul(items) => match items.as_slice() {
            [Expr::Int(sign), Expr::Int(value)]
                if *sign == Int::from_i64(-1) && !value.is_negative() =>
            {
                Some(value.neg_val())
            }
            _ => None,
        },
        _ => None,
    }
}

pub(super) fn split_denominators(factors: &[Expr]) -> (Vec<&Expr>, Vec<(&Expr, &Expr)>) {
    let mut numerators = Vec::new();
    let mut denominators = Vec::new();
    for factor in factors {
        if let Expr::Pow(base, exponent) = factor
            && matches!(&**exponent, Expr::Int(value) if value.is_negative())
            && !base.is_matrix_valued()
        {
            denominators.push((&**base, &**exponent));
        } else {
            numerators.push(factor);
        }
    }
    (numerators, denominators)
}

pub(super) fn can_juxtapose(left: &Expr, right: &Expr) -> bool {
    if is_positive_integer(left) {
        return is_juxtaposable_symbol(right) || is_group(right);
    }
    is_group(left) && is_group(right)
}

pub(super) fn coefficient_juxtaposes(factor: &Expr) -> bool {
    is_juxtaposable_symbol(factor) || is_group(factor)
}

fn is_juxtaposable_symbol(expr: &Expr) -> bool {
    // Keep explicit `*` before `i` to match `MathConst::I` (`2*i`, `3*i`).
    matches!(expr, Expr::Symbol(sym) if sym.as_str() != "i")
}

pub(super) fn is_one(expr: &Expr) -> bool {
    match expr {
        Expr::Int(value) => value.is_one(),
        Expr::Rat(value) => value.is_one(),
        _ => false,
    }
}

fn is_group(expr: &Expr) -> bool {
    matches!(expr, Expr::Add(_) | Expr::Rel(..))
}

fn is_positive_integer(expr: &Expr) -> bool {
    matches!(expr, Expr::Int(value) if value.is_positive())
}

fn is_negative_number(expr: &Expr) -> bool {
    match expr {
        Expr::Int(value) => value.is_negative(),
        Expr::Rat(value) => value.is_negative(),
        _ => false,
    }
}

pub(super) fn needs_factor_parens(expr: &Expr) -> bool {
    if is_group(expr) || is_negative_number(expr) {
        return true;
    }
    if matches!(expr, Expr::Rat(value) if !value.is_integer()) {
        return true;
    }
    matches!(expr, Expr::Mul(items) if items.first().is_some_and(is_negative_number))
}

pub(super) fn needs_denominator_parens(expr: &Expr) -> bool {
    needs_factor_parens(expr)
        || matches!(expr, Expr::Mul(_))
        || matches!(expr, Expr::Rat(value) if !value.is_integer())
        || matches!(
            expr,
            Expr::Pow(base, exp) if negative_exponent(exp).is_some() && !base.is_matrix_valued()
        )
}

pub(super) fn needs_pow_base_parens(expr: &Expr) -> bool {
    matches!(
        expr,
        Expr::Add(_) | Expr::Mul(_) | Expr::Pow(_, _) | Expr::Rel(..)
    ) || is_negative_number(expr)
        || matches!(expr, Expr::Rat(value) if !value.is_integer())
}

pub(super) fn needs_pow_exp_parens(expr: &Expr) -> bool {
    if is_negative_number(expr) {
        return true;
    }
    match expr {
        Expr::Add(_) | Expr::Mul(_) | Expr::Pow(_, _) | Expr::Rel(..) => true,
        Expr::Rat(value) => !value.is_integer(),
        _ => false,
    }
}
