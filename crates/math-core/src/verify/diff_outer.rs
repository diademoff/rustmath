//! Outer derivative helpers for roots and logarithms.

use crate::ast::{Expr, Unsupported};

use super::diff::{div, mul, one, pow, sub};

pub(super) fn root_outer(args: &[Expr]) -> Result<Expr, Unsupported> {
    let [degree, radicand] = args else {
        return Err(Unsupported::OutOfScope("root_arity"));
    };
    let exponent = sub(pow(degree.clone(), Expr::int(-1)), one());
    Ok(div(pow(radicand.clone(), exponent), degree.clone()))
}

pub(super) fn log_outer(args: &[Expr]) -> Result<Expr, Unsupported> {
    let [argument, base] = args else {
        return Err(Unsupported::OutOfScope("log_arity"));
    };
    Ok(div(
        one(),
        mul(vec![argument.clone(), Expr::ln(base.clone())]),
    ))
}
