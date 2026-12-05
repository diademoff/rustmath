//! Outer derivative helpers for roots and logarithms.

use crate::ast::{Expr, Unsupported};
use crate::num::{Int, Rat};

use super::deriv_rules::{div, mul, one, pow, rat_expr, sub};

pub(super) fn root_outer(args: &[Expr]) -> Result<Expr, Unsupported> {
    let [degree, radicand] = args else {
        return Err(Unsupported::OutOfScope("root_arity"));
    };
    if let Expr::Int(n) = degree
        && n.is_positive()
        && let Ok(inv) = Rat::new(Int::one(), n.clone())
        && let Ok(exp) = inv.checked_sub(&Rat::one())
    {
        return Ok(mul(vec![
            Expr::Rat(inv),
            pow(radicand.clone(), rat_expr(exp)),
        ]));
    }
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
