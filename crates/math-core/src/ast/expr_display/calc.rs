//! Rendering for derivatives, limits, integrals, evaluation bars and sums.

use core::fmt;

use super::super::{Expr, LimitDir};
use super::m4::write_m4;

pub(super) fn write_calculus(expr: &Expr, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    match expr {
        Expr::Deriv { body, var, order } => write_deriv(f, body, var.as_ref(), *order),
        Expr::Limit {
            body,
            var,
            point,
            dir,
        } => write_limit(f, body, var.as_ref(), point, *dir),
        Expr::Integral { body, var, bounds } => write_integral(f, body, var.as_ref(), bounds),
        Expr::EvalBar {
            body,
            var,
            lower,
            upper,
        } => write_eval_bar(f, body, var.as_ref(), lower, upper),
        _ => write_m4(expr, f),
    }
}

fn write_deriv(
    f: &mut fmt::Formatter<'_>,
    body: &Expr,
    var: Option<&super::super::SymbolId>,
    order: u8,
) -> fmt::Result {
    match (var, order) {
        (Some(name), 1) => write!(f, "d/d{name}({body})"),
        (Some(name), order) => write!(f, "d^{order}/d{name}^{order}({body})"),
        (None, 1) => write!(f, "d({body})"),
        (None, order) => write!(f, "d^{order}({body})"),
    }
}

fn write_limit(
    f: &mut fmt::Formatter<'_>,
    body: &Expr,
    var: Option<&super::super::SymbolId>,
    point: &Expr,
    dir: LimitDir,
) -> fmt::Result {
    let arrow = if point.is_pos_infinity() || point.is_neg_infinity() {
        "->"
    } else {
        match dir {
            LimitDir::Both => "->",
            LimitDir::Left => "->-",
            LimitDir::Right => "->+",
        }
    };
    match var {
        Some(name) => write!(f, "lim({body}, {name}{arrow}{point})"),
        None => write!(f, "lim({body}, {arrow}{point})"),
    }
}

fn write_integral(
    f: &mut fmt::Formatter<'_>,
    body: &Expr,
    var: Option<&super::super::SymbolId>,
    bounds: &Option<(Box<Expr>, Box<Expr>)>,
) -> fmt::Result {
    match (var, bounds) {
        (Some(name), Some((lower, upper))) => {
            write!(f, "integral({body}, {name}, {lower}, {upper})")
        }
        (None, Some((lower, upper))) => write!(f, "integral({body}, {lower}, {upper})"),
        (Some(name), None) => write!(f, "integral({body}, {name})"),
        (None, None) => write!(f, "integral({body})"),
    }
}

fn write_eval_bar(
    f: &mut fmt::Formatter<'_>,
    body: &Expr,
    var: Option<&super::super::SymbolId>,
    lower: &Expr,
    upper: &Expr,
) -> fmt::Result {
    match var {
        Some(name) => write!(f, "evalbar({body}, {name}, {lower}, {upper})"),
        None => write!(f, "evalbar({body}, {lower}, {upper})"),
    }
}
