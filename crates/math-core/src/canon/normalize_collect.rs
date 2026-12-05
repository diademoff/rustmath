//! Small collection helpers used by canonicalization.

use crate::ast::Expr;

pub(super) fn collect_sum(mut terms: Vec<Expr>) -> Expr {
    if terms.is_empty() {
        Expr::int(0)
    } else if terms.len() == 1 {
        terms.remove(0)
    } else {
        Expr::add(terms)
    }
}

pub(super) fn collect_product(mut factors: Vec<Expr>) -> Expr {
    if factors.is_empty() {
        Expr::int(1)
    } else if factors.len() == 1 {
        factors.remove(0)
    } else {
        Expr::mul(factors)
    }
}
