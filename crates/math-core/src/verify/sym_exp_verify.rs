//! Independent TCB equivalence checker for symbolic-exponent Laurent polynomials.
//!
//! Zero solver imports: normalizes both sides into exact `SymExpPoly` fractions
//! `(N_1 / D_1, N_2 / D_2)` and checks `N_1 * D_2 == N_2 * D_1`. Domain guards
//! (`Positive(base)`, `NonNegative(base)`, `NonZero(base)`, `NonZero(denom)`)
//! are independently enforced by `domain_check::check_domain`.

#![forbid(unsafe_code)]

use crate::ast::{Expr, MathConst};
use crate::poly::sym_exp::SymExpPoly;

/// True when `left` and `right` represent the exact same symbolic-exponent
/// rational expression over positive bases.
pub(super) fn equivalent(left: &Expr, right: &Expr) -> bool {
    if !has_sym_exp_or_const(left) && !has_sym_exp_or_const(right) {
        return false;
    }
    let Ok(Some((n1, d1))) = SymExpPoly::from_expr_fraction(left, 0) else {
        return false;
    };
    let Ok(Some((n2, d2))) = SymExpPoly::from_expr_fraction(right, 0) else {
        return false;
    };
    if d1.is_zero() || d2.is_zero() {
        return false;
    }
    let Ok(lhs) = n1.checked_mul(&d2) else {
        return false;
    };
    let Ok(rhs) = n2.checked_mul(&d1) else {
        return false;
    };
    lhs == rhs
}

fn has_sym_exp_or_const(expr: &Expr) -> bool {
    match expr {
        Expr::Const(MathConst::E | MathConst::Pi) => true,
        Expr::Pow(b, e) => {
            !e.free_symbols().is_empty()
                || super::exact_eval::constant_rational(e).is_some_and(|r| !r.is_integer())
                || has_sym_exp_or_const(b)
                || has_sym_exp_or_const(e)
        }
        _ => expr.any_child(has_sym_exp_or_const),
    }
}
