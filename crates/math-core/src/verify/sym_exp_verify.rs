//! Independent TCB equivalence checker for symbolic-exponent Laurent polynomials.
//!
//! Zero solver imports: normalizes both sides into exact `SymExpPoly` fractions
//! `(N_1 / D_1, N_2 / D_2)` and checks `N_1 * D_2 == N_2 * D_1`. Domain guards
//! (`Positive(base)`, `NonNegative(base)`, `NonZero(base)`, `NonZero(denom)`)
//! are independently enforced by `domain_check::check_domain`.

#![forbid(unsafe_code)]

use std::collections::BTreeSet;

use crate::ast::{BaseSet, Constraint, Domain, Expr, FuncKind, MathConst, SymbolId};
use crate::poly::sym_exp::SymExpPoly;

/// True when `left` and `right` represent the exact same symbolic-exponent
/// rational expression over positive bases (strictly excluding `Sqrt`/`Root`).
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
    fractions_equal(&n1, &d1, &n2, &d2)
}

/// Domain-checked equivalence for monomial `Sqrt`/`Root` expressions:
/// requires `BaseSet::Real` and `Positive(sym)` in `domain` for EVERY symbol
/// appearing under any `Sqrt`/`Root` (so `sqrt(x^2) = x` is rejected without `x > 0`).
pub(super) fn equivalent_radicals_in_domain(left: &Expr, right: &Expr, domain: &Domain) -> bool {
    if domain.base_set != BaseSet::Real {
        return false;
    }
    let mut rad_syms = BTreeSet::new();
    let has_rad = collect_radical_syms(left, false, &mut rad_syms)
        | collect_radical_syms(right, false, &mut rad_syms);
    if !has_rad {
        return false;
    }
    let required: BTreeSet<Constraint> = rad_syms
        .into_iter()
        .map(|s| Constraint::Positive(Expr::Symbol(s)))
        .collect();
    if !required.is_empty() && super::domain_check_imply::covers_set(domain, &required).is_err() {
        return false;
    }
    let Ok(Some((n1, d1))) = SymExpPoly::from_expr_fraction_radicals(left, 0) else {
        return false;
    };
    let Ok(Some((n2, d2))) = SymExpPoly::from_expr_fraction_radicals(right, 0) else {
        return false;
    };
    fractions_equal(&n1, &d1, &n2, &d2)
}

fn fractions_equal(n1: &SymExpPoly, d1: &SymExpPoly, n2: &SymExpPoly, d2: &SymExpPoly) -> bool {
    if d1.is_zero() || d2.is_zero() {
        return false;
    }
    let (Ok(lhs), Ok(rhs)) = (n1.checked_mul(d2), n2.checked_mul(d1)) else {
        return false;
    };
    lhs == rhs
}

fn collect_radical_syms(expr: &Expr, in_rad: bool, out: &mut BTreeSet<SymbolId>) -> bool {
    match expr {
        Expr::Symbol(s) => {
            if in_rad {
                out.insert(s.clone());
            }
            false
        }
        Expr::Func(FuncKind::Sqrt | FuncKind::Root, args) => {
            for a in args {
                collect_radical_syms(a, true, out);
            }
            true
        }
        Expr::Add(xs) | Expr::Mul(xs) | Expr::Func(_, xs) => xs
            .iter()
            .fold(false, |acc, x| acc | collect_radical_syms(x, in_rad, out)),
        Expr::Pow(b, e) => {
            collect_radical_syms(b, in_rad, out) | collect_radical_syms(e, in_rad, out)
        }
        _ => false,
    }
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
