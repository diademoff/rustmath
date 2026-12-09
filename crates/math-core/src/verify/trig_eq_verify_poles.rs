//! Independent empty-set proofs for `tan(u) = ±tan(v)` and `cot(u) = ±cot(v)`
//! when every periodic solution candidate lies on a function pole.

use crate::ast::{Expr, FuncKind, MathConst, SymbolId};
use crate::num::{Int, Rat};

use super::exact_eval;

/// True when `left = right` is `±f(k1*x + b1*pi) = ±f(k2*x + b2*pi)` for
/// `f ∈ {tan, cot}` and every algebraic candidate hits a pole of `f`.
pub(super) fn tan_cot_pair_all_poles(left: &Expr, right: &Expr) -> bool {
    let (Some((s1, k1, u)), Some((s2, k2, v))) = (signed_tan_cot(left), signed_tan_cot(right))
    else {
        return false;
    };
    if k1 != k2 {
        return false;
    }
    let mut syms = u.free_symbols();
    syms.extend(v.free_symbols());
    if syms.len() != 1 {
        return false;
    }
    let Some(var) = syms.into_iter().next() else {
        return false;
    };
    let (Some((a1, b1)), Some((mut a2, mut b2))) = (linear_pi_arg(u, &var), linear_pi_arg(v, &var))
    else {
        return false;
    };
    if s1 != s2 {
        a2 = a2.neg_val();
        b2 = b2.neg_val();
    }
    all_residues_poles(k1, &a1, &b1, &a2, &b2).unwrap_or(false)
}

fn all_residues_poles(kind: FuncKind, a1: &Rat, b1: &Rat, a2: &Rat, b2: &Rat) -> Option<bool> {
    let slope = a1.checked_sub(a2).ok()?;
    let rhs_pi = b2.checked_sub(b1).ok()?;
    if slope.is_zero() {
        return Some(!rhs_pi.is_integer());
    }
    let base_pi = rhs_pi.checked_div(&slope).ok()?;
    let period_pi = Rat::one().checked_div(&slope.abs()).ok()?;
    let u0 = a1.checked_mul(&base_pi).ok()?.checked_add(b1).ok()?;
    let step = a1.checked_mul(&period_pi).ok()?;
    let q = step.denom().to_i64()?;
    if !(1..=16).contains(&q) {
        return Some(false);
    }
    let half = Rat::new(Int::from_i64(1), Int::from_i64(2)).ok()?;
    Some((0..q).all(|r| {
        let Ok(angle) = step
            .checked_mul(&Rat::from_i64(r))
            .and_then(|shift| u0.checked_add(&shift))
        else {
            return false;
        };
        if kind == FuncKind::Tan {
            angle.checked_sub(&half).is_ok_and(|v| v.is_integer())
        } else {
            angle.is_integer()
        }
    }))
}

fn signed_tan_cot(expr: &Expr) -> Option<(bool, FuncKind, &Expr)> {
    if let Expr::Func(kind @ (FuncKind::Tan | FuncKind::Cot), args) = expr
        && let [arg] = args.as_slice()
    {
        return Some((true, *kind, arg));
    }
    let Expr::Mul(items) = expr else {
        return None;
    };
    let mut sign = true;
    let mut found = None;
    for item in items {
        if let Some(r) = exact_eval::constant_rational(item) {
            if r.is_one() {
                continue;
            }
            if r.neg_val().is_one() {
                sign = !sign;
                continue;
            }
            return None;
        }
        if found.is_some() {
            return None;
        }
        if let Expr::Func(kind @ (FuncKind::Tan | FuncKind::Cot), args) = item
            && let [arg] = args.as_slice()
        {
            found = Some((*kind, arg));
        } else {
            return None;
        }
    }
    let (kind, arg) = found?;
    Some((sign, kind, arg))
}

/// Extracts `(a, b)` from `a*var + b*pi` with rational `a, b`.
fn linear_pi_arg(expr: &Expr, var: &SymbolId) -> Option<(Rat, Rat)> {
    let mut terms = Vec::new();
    flatten_add(expr, &mut terms);
    let (mut a, mut b) = (Rat::zero(), Rat::zero());
    for term in terms {
        if let Some(coeff) = var_coeff(term, var) {
            a = a.checked_add(&coeff).ok()?;
        } else if let Some(coeff) = pi_coeff(term) {
            b = b.checked_add(&coeff).ok()?;
        } else if exact_eval::constant_rational(term).is_some_and(|r| r.is_zero()) {
            continue;
        } else {
            return None;
        }
    }
    Some((a, b))
}

fn var_coeff(term: &Expr, var: &SymbolId) -> Option<Rat> {
    if matches!(term, Expr::Symbol(name) if name == var) {
        return Some(Rat::one());
    }
    let Expr::Mul(items) = term else {
        return None;
    };
    let mut coeff = Rat::one();
    let mut saw_var = false;
    for item in items {
        if matches!(item, Expr::Symbol(name) if name == var) && !saw_var {
            saw_var = true;
        } else {
            let r = exact_eval::constant_rational(item)?;
            coeff = coeff.checked_mul(&r).ok()?;
        }
    }
    saw_var.then_some(coeff)
}

fn pi_coeff(term: &Expr) -> Option<Rat> {
    if matches!(term, Expr::Const(MathConst::Pi)) {
        return Some(Rat::one());
    }
    let Expr::Mul(items) = term else {
        return None;
    };
    let mut coeff = Rat::one();
    let mut saw_pi = false;
    for item in items {
        if matches!(item, Expr::Const(MathConst::Pi)) && !saw_pi {
            saw_pi = true;
        } else {
            let r = exact_eval::constant_rational(item)?;
            coeff = coeff.checked_mul(&r).ok()?;
        }
    }
    saw_pi.then_some(coeff)
}

fn flatten_add<'a>(expr: &'a Expr, out: &mut Vec<&'a Expr>) {
    match expr {
        Expr::Add(items) => {
            for item in items {
                flatten_add(item, out);
            }
        }
        other => out.push(other),
    }
}
