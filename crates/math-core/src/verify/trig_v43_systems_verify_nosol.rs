//! Independent TCB `NoSolution` refutation certificates for multivariable
//! trigonometric systems.

#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{Expr, FuncKind, RelOp, SymbolId};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;

use super::super::exact_eval;
use super::ext::compare_const;

pub(super) fn prove_no_solution(vars: &[SymbolId], eqs: &[&Expr], ineqs: &[&Expr]) -> bool {
    if contradictory_box_bounds(vars, ineqs) {
        return true;
    }
    if eqs.iter().any(|eq| single_eq_bound_impossible(eq)) {
        return true;
    }
    if eqs.len() == 2 && vars.len() == 2 {
        return sum_to_product_impossible(eqs[0], eqs[1], &vars[0], &vars[1])
            || prod_to_sum_impossible(eqs[0], eqs[1], &vars[0], &vars[1]);
    }
    false
}

fn contradictory_box_bounds(vars: &[SymbolId], ineqs: &[&Expr]) -> bool {
    for var in vars {
        let mut lowers: Vec<(Expr, bool)> = Vec::new();
        let mut uppers: Vec<(Expr, bool)> = Vec::new();
        for ineq in ineqs {
            if let Some((is_lo, closed, bound)) = extract_var_bound(ineq, var) {
                if is_lo {
                    lowers.push((bound, closed));
                } else {
                    uppers.push((bound, closed));
                }
            }
        }
        for (lo, lc) in &lowers {
            for (hi, hc) in &uppers {
                if let Some(ord) = compare_const(lo, hi)
                    && (ord == Ordering::Greater || (ord == Ordering::Equal && !(*lc && *hc)))
                {
                    return true;
                }
            }
        }
    }
    false
}

fn extract_var_bound(ineq: &Expr, var: &SymbolId) -> Option<(bool, bool, Expr)> {
    let Expr::Rel(op, l, r) = ineq else {
        return None;
    };
    if matches!(l.as_ref(), Expr::Symbol(s) if s == var) && r.free_symbols().is_empty() {
        return match op {
            RelOp::Gt => Some((true, false, r.as_ref().clone())),
            RelOp::Ge => Some((true, true, r.as_ref().clone())),
            RelOp::Lt => Some((false, false, r.as_ref().clone())),
            RelOp::Le => Some((false, true, r.as_ref().clone())),
            _ => None,
        };
    }
    if matches!(r.as_ref(), Expr::Symbol(s) if s == var) && l.free_symbols().is_empty() {
        return match op {
            RelOp::Lt => Some((true, false, l.as_ref().clone())),
            RelOp::Le => Some((true, true, l.as_ref().clone())),
            RelOp::Gt => Some((false, false, l.as_ref().clone())),
            RelOp::Ge => Some((false, true, l.as_ref().clone())),
            _ => None,
        };
    }
    None
}

fn single_eq_bound_impossible(eq: &Expr) -> bool {
    let Expr::Rel(RelOp::Eq, l, r) = eq else {
        return false;
    };
    let diff = Expr::add(vec![
        l.as_ref().clone(),
        Expr::mul(vec![Expr::int(-1), r.as_ref().clone()]),
    ]);
    let mut max_sum = Rat::zero();
    let mut const_val = QuadSurd::from_rat(&Rat::zero());
    for term in flatten_add(&diff) {
        if term.free_symbols().is_empty() {
            let Some(v) = exact_eval::constant_expr_value(term) else {
                return false;
            };
            let Ok(next) = const_val.checked_add(&v) else {
                return false;
            };
            const_val = next;
        } else if let Some(coeff) = bounded_sin_cos_coeff(term) {
            let Ok(next) = max_sum.checked_add(&coeff.abs()) else {
                return false;
            };
            max_sum = next;
        } else {
            return false;
        }
    }
    let limit = QuadSurd::from_rat(&max_sum);
    let abs_c = match const_val.sign_real().ok() {
        Some(Ordering::Less) => QuadSurd::from_rat(&Rat::zero())
            .checked_sub(&const_val)
            .ok(),
        Some(_) => Some(const_val),
        None => None,
    };
    abs_c.is_some_and(|c| c.cmp_real(&limit).ok() == Some(Ordering::Greater))
}

fn bounded_sin_cos_coeff(term: &Expr) -> Option<Rat> {
    match term {
        Expr::Func(FuncKind::Sin | FuncKind::Cos, a) if a.len() == 1 => Some(Rat::one()),
        Expr::Mul(xs) => {
            let mut coeff = Rat::one();
            let mut trig = false;
            for x in xs {
                if let Some(r) = exact_eval::constant_rational(x) {
                    coeff = coeff.checked_mul(&r).ok()?;
                } else if !trig
                    && matches!(x, Expr::Func(FuncKind::Sin | FuncKind::Cos, a) if a.len() == 1)
                {
                    trig = true;
                } else {
                    return None;
                }
            }
            trig.then_some(coeff)
        }
        _ => None,
    }
}

fn sum_to_product_impossible(e0: &Expr, e1: &Expr, x: &SymbolId, y: &SymbolId) -> bool {
    let (Some((k0, a)), Some((k1, b))) = (
        extract_sum_diff_trig(e0, x, y),
        extract_sum_diff_trig(e1, x, y),
    ) else {
        return false;
    };
    if k0 == k1 {
        return false;
    }
    let Ok(sq) = a
        .checked_mul(&a)
        .and_then(|aa| b.checked_mul(&b).and_then(|bb| aa.checked_add(&bb)))
    else {
        return false;
    };
    sq.cmp_real(&QuadSurd::from_rat(&Rat::from_i64(4))).ok() == Some(Ordering::Greater)
}

fn extract_sum_diff_trig(eq: &Expr, x: &SymbolId, y: &SymbolId) -> Option<(FuncKind, QuadSurd)> {
    let Expr::Rel(RelOp::Eq, l, r) = eq else {
        return None;
    };
    let (lhs, rhs) = if r.free_symbols().is_empty() {
        (l.as_ref(), r.as_ref())
    } else if l.free_symbols().is_empty() {
        (r.as_ref(), l.as_ref())
    } else {
        return None;
    };
    let val = exact_eval::constant_expr_value(rhs)?;
    let terms = flatten_add(lhs);
    if terms.len() != 2 {
        return None;
    }
    let (k0, v0, c0) = single_trig_var(terms[0])?;
    let (k1, v1, c1) = single_trig_var(terms[1])?;
    if k0 != k1
        || !matches!(k0, FuncKind::Sin | FuncKind::Cos)
        || c0.abs() != Rat::one()
        || c1.abs() != Rat::one()
    {
        return None;
    }
    ((v0 == x && v1 == y) || (v0 == y && v1 == x)).then_some((k0, val))
}

fn single_trig_var(term: &Expr) -> Option<(FuncKind, &SymbolId, Rat)> {
    if let Expr::Func(k, a) = term
        && let [Expr::Symbol(s)] = a.as_slice()
    {
        return Some((*k, s, Rat::one()));
    }
    let Expr::Mul(xs) = term else {
        return None;
    };
    let (mut c, mut found) = (Rat::one(), None);
    for x in xs {
        if let Some(r) = exact_eval::constant_rational(x) {
            c = c.checked_mul(&r).ok()?;
        } else if found.is_none()
            && let Expr::Func(k, a) = x
            && let [Expr::Symbol(s)] = a.as_slice()
        {
            found = Some((*k, s));
        } else {
            return None;
        }
    }
    found.map(|(k, s)| (k, s, c))
}

fn prod_to_sum_impossible(e0: &Expr, e1: &Expr, x: &SymbolId, y: &SymbolId) -> bool {
    let (Some((k0a, k0b, a)), Some((k1a, k1b, b))) =
        (extract_prod_trig(e0, x, y), extract_prod_trig(e1, x, y))
    else {
        return false;
    };
    let compatible = (k0a == FuncKind::Sin
        && k0b == FuncKind::Sin
        && k1a == FuncKind::Cos
        && k1b == FuncKind::Cos)
        || (k0a == FuncKind::Cos
            && k0b == FuncKind::Cos
            && k1a == FuncKind::Sin
            && k1b == FuncKind::Sin)
        || (k0a == FuncKind::Sin
            && k0b == FuncKind::Cos
            && k1a == FuncKind::Cos
            && k1b == FuncKind::Sin)
        || (k0a == FuncKind::Cos
            && k0b == FuncKind::Sin
            && k1a == FuncKind::Sin
            && k1b == FuncKind::Cos);
    if !compatible {
        return false;
    }
    let one = QuadSurd::from_rat(&Rat::one());
    let neg_one = QuadSurd::from_rat(&Rat::from_i64(-1));
    [a.checked_add(&b).ok(), a.checked_sub(&b).ok()]
        .into_iter()
        .flatten()
        .any(|v| {
            v.cmp_real(&one).ok() == Some(Ordering::Greater)
                || v.cmp_real(&neg_one).ok() == Some(Ordering::Less)
        })
}

fn extract_prod_trig(
    eq: &Expr,
    x: &SymbolId,
    y: &SymbolId,
) -> Option<(FuncKind, FuncKind, QuadSurd)> {
    let Expr::Rel(RelOp::Eq, l, r) = eq else {
        return None;
    };
    let (lhs, rhs) = if r.free_symbols().is_empty() {
        (l.as_ref(), r.as_ref())
    } else if l.free_symbols().is_empty() {
        (r.as_ref(), l.as_ref())
    } else {
        return None;
    };
    let val = exact_eval::constant_expr_value(rhs)?;
    let Expr::Mul(xs) = lhs else {
        return None;
    };
    let (mut kx, mut ky) = (None, None);
    for item in xs {
        let Expr::Func(k @ (FuncKind::Sin | FuncKind::Cos), a) = item else {
            return None;
        };
        let [Expr::Symbol(s)] = a.as_slice() else {
            return None;
        };
        if s == x && kx.is_none() {
            kx = Some(*k);
        } else if s == y && ky.is_none() {
            ky = Some(*k);
        } else {
            return None;
        }
    }
    Some((kx?, ky?, val))
}

fn flatten_add(expr: &Expr) -> Vec<&Expr> {
    match expr {
        Expr::Add(xs) => xs.iter().flat_map(flatten_add).collect(),
        other => vec![other],
    }
}
