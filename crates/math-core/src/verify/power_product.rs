//! Independent reductions for nested powers and repeated products.

use crate::ast::{Expr, MathConst};
use crate::num::Rat;

const MAX_DEPTH: usize = 64;

/// Reduces `(u^m)^n -> u^(m*n)` for an integer `n`, preserving real-domain validity.
pub(crate) fn nested_power_reduction(base: &Expr, exponent: &Expr) -> Option<Expr> {
    let Expr::Pow(inner, inner_exp) = base else {
        return None;
    };
    let outer = super::exact_eval::constant_rational(exponent)?;
    if !outer.is_integer() || outer.is_zero() {
        return None;
    }
    if outer.is_negative() {
        if !inner.free_symbols().is_empty()
            && !super::exact_eval::constant_rational(inner_exp)
                .is_some_and(|v| v.is_integer() && v.is_positive())
        {
            return None;
        }
        if inner.free_symbols().is_empty() && !const_is_provably_nonzero(inner) {
            return None;
        }
    }
    if let Some(value) = super::exact_eval::constant_rational(inner_exp) {
        if value.is_negative()
            && inner.free_symbols().is_empty()
            && !const_is_provably_nonzero(inner)
        {
            return None;
        }
        if is_even_denom(&value) && inner.free_symbols().is_empty() && !is_nonneg_const(inner) {
            return None;
        }
        let combined = value.checked_mul(&outer).ok()?;
        if combined.is_one() {
            return Some((**inner).clone());
        }
        return Some(Expr::pow((**inner).clone(), rat_to_expr(&combined)));
    }
    if inner.free_symbols().is_empty() && !super::exact_eval::is_provably_positive_const(inner) {
        return None;
    }
    let mut factors = vec![(**inner_exp).clone(), rat_to_expr(&outer)];
    factors.sort();
    Some(Expr::pow((**inner).clone(), Expr::mul(factors)))
}

/// Reduces products of powers sharing bases (e.g. `x^(1/2) * x^(1/4) -> x^(3/4)`,
/// `u^a * u^a -> u^(2a)`, `a^(-1/2)*b^(1/4)*a^(1/2)*b^(3/4) -> b`).
pub(crate) fn power_product_reduction(items: &[Expr]) -> Option<Expr> {
    let mut flat = Vec::new();
    if !flatten_mul_refs_in(items, &mut flat, 0) {
        return None;
    }
    if let Some(grouped) = combine_rational_exponents(&flat) {
        return Some(grouped);
    }
    combine_identical_symbolic_exponents(&flat)
}

fn combine_rational_exponents(flat: &[&Expr]) -> Option<Expr> {
    let mut groups: Vec<(&Expr, Rat, usize, bool, bool)> = Vec::new();
    let mut other: Vec<Expr> = Vec::new();
    for &item in flat {
        if let Expr::Pow(b, e) = item
            && let Some(r) = super::exact_eval::constant_rational(e)
        {
            let neg_or_zero = r.is_negative() || r.is_zero();
            let even_den = is_even_denom(&r);
            if let Some(slot) = groups.iter_mut().find(|g| g.0 == b.as_ref()) {
                slot.1 = slot.1.checked_add(&r).ok()?;
                slot.2 += 1;
                slot.3 |= neg_or_zero;
                slot.4 |= even_den;
            } else {
                groups.push((b.as_ref(), r, 1, neg_or_zero, even_den));
            }
        } else {
            other.push(item.clone());
        }
    }
    // Also fold bare base occurrences `b` (exponent 1) into existing groups with same base.
    let mut kept_other = Vec::with_capacity(other.len());
    for item in other {
        if let Some(slot) = groups.iter_mut().find(|g| g.0 == &item) {
            slot.1 = slot.1.checked_add(&Rat::one()).ok()?;
            slot.2 += 1;
        } else {
            kept_other.push(item);
        }
    }
    if !groups.iter().any(|g| g.2 >= 2) {
        return None;
    }
    let mut out = kept_other;
    for (base, total, count, had_nonpos, had_even) in groups {
        if count >= 2 && base.free_symbols().is_empty() {
            if had_nonpos && !const_is_provably_nonzero(base) {
                return None;
            }
            if had_even && !is_nonneg_const(base) {
                return None;
            }
        }
        if total.is_zero() {
            continue;
        }
        out.push(rat_power(base, &total));
    }
    match out.len() {
        0 => Some(Expr::int(1)),
        1 => out.into_iter().next(),
        _ => {
            out.sort();
            Some(Expr::mul(out))
        }
    }
}

fn combine_identical_symbolic_exponents(flat: &[&Expr]) -> Option<Expr> {
    let mut base: Option<&Expr> = None;
    let mut exponents: Vec<&Expr> = Vec::new();
    for &item in flat {
        let Expr::Pow(item_base, item_exp) = item else {
            return None;
        };
        match base {
            Some(existing) if existing == item_base.as_ref() => {}
            Some(_) => return None,
            None => base = Some(item_base),
        }
        exponents.push(item_exp);
    }
    if exponents.len() < 2 {
        return None;
    }
    let first = exponents[0];
    if !exponents.iter().all(|item| *item == first) {
        return None;
    }
    let base = base?;
    if base.free_symbols().is_empty() && !super::exact_eval::is_provably_positive_const(base) {
        return None;
    }
    let count = i64::try_from(exponents.len()).ok()?;
    Some(Expr::pow(
        base.clone(),
        Expr::mul(vec![Expr::int(count), first.clone()]),
    ))
}

fn is_even_denom(value: &Rat) -> bool {
    value
        .denom()
        .checked_rem_euclid(&crate::num::Int::from_i64(2))
        .is_ok_and(|rem| rem.is_zero())
}

fn is_nonneg_const(expr: &Expr) -> bool {
    matches!(expr, Expr::Const(MathConst::E | MathConst::Pi))
        || super::exact_eval::as_rat(expr).is_some_and(|v| !v.is_negative())
}

fn rat_power(base: &Expr, power: &Rat) -> Expr {
    if power.is_one() {
        base.clone()
    } else {
        Expr::pow(base.clone(), rat_to_expr(power))
    }
}

fn rat_to_expr(value: &Rat) -> Expr {
    if value.is_integer() {
        Expr::Int(value.numer())
    } else {
        Expr::Rat(value.clone())
    }
}

fn flatten_mul_refs_in<'a>(items: &'a [Expr], out: &mut Vec<&'a Expr>, depth: usize) -> bool {
    if depth > MAX_DEPTH {
        return false;
    }
    for item in items {
        match item {
            Expr::Mul(nested) => {
                if !flatten_mul_refs_in(nested, out, depth + 1) {
                    return false;
                }
            }
            other => out.push(other),
        }
    }
    true
}

/// Cancels exact rational powers of positive math constants (`e`, `pi`) in a
/// variable-free product (e.g. `e * e^(-1) -> 1`, `e * (-e)^(-1) -> -1`).
pub(crate) fn const_power_cancel(expr: &Expr) -> Option<Expr> {
    let Expr::Mul(items) = expr else {
        return None;
    };
    if !expr.free_symbols().is_empty() {
        return None;
    }
    let mut coeff = Rat::one();
    let mut consts = std::collections::BTreeMap::<MathConst, Rat>::new();
    for factor in items {
        collect_const_factor(factor, &Rat::one(), &mut coeff, &mut consts, 0)?;
    }
    if consts.is_empty() || !consts.values().all(Rat::is_zero) {
        return None;
    }
    Some(rat_to_expr(&coeff))
}

fn const_is_provably_nonzero(expr: &Expr) -> bool {
    super::exact_eval::constant_expr_value(expr).is_some_and(|v| !v.is_zero())
        || super::domain_filter_log_ext::is_interval_nonzero(expr)
}

fn is_strictly_positive_const_base(expr: &Expr, depth: usize) -> bool {
    if depth > MAX_DEPTH {
        return false;
    }
    match expr {
        Expr::Const(MathConst::E | MathConst::Pi) => true,
        Expr::Int(v) => v.is_positive(),
        Expr::Rat(r) => r.is_positive(),
        Expr::Mul(items) => {
            !items.is_empty()
                && items
                    .iter()
                    .all(|item| is_strictly_positive_const_base(item, depth + 1))
        }
        Expr::Pow(base, exp) => {
            is_strictly_positive_const_base(base, depth + 1)
                && super::exact_eval::as_rat(exp).is_some()
        }
        _ => false,
    }
}

fn collect_const_factor(
    factor: &Expr,
    scale: &Rat,
    coeff: &mut Rat,
    consts: &mut std::collections::BTreeMap<MathConst, Rat>,
    depth: usize,
) -> Option<()> {
    if depth > MAX_DEPTH {
        return None;
    }
    if let Some(value) = super::exact_eval::as_rat(factor) {
        if !scale.is_integer() {
            return None;
        }
        let k = i32::try_from(scale.numer().to_i64()?).ok()?;
        if k.unsigned_abs() > 16 || (value.is_zero() && (depth > 0 || k <= 0)) {
            return None;
        }
        *coeff = coeff.checked_mul(&value.checked_pow(k).ok()?).ok()?;
        return Some(());
    }
    match factor {
        Expr::Mul(nested) if scale.is_integer() => {
            for item in nested {
                collect_const_factor(item, scale, coeff, consts, depth + 1)?;
            }
            Some(())
        }
        Expr::Const(c @ (MathConst::E | MathConst::Pi)) => add_const_exp(consts, *c, scale),
        Expr::Pow(base, exp) => {
            let e = super::exact_eval::as_rat(exp)?;
            if !(is_strictly_positive_const_base(base, depth + 1)
                || (scale.is_integer() && e.is_integer()))
            {
                return None;
            }
            let next_scale = scale.checked_mul(&e).ok()?;
            collect_const_factor(base, &next_scale, coeff, consts, depth + 1)
        }
        _ => None,
    }
}

fn add_const_exp(
    consts: &mut std::collections::BTreeMap<MathConst, Rat>,
    constant: MathConst,
    delta: &Rat,
) -> Option<()> {
    let next = match consts.get(&constant) {
        Some(prev) => prev.checked_add(delta).ok()?,
        None => delta.clone(),
    };
    consts.insert(constant, next);
    Some(())
}
