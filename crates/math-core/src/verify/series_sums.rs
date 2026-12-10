//! Independent exact sums for convergent infinite series.
//!
//! Only geometric, telescoping and identically-zero bodies are recomputed here.
//! Any claimed sum that cannot be reproduced fails closed.

use core::cmp::Ordering;

use crate::ast::{Expr, FuncKind, SymbolId, VerifyFailure};
use crate::num::Rat;
use crate::poly::rational::extract_rational;
use crate::poly::unipoly::UniPoly;

use super::domain_check::substitute_expr;
use super::exact_eval_root::normalize_const_sqrts;
use super::m4_support::{int_value, is_zero, rat_value, same, sign_of};
use super::numeric_eval::rat_expr;
use super::series_conv_tests::pseries_power;
use super::series_verify::{SumParts, constant_ratio, one_minus_square};

/// Shifts of `c / ((k + a)(k + b))` with an exact factor.
pub(super) struct TeleParts {
    coeff: Rat,
    shift_a: i64,
    shift_b: i64,
}

/// Detects a telescoping fraction with integer shifts.
pub(super) fn telescope_parts(body: &Expr, var: &SymbolId) -> Option<TeleParts> {
    let form = extract_rational(body, var).ok()??;
    if form.numer.degree().is_some_and(|degree| degree > 0) || form.denom.degree() != Some(2) {
        return None;
    }
    let coeff = form.numer.leading_coeff()?.clone();
    let (linear, constant) = (form.denom.coeff(1), form.denom.coeff(0));
    let disc = linear
        .checked_mul(&linear)
        .ok()?
        .checked_sub(&constant.checked_mul(&Rat::from_i64(4)).ok()?)
        .ok()?;
    let root = disc.checked_exact_sqrt().ok()??;
    let two = Rat::from_i64(2);
    let neg_b = form.denom.coeff(1).neg_val();
    let first = neg_b.checked_add(&root).ok()?.checked_div(&two).ok()?;
    let second = neg_b.checked_sub(&root).ok()?.checked_div(&two).ok()?;
    if !first.is_integer() || !second.is_integer() {
        return None;
    }
    let (mut low, mut high) = (
        first.numer().to_i64()?.checked_neg()?,
        second.numer().to_i64()?.checked_neg()?,
    );
    if low == high {
        return None;
    }
    if low > high {
        core::mem::swap(&mut low, &mut high);
    }
    Some(TeleParts {
        coeff,
        shift_a: low,
        shift_b: high,
    })
}

/// True when the absolute body `base` is provably convergent.
pub(super) fn absolute_base_converges(base: &Expr, var: &SymbolId, lower: i64) -> bool {
    if let Some(ratio) = constant_ratio(base, var, &Expr::int(0)) {
        return sign_of(&one_minus_square(&ratio)) == Some(Ordering::Greater);
    }
    if let Some(power) = pseries_power(base, var) {
        return sign_of(&Expr::add(vec![
            power,
            Expr::mul(vec![Expr::int(-1), Expr::int(1)]),
        ])) == Some(Ordering::Greater);
    }
    telescope_parts(base, var).is_some() && lower >= 1
}

/// Recomputes the exact infinite sum and rejects any mismatch.
pub(super) fn verify_sum(parts: &SumParts, sum: Option<&Expr>) -> Result<(), VerifyFailure> {
    let Some(claimed) = sum else {
        return Ok(());
    };
    let expected = expected_sum(parts).ok_or(VerifyFailure::SeriesMismatch)?;
    if same(&expected, claimed) {
        Ok(())
    } else {
        Err(VerifyFailure::SeriesMismatch)
    }
}

fn expected_sum(parts: &SumParts) -> Option<Expr> {
    if is_zero(&parts.body) {
        return Some(Expr::int(0));
    }
    if let Some(ratio) = constant_ratio(&parts.body, &parts.var, &Expr::int(0)) {
        if sign_of(&one_minus_square(&ratio)) != Some(Ordering::Greater) {
            return None;
        }
        let first = substitute_expr(&parts.body, &parts.var, &parts.lower);
        let decay = Expr::pow(
            Expr::add(vec![Expr::int(1), Expr::mul(vec![Expr::int(-1), ratio])]),
            Expr::int(-1),
        );
        return Some(Expr::mul(vec![first, decay]));
    }
    telescope_sum(parts)
}

fn telescope_sum(parts: &SumParts) -> Option<Expr> {
    let tel = telescope_parts(&parts.body, &parts.var)?;
    let lower = int_value(&parts.lower)?;
    let gap = tel.shift_b.checked_sub(tel.shift_a)?;
    if gap <= 0 {
        return None;
    }
    let base = lower.checked_add(tel.shift_a)?;
    if base < 1 {
        return None;
    }
    let mut head = Rat::zero();
    for offset in 0..gap {
        let denom = Rat::from_i64(base.checked_add(offset)?);
        head = head
            .checked_add(&Rat::one().checked_div(&denom).ok()?)
            .ok()?;
    }
    let scale = tel.coeff.checked_div(&Rat::from_i64(gap)).ok()?;
    Some(rat_expr(&scale.checked_mul(&head).ok()?))
}

const MAX_CONCRETE_TELESCOPE_GAP: i64 = 8;

/// Compares two constant/algebraic expressions after exact constant-sqrt normalization.
pub(super) fn same_with_const_sqrts(left: &Expr, right: &Expr) -> bool {
    same(&normalize_const_sqrts(left), &normalize_const_sqrts(right))
}

/// Proves `before(k) == after(k)` for every integer `k` in `[lower, upper]`.
pub(super) fn summands_equivalent_on_range(
    before: &Expr,
    after: &Expr,
    var: &SymbolId,
    lower: i64,
    upper: i64,
) -> bool {
    if same(before, after) {
        return true;
    }
    let Some((num, s, low_c, high_c)) = conjugate_sqrt_parts(before, var, lower, upper) else {
        return false;
    };
    let Ok(diff) = high_c.checked_sub(&low_c) else {
        return false;
    };
    let Ok(scale) = num.checked_div(&diff) else {
        return false;
    };
    let high_sq = linear_sqrt_expr(&s, &high_c, var);
    let low_sq = linear_sqrt_expr(&s, &low_c, var);
    let rhs = Expr::mul(vec![
        rat_expr(&scale),
        Expr::add(vec![high_sq, Expr::mul(vec![Expr::int(-1), low_sq])]),
    ]);
    same(&rhs, after)
}

/// Independently computes the exact surviving boundary sum of a concrete-bound
/// telescoping sum `sum_{var = lower}^{upper} body`.
pub(super) fn concrete_telescope_boundary(
    body: &Expr,
    var: &SymbolId,
    lower: i64,
    upper: i64,
) -> Option<Expr> {
    if upper < lower {
        return None;
    }
    concrete_rational_boundary(body, var, lower, upper)
        .or_else(|| concrete_conjugate_boundary(body, var, lower, upper))
        .or_else(|| concrete_direct_diff_boundary(body, var, lower, upper))
        .or_else(|| concrete_poly_sum(body, var, lower, upper))
}

/// Independent Faulhaber closed-form sum for polynomials of degree `<= 3`.
fn concrete_poly_sum(body: &Expr, var: &SymbolId, lower: i64, upper: i64) -> Option<Expr> {
    let poly = UniPoly::from_expr(body, var).ok()??;
    let deg = poly.degree().unwrap_or(0);
    if deg > 3 {
        return None;
    }
    let prev = lower.checked_sub(1)?;
    let mut total = Rat::zero();
    for k in 0..=deg {
        let coeff = poly.coeff(k);
        if coeff.is_zero() {
            continue;
        }
        let diff = faulhaber(k, upper)?
            .checked_sub(&faulhaber(k, prev)?)
            .ok()?;
        total = total.checked_add(&coeff.checked_mul(&diff).ok()?).ok()?;
    }
    Some(rat_expr(&total))
}

fn faulhaber(power: usize, n: i64) -> Option<Rat> {
    let n = Rat::from_i64(n);
    let n1 = n.checked_add(&Rat::one()).ok()?;
    match power {
        0 => Some(n),
        1 => n.checked_mul(&n1).ok()?.checked_div(&Rat::from_i64(2)).ok(),
        2 => {
            let two_n1 = n
                .checked_mul(&Rat::from_i64(2))
                .ok()?
                .checked_add(&Rat::one())
                .ok()?;
            n.checked_mul(&n1)
                .ok()?
                .checked_mul(&two_n1)
                .ok()?
                .checked_div(&Rat::from_i64(6))
                .ok()
        }
        3 => {
            let half = n
                .checked_mul(&n1)
                .ok()?
                .checked_div(&Rat::from_i64(2))
                .ok()?;
            half.checked_mul(&half).ok()
        }
        _ => None,
    }
}

fn concrete_rational_boundary(body: &Expr, var: &SymbolId, lower: i64, upper: i64) -> Option<Expr> {
    let tel = telescope_parts(body, var)?;
    let gap = tel.shift_b.checked_sub(tel.shift_a)?;
    if !(1..=MAX_CONCRETE_TELESCOPE_GAP).contains(&gap) {
        return None;
    }
    if range_hits_zero(lower, upper, tel.shift_a)? || range_hits_zero(lower, upper, tel.shift_b)? {
        return None;
    }
    let count = gap.min(upper.checked_sub(lower)?.checked_add(1)?);
    let mut sum = Rat::zero();
    for j in 0..count {
        let lo = Rat::from_i64(lower.checked_add(tel.shift_a)?.checked_add(j)?);
        let hi = Rat::from_i64(upper.checked_add(tel.shift_b)?.checked_sub(j)?);
        let term = Rat::one()
            .checked_div(&lo)
            .ok()?
            .checked_sub(&Rat::one().checked_div(&hi).ok()?)
            .ok()?;
        sum = sum.checked_add(&term).ok()?;
    }
    let scale = tel.coeff.checked_div(&Rat::from_i64(gap)).ok()?;
    Some(rat_expr(&scale.checked_mul(&sum).ok()?))
}

fn concrete_conjugate_boundary(
    body: &Expr,
    var: &SymbolId,
    lower: i64,
    upper: i64,
) -> Option<Expr> {
    let (num, s, low_c, high_c) = conjugate_sqrt_parts(body, var, lower, upper)?;
    let diff = high_c.checked_sub(&low_c).ok()?;
    let gap_rat = diff.checked_div(&s).ok()?;
    if !gap_rat.is_integer() {
        return None;
    }
    let gap = gap_rat.numer().to_i64()?;
    if !(1..=MAX_CONCRETE_TELESCOPE_GAP).contains(&gap) {
        return None;
    }
    let scale = num.checked_div(&diff).ok()?;
    let count = gap.min(upper.checked_sub(lower)?.checked_add(1)?);
    let mut terms = Vec::new();
    for j in 0..count {
        let hi_val = eval_lin(&s, &high_c, upper.checked_sub(j)?)?;
        let lo_val = eval_lin(&s, &low_c, lower.checked_add(j)?)?;
        terms.push(Expr::func(FuncKind::Sqrt, vec![rat_expr(&hi_val)]));
        terms.push(Expr::mul(vec![
            Expr::int(-1),
            Expr::func(FuncKind::Sqrt, vec![rat_expr(&lo_val)]),
        ]));
    }
    Some(Expr::mul(vec![rat_expr(&scale), Expr::add(terms)]))
}

fn concrete_direct_diff_boundary(
    body: &Expr,
    var: &SymbolId,
    lower: i64,
    upper: i64,
) -> Option<Expr> {
    let (scale, left, right) = split_scaled_diff(body)?;
    for (sign, pos, neg) in [(1i64, left, right), (-1i64, right, left)] {
        for gap in 1..=MAX_CONCRETE_TELESCOPE_GAP {
            let shifted = substitute_expr(
                neg,
                var,
                &Expr::add(vec![Expr::Symbol(var.clone()), Expr::int(gap)]),
            );
            if !same(&shifted, pos) || !safe_direct_term(neg, var, lower, upper, gap) {
                continue;
            }
            let count = gap.min(upper.checked_sub(lower)?.checked_add(1)?);
            let mut terms = Vec::new();
            for j in 0..count {
                let hi_pt = upper.checked_sub(j)?;
                let lo_pt = lower.checked_add(j)?;
                terms.push(substitute_expr(pos, var, &Expr::int(hi_pt)));
                terms.push(Expr::mul(vec![
                    Expr::int(-1),
                    substitute_expr(neg, var, &Expr::int(lo_pt)),
                ]));
            }
            let total_scale = scale.checked_mul(&Rat::from_i64(sign)).ok()?;
            return Some(Expr::mul(vec![rat_expr(&total_scale), Expr::add(terms)]));
        }
    }
    None
}

fn safe_direct_term(term: &Expr, var: &SymbolId, lower: i64, upper: i64, gap: i64) -> bool {
    let Some(hi) = upper.checked_add(gap) else {
        return false;
    };
    if let Some((s, c)) = linear_sqrt_parts(term, var) {
        return eval_lin(&s, &c, lower).is_some_and(|v| !v.is_negative())
            && eval_lin(&s, &c, hi).is_some_and(|v| !v.is_negative());
    }
    if let Expr::Pow(base, exp) = term
        && rat_value(exp) == Some(Rat::from_i64(-1))
        && let Ok(Some(poly)) = UniPoly::from_expr(base, var)
        && poly.degree() == Some(1)
        && poly.coeff(1).is_one()
        && poly.coeff(0).is_integer()
        && let Some(shift) = poly.coeff(0).numer().to_i64()
    {
        return range_hits_zero(lower, hi, shift) == Some(false);
    }
    false
}

fn conjugate_sqrt_parts(
    expr: &Expr,
    var: &SymbolId,
    lower: i64,
    upper: i64,
) -> Option<(Rat, Rat, Rat, Rat)> {
    let (num, denom) = match expr {
        Expr::Pow(base, exp) if rat_value(exp) == Some(Rat::from_i64(-1)) => {
            (Rat::one(), base.as_ref())
        }
        Expr::Mul(items) => {
            let mut coeff = Rat::one();
            let mut den = None;
            for item in items {
                if let Some(v) = rat_value(item) {
                    coeff = coeff.checked_mul(&v).ok()?;
                } else if let Expr::Pow(base, exp) = item
                    && rat_value(exp) == Some(Rat::from_i64(-1))
                    && den.is_none()
                {
                    den = Some(base.as_ref());
                } else {
                    return None;
                }
            }
            (coeff, den?)
        }
        _ => return None,
    };
    let Expr::Add(terms) = denom else {
        return None;
    };
    let [a, b] = terms.as_slice() else {
        return None;
    };
    let (s1, c1) = linear_sqrt_parts(a, var)?;
    let (s2, c2) = linear_sqrt_parts(b, var)?;
    if s1 != s2 || s1.is_zero() || c1 == c2 {
        return None;
    }
    let ratio = c2.checked_sub(&c1).ok()?.checked_div(&s1).ok()?;
    let (low_c, high_c) = if ratio.is_negative() {
        (c2, c1)
    } else {
        (c1, c2)
    };
    if eval_lin(&s1, &low_c, lower)?.is_negative()
        || eval_lin(&s1, &low_c, upper)?.is_negative()
        || eval_lin(&s1, &high_c, lower)?.is_negative()
        || eval_lin(&s1, &high_c, upper)?.is_negative()
    {
        return None;
    }
    Some((num, s1, low_c, high_c))
}

fn linear_sqrt_parts(expr: &Expr, var: &SymbolId) -> Option<(Rat, Rat)> {
    let arg = match expr {
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => &args[0],
        Expr::Pow(base, exp)
            if rat_value(exp) == Some(Rat::from_i64(1).checked_div(&Rat::from_i64(2)).ok()?) =>
        {
            base.as_ref()
        }
        _ => return None,
    };
    let poly = UniPoly::from_expr(arg, var).ok()??;
    (poly.degree() == Some(1)).then(|| (poly.coeff(1), poly.coeff(0)))
}

fn split_scaled_diff(expr: &Expr) -> Option<(Rat, &Expr, &Expr)> {
    let (scale, inner) = match expr {
        Expr::Mul(items) => {
            let mut coeff = Rat::one();
            let mut add = None;
            for item in items {
                if let Some(v) = rat_value(item) {
                    coeff = coeff.checked_mul(&v).ok()?;
                } else if matches!(item, Expr::Add(_)) && add.is_none() {
                    add = Some(item);
                } else {
                    return None;
                }
            }
            (coeff, add?)
        }
        Expr::Add(_) => (Rat::one(), expr),
        _ => return None,
    };
    let Expr::Add(terms) = inner else {
        return None;
    };
    let [a, b] = terms.as_slice() else {
        return None;
    };
    if let Some(pos_b) = strip_neg_one(b) {
        return Some((scale, a, pos_b));
    }
    if let Some(pos_a) = strip_neg_one(a) {
        return Some((scale, b, pos_a));
    }
    None
}

fn strip_neg_one(expr: &Expr) -> Option<&Expr> {
    let Expr::Mul(items) = expr else {
        return None;
    };
    if items.len() == 2 && rat_value(&items[0]) == Some(Rat::from_i64(-1)) {
        return Some(&items[1]);
    }
    if items.len() == 2 && rat_value(&items[1]) == Some(Rat::from_i64(-1)) {
        return Some(&items[0]);
    }
    None
}

fn eval_lin(slope: &Rat, offset: &Rat, pt: i64) -> Option<Rat> {
    slope
        .checked_mul(&Rat::from_i64(pt))
        .ok()?
        .checked_add(offset)
        .ok()
}

fn linear_sqrt_expr(slope: &Rat, offset: &Rat, var: &SymbolId) -> Expr {
    let lin = Expr::mul(vec![rat_expr(slope), Expr::Symbol(var.clone())]);
    Expr::func(FuncKind::Sqrt, vec![Expr::add(vec![lin, rat_expr(offset)])])
}

fn range_hits_zero(lower: i64, upper: i64, shift: i64) -> Option<bool> {
    Some(lower.checked_add(shift)? <= 0 && 0 <= upper.checked_add(shift)?)
}
