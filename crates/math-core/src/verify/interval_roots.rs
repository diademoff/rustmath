//! Exact root extraction and surd bisection for interval scanning.

use core::cmp::Ordering;

use crate::canon::surd::QuadSurd;
use crate::num::{Int, Rat};
use crate::poly::unipoly::UniPoly;

use super::sturm;

pub(super) fn outer_below(value: &QuadSurd) -> Option<QuadSurd> {
    let floor = floor_surd(value)?;
    let target = floor.checked_sub(&Int::one()).ok()?;
    Some(QuadSurd::from_rat(&Rat::from_int(target)))
}
pub(super) fn outer_above(value: &QuadSurd) -> Option<QuadSurd> {
    let floor = floor_surd(value)?;
    let two = Int::from_i64(2);
    let target = floor.checked_add(&two).ok()?;
    Some(QuadSurd::from_rat(&Rat::from_int(target)))
}

pub(super) fn between(low: &QuadSurd, high: &QuadSurd) -> Option<QuadSurd> {
    if let Some(middle) = exact_midpoint(low, high) {
        return Some(middle);
    }
    let mut lo = Rat::from_int(floor_surd(low)?);
    let mut hi = Rat::from_int(floor_surd(high)?.checked_add(&Int::one()).ok()?);
    let two = Rat::from_i64(2);
    for _ in 0..64 {
        let mid = lo.checked_add(&hi).ok()?.checked_div(&two).ok()?;
        let candidate = QuadSurd::from_rat(&mid);
        match (compare(&candidate, low)?, compare(&candidate, high)?) {
            (Ordering::Greater, Ordering::Less) => return Some(candidate),
            (Ordering::Less | Ordering::Equal, _) => lo = mid,
            (_, Ordering::Greater | Ordering::Equal) => hi = mid,
        }
    }
    None
}
fn exact_midpoint(low: &QuadSurd, high: &QuadSurd) -> Option<QuadSurd> {
    let sum = low.checked_add(high).ok()?;
    let two = QuadSurd::from_rat(&Rat::from_i64(2));
    let middle = sum.checked_div(&two).ok()?;
    (compare(&middle, low)? == Ordering::Greater && compare(&middle, high)? == Ordering::Less)
        .then_some(middle)
}

pub(crate) fn compare_surds(left: &QuadSurd, right: &QuadSurd) -> Option<Ordering> {
    left.cmp_real(right).ok()
}
pub(crate) fn sorted_critical(mut values: Vec<QuadSurd>) -> Option<Vec<QuadSurd>> {
    for index in 1..values.len() {
        let mut current = index;
        while current > 0 {
            if compare_surds(&values[current - 1], &values[current])? != Ordering::Greater {
                break;
            }
            values.swap(current - 1, current);
            current -= 1;
        }
    }
    values.dedup();
    Some(values)
}

fn compare(left: &QuadSurd, right: &QuadSurd) -> Option<Ordering> {
    compare_surds(left, right)
}
fn floor_surd(value: &QuadSurd) -> Option<Int> {
    let base = value
        .a()
        .numer()
        .checked_div_euclid(&value.a().denom())
        .ok()?;
    let radius = surd_radius(value)?;
    let one = Int::one();
    let two = Int::from_i64(2);
    let mut low = base.checked_sub(&radius).ok()?.checked_sub(&one).ok()?;
    let mut high = base.checked_add(&radius).ok()?.checked_add(&one).ok()?;
    while low.checked_add(&one).ok()? <= high {
        let mid = low
            .checked_add(&high)
            .ok()?
            .checked_add(&one)
            .ok()?
            .checked_div_euclid(&two)
            .ok()?;
        if compare_to_int(value, &mid)? != Ordering::Less {
            low = mid;
        } else {
            high = mid.checked_sub(&one).ok()?;
        }
    }
    Some(low)
}

fn compare_to_int(value: &QuadSurd, integer: &Int) -> Option<Ordering> {
    let other = QuadSurd::from_rat(&Rat::from_int(integer.clone()));
    compare(value, &other)
}
fn surd_radius(value: &QuadSurd) -> Option<Int> {
    let sqrt_ceil = floor_sqrt_int(value.d())?.checked_add(&Int::one()).ok()?;
    let numer = value.b().numer().abs().checked_mul(&sqrt_ceil).ok()?;
    let denom = value.b().denom();
    let one = Int::one();
    let adjusted = numer.checked_add(&denom.checked_sub(&one).ok()?).ok()?;
    adjusted
        .checked_div_euclid(&denom)
        .ok()?
        .checked_add(&one)
        .ok()
}
fn floor_sqrt_int(value: &Int) -> Option<Int> {
    if value.is_negative() {
        return None;
    }
    if value.is_zero() {
        return Some(Int::zero());
    }
    let bits = value.bit_len() / 2 + 1;
    let two = Int::from_i64(2);
    let one = Int::one();
    let mut high = Int::one();
    for _ in 0..bits {
        high = high.checked_mul(&two).ok()?;
    }
    let mut low = Int::zero();
    while low.checked_add(&one).ok()? < high {
        let mid = low.checked_add(&high).ok()?.checked_div_euclid(&two).ok()?;
        if mid.checked_mul(&mid).ok()? <= *value {
            low = mid;
        } else {
            high = mid;
        }
    }
    Some(low)
}
pub(crate) fn roots_of(poly: &UniPoly) -> Option<Vec<QuadSurd>> {
    let degree = poly.degree()?;
    if degree == 0 {
        return Some(Vec::new());
    }
    if degree == 1 {
        let root = Rat::zero()
            .checked_sub(&poly.coeff(0))
            .ok()?
            .checked_div(&poly.coeff(1))
            .ok()?;
        return Some(vec![QuadSurd::from_rat(&root)]);
    }
    if degree > 2 {
        return higher_degree_roots(poly);
    }
    let a = poly.coeff(2);
    let b = poly.coeff(1);
    let c = poly.coeff(0);
    let four_ac = Rat::from_i64(4)
        .checked_mul(&a)
        .ok()?
        .checked_mul(&c)
        .ok()?;
    let discriminant = b.checked_mul(&b).ok()?.checked_sub(&four_ac).ok()?;
    if discriminant.is_negative() {
        return Some(Vec::new());
    }
    let root = QuadSurd::from_sqrt_rat(&discriminant).ok()?;
    let two_a = QuadSurd::from_rat(&a.checked_mul(&Rat::from_i64(2)).ok()?);
    let minus_b = QuadSurd::from_rat(&Rat::zero().checked_sub(&b).ok()?);
    let first = minus_b.checked_add(&root).ok()?.checked_div(&two_a).ok()?;
    if discriminant.is_zero() {
        return Some(vec![first]);
    }
    let second = minus_b.checked_sub(&root).ok()?.checked_div(&two_a).ok()?;
    Some(vec![first, second])
}
fn higher_degree_roots(poly: &UniPoly) -> Option<Vec<QuadSurd>> {
    if sturm::real_root_count(poly).ok()? == 0 {
        return Some(Vec::new());
    }
    let deriv = poly.derivative().ok()?;
    let gcd = poly.checked_gcd(&deriv).ok()?;
    let (sqfree, _) = poly.checked_div_rem(&gcd).ok()?;
    if sqfree.degree()? <= 2 {
        return roots_of(&sqfree);
    }
    let mut found = if gcd.degree().is_some_and(|d| d >= 1) {
        roots_of(&gcd).unwrap_or_default()
    } else {
        Vec::new()
    };
    // Pull out rational roots so a cubic such as (x-1)(x^2-2) stays exact.
    let mut remaining = sqfree;
    loop {
        if let 0..=2 = remaining.degree()? {
            found.extend(roots_of(&remaining)?);
            break;
        }
        let Some(root) = rational_root(&remaining) else {
            break;
        };
        let linear = UniPoly::from_coeffs(vec![root.neg_val(), Rat::one()]).ok()?;
        let (quotient, remainder) = remaining.checked_div_rem(&linear).ok()?;
        if !remainder.is_zero() {
            break;
        }
        found.push(QuadSurd::from_rat(&root));
        remaining = quotient;
    }
    if remaining.degree() == Some(4)
        && remaining.coeff(1).is_zero()
        && remaining.coeff(3).is_zero()
        && let Some(biquad) = biquadratic_roots(&remaining)
    {
        found.extend(biquad);
        return Some(unique_roots(found));
    }
    if remaining.degree() == Some(4)
        && let Some(pal) = palindromic_quartic_roots(&remaining)
    {
        found.extend(pal);
        return Some(unique_roots(found));
    }
    if remaining.degree().is_some_and(|degree| degree > 2)
        && sturm::real_root_count(&remaining).ok()? != 0
    {
        return None;
    }
    Some(unique_roots(found))
}

/// Solves palindromic (`a*x^4 + b*x^3 + c*x^2 + b*x + a = 0`, `s = +1`) and
/// anti-palindromic (`a*x^4 + b*x^3 + c*x^2 - b*x + a = 0`, `s = -1`) quartics
/// via `u = x + s/x` whenever `u` is rational, certifying completeness with Sturm.
fn palindromic_quartic_roots(poly: &UniPoly) -> Option<Vec<QuadSurd>> {
    let (a, b, c, d, e) = (
        poly.coeff(4),
        poly.coeff(3),
        poly.coeff(2),
        poly.coeff(1),
        poly.coeff(0),
    );
    if a != e || a.is_zero() {
        return None;
    }
    let sign = if b == d {
        1i64
    } else if b == d.neg_val() {
        -1i64
    } else {
        return None;
    };
    let shift = Rat::from_i64(-2 * sign).checked_mul(&a).ok()?;
    let u_poly = UniPoly::from_coeffs(vec![c.checked_add(&shift).ok()?, b, a]).ok()?;
    let mut out = Vec::new();
    for u in roots_of(&u_poly)? {
        if !u.b().is_zero() {
            return None;
        }
        let quad =
            UniPoly::from_coeffs(vec![Rat::from_i64(sign), u.a().neg_val(), Rat::one()]).ok()?;
        out.extend(roots_of(&quad)?);
    }
    let out = unique_roots(out);
    (out.len() == sturm::real_root_count(poly).ok()?).then_some(out)
}

fn biquadratic_roots(poly: &UniPoly) -> Option<Vec<QuadSurd>> {
    let quad = UniPoly::from_coeffs(vec![poly.coeff(0), poly.coeff(2), poly.coeff(4)]).ok()?;
    let mut out = Vec::new();
    for t in roots_of(&quad)? {
        if t.sign_real().ok()? == Ordering::Less {
            continue;
        }
        if !t.b().is_zero() {
            return None;
        }
        if t.a().is_zero() {
            out.push(QuadSurd::from_rat(&Rat::zero()));
        } else {
            let root = QuadSurd::from_sqrt_rat(t.a()).ok()?;
            let neg = QuadSurd::from_rat(&Rat::zero()).checked_sub(&root).ok()?;
            out.push(root);
            out.push(neg);
        }
    }
    let out = unique_roots(out);
    (out.len() == sturm::real_root_count(poly).ok()?).then_some(out)
}

pub(super) fn single_abs_empty(
    ctx: &super::obligations::VerificationContext<'_>,
    left: &crate::ast::Expr,
    right: &crate::ast::Expr,
    var: &crate::ast::SymbolId,
) -> bool {
    let Some(numer) = single_abs_branch_product(left, right, var) else {
        return false;
    };
    let Ok(count) = sturm::real_root_count(&numer) else {
        return false;
    };
    if count == 0 {
        return true;
    }
    roots_of(&numer).is_some_and(|roots| {
        roots.len() == count
            && roots.iter().all(|r| {
                !super::interval_scan::in_intrinsic_domain(ctx, var, r)
                    || !super::interval_scan::holds_at(
                        ctx.original_problem,
                        var,
                        r,
                        crate::ast::RelOp::Eq,
                    )
            })
    })
}

pub(super) fn single_abs_arg(
    expr: &crate::ast::Expr,
    var: Option<&crate::ast::SymbolId>,
) -> Option<crate::ast::Expr> {
    let mut found = super::abs_branch_verify::collect_distinct_abs(expr, var, 1)?;
    (found.len() == 1).then(|| found.remove(0))
}

pub(super) fn replace_abs(
    expr: &crate::ast::Expr,
    target: &crate::ast::Expr,
    replacement: &crate::ast::Expr,
) -> crate::ast::Expr {
    super::abs_branch_verify::replace_abs(expr, target, replacement)
}

pub(super) fn single_abs_branch_product(
    left: &crate::ast::Expr,
    right: &crate::ast::Expr,
    var: &crate::ast::SymbolId,
) -> Option<UniPoly> {
    super::abs_branch_verify::multi_abs_branch_product(left, right, var)
}

/// Finds one rational root by the rational-root theorem, if it is cheap.
fn rational_root(poly: &UniPoly) -> Option<Rat> {
    let (_, coeffs) = poly.primitive_int_coeffs().ok()?;
    let constant = coeffs.first()?;
    let leading = coeffs.last()?;
    if constant.is_zero() {
        return Some(Rat::zero());
    }
    // shortcut: only small constant/leading terms are enumerated, otherwise fail closed.
    let limit = 1_000_000i64;
    let constant = constant
        .abs()
        .to_i64()
        .filter(|v| (1..=limit).contains(v))?;
    let leading = leading.abs().to_i64().filter(|v| (1..=limit).contains(v))?;
    let constant = u64::try_from(constant).ok()?;
    let leading = u64::try_from(leading).ok()?;
    let mut budget = 2_048usize;
    for denominator in divisors(leading) {
        for numerator in divisors(constant) {
            for sign in [1i64, -1] {
                if budget == 0 {
                    return None;
                }
                budget -= 1;
                let numer = sign.checked_mul(i64::try_from(numerator).ok()?)?;
                let candidate = Rat::new(
                    Int::from_i64(numer),
                    Int::from_i64(i64::try_from(denominator).ok()?),
                )
                .ok()?;
                if poly.eval_rat(&candidate).ok()?.is_zero() {
                    return Some(candidate);
                }
            }
        }
    }
    None
}

fn divisors(value: u64) -> Vec<u64> {
    let mut out = Vec::new();
    let mut candidate = 1u64;
    while candidate * candidate <= value {
        if value.is_multiple_of(candidate) {
            out.push(candidate);
            let paired = value / candidate;
            if paired != candidate {
                out.push(paired);
            }
        }
        candidate += 1;
    }
    out
}

fn unique_roots(roots: Vec<QuadSurd>) -> Vec<QuadSurd> {
    let mut unique = Vec::with_capacity(roots.len());
    for root in roots {
        if !unique.contains(&root) {
            unique.push(root);
        }
    }
    unique
}
