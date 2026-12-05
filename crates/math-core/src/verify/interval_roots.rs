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
    let (mut sqfree, _) = poly.checked_div_rem(&gcd).ok()?;
    if sqfree.degree()? <= 2 {
        return roots_of(&sqfree);
    }
    let mut found = if gcd.degree().is_some_and(|d| d >= 1) {
        roots_of(&gcd).unwrap_or_default()
    } else {
        Vec::new()
    };
    for root in &found {
        if root.b().is_zero() {
            let linear = UniPoly::from_coeffs(vec![root.a().neg_val(), Rat::one()]).ok()?;
            while let Ok((quot, rem)) = sqfree.checked_div_rem(&linear)
                && rem.is_zero()
            {
                sqfree = quot;
            }
        }
    }
    if sqfree.degree().is_some_and(|d| d <= 2) {
        found.extend(roots_of(&sqfree)?);
        return Some(found);
    }
    (sturm::real_root_count(&sqfree).ok()? == 0).then_some(found)
}
