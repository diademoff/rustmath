//! Interval cell sampling and emptiness checks for `verify`.

use crate::ast::{Condition, Endpoint, Expr, FuncKind, Interval, RelOp, SymbolId};
use crate::canon::interval::cmp_endpoint;
use crate::canon::surd::QuadSurd;
use crate::num::{Int, Rat};
use crate::poly::unipoly::UniPoly;
use core::cmp::Ordering;

use super::obligations::VerificationContext;
use super::solution::difference_expr;
use super::{domain_check, eval, rational_eval, sturm};
pub(crate) fn rel_parts(expr: &Expr) -> Option<(RelOp, &Expr, &Expr)> {
    match expr {
        Expr::Rel(op, left, right) => Some((*op, left, right)),
        _ => None,
    }
}

pub(crate) fn holds_at(problem: &Expr, var: &SymbolId, point: &QuadSurd, op: RelOp) -> bool {
    let Some((_, left, right)) = rel_parts(problem) else {
        return false;
    };
    let residual = difference_expr(left, right);
    if let Some(value) = super::exact_eval::eval_at_point(&residual, var, point) {
        return value
            .sign_real()
            .is_ok_and(|sign| super::ineq_verify::holds(op, sign));
    }
    super::ineq_shapes::transcendental_sign(problem, var, point)
        .is_some_and(|sign| super::ineq_verify::holds(op, sign))
}
pub(crate) fn in_domain(ctx: &VerificationContext<'_>, var: &SymbolId, point: &QuadSurd) -> bool {
    domain_check::violated_constraint(ctx.active_domain, ctx.original_problem, var, point).is_none()
}

pub(crate) fn point_in_intervals(intervals: &[Interval], point: &QuadSurd) -> bool {
    let condition = Condition::empty();
    let endpoint = Endpoint::Finite(point.to_expr());
    intervals.iter().any(|interval| {
        let lower = cmp_endpoint(&endpoint, interval.lower().endpoint(), &condition);
        let upper = cmp_endpoint(&endpoint, interval.upper().endpoint(), &condition);
        let above = lower == Some(Ordering::Greater)
            || (lower == Some(Ordering::Equal) && interval.lower().is_inclusive());
        let below = upper == Some(Ordering::Less)
            || (upper == Some(Ordering::Equal) && interval.upper().is_inclusive());
        above && below
    })
}
pub(crate) fn cell_samples(critical: &[QuadSurd]) -> Option<Vec<QuadSurd>> {
    let Some(first) = critical.first() else {
        return Some(vec![QuadSurd::from_rat(&Rat::zero())]);
    };
    let last = critical.last().unwrap_or(first);
    let mut samples = Vec::with_capacity(critical.len() + 1);
    samples.push(outer_below(first)?);
    for pair in critical.windows(2) {
        samples.push(between(&pair[0], &pair[1])?);
    }
    samples.push(outer_above(last)?);
    Some(samples)
}

fn outer_below(value: &QuadSurd) -> Option<QuadSurd> {
    let floor = floor_surd(value)?;
    let target = floor.checked_sub(&Int::one()).ok()?;
    Some(QuadSurd::from_rat(&Rat::from_int(target)))
}
fn outer_above(value: &QuadSurd) -> Option<QuadSurd> {
    let floor = floor_surd(value)?;
    let two = Int::from_i64(2);
    let target = floor.checked_add(&two).ok()?;
    Some(QuadSurd::from_rat(&Rat::from_int(target)))
}

fn between(low: &QuadSurd, high: &QuadSurd) -> Option<QuadSurd> {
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
pub(crate) fn proves_empty_solution_set(ctx: &VerificationContext<'_>) -> bool {
    let Some((op, left, right)) = rel_parts(ctx.original_problem) else {
        return false;
    };
    if op == RelOp::Eq {
        return empty_equation(ctx, left, right);
    }
    empty_inequality(ctx, op, left, right)
}
fn log_operands(expr: &Expr) -> Option<(&Expr, Expr)> {
    match expr {
        Expr::Func(FuncKind::Log, args) if args.len() == 2 => Some((&args[0], args[1].clone())),
        Expr::Func(FuncKind::Ln, args) => args
            .first()
            .map(|arg| (arg, Expr::constant(crate::ast::MathConst::E))),
        Expr::Func(FuncKind::Log10, args) => args.first().map(|arg| (arg, Expr::int(10))),
        _ => None,
    }
}
fn same_base_log_empty(ctx: &VerificationContext<'_>, left: &Expr, right: &Expr) -> bool {
    let (Some((first, first_base)), Some((second, second_base))) =
        (log_operands(left), log_operands(right))
    else {
        return false;
    };
    if !eval::equivalent(&first_base, &second_base)
        || !super::exact_eval::valid_exp_base(&first_base)
    {
        return false;
    }
    let Some(var) = super::obligations::target_symbol(ctx, ctx.original_problem) else {
        return false;
    };
    let Some((numer, _)) = super::rational_eval::univariate_fraction(first, second, &var) else {
        return false;
    };
    if numer.is_zero() {
        return false;
    }
    let Some(roots) = roots_of(&numer) else {
        return false;
    };
    roots.iter().all(|root| !in_domain(ctx, &var, root))
}
fn empty_equation(ctx: &VerificationContext<'_>, left: &Expr, right: &Expr) -> bool {
    if same_base_log_empty(ctx, left, right) {
        return true;
    }
    let Some(value) = super::exact_eval::constant_expr_value(right) else {
        return false;
    };
    let sign = value.sign_real().ok();
    match left {
        Expr::Pow(base, _) => {
            let Some(base_value) = super::exact_eval::constant_expr_value(base) else {
                return false;
            };
            let exponential = base_value.sign_real().ok() == Some(Ordering::Greater)
                && base_value != eval::one_surd();
            exponential && matches!(sign, Some(Ordering::Less | Ordering::Equal))
        }
        Expr::Func(FuncKind::Abs | FuncKind::Sqrt, _) => sign == Some(Ordering::Less),
        Expr::Func(FuncKind::Root, args) => {
            let even = args
                .first()
                .and_then(super::exact_eval::as_int)
                .and_then(Int::to_i64)
                .is_some_and(|degree| degree >= 2 && degree % 2 == 0);
            even && sign == Some(Ordering::Less)
        }
        _ => false,
    }
}
fn flip_rel(op: RelOp) -> RelOp {
    match op {
        RelOp::Lt => RelOp::Gt,
        RelOp::Gt => RelOp::Lt,
        RelOp::Le => RelOp::Ge,
        RelOp::Ge => RelOp::Le,
        RelOp::Eq | RelOp::Neq => op,
    }
}
fn empty_shape_pair(op: RelOp, left: &Expr, right: &Expr) -> bool {
    if let Expr::Func(FuncKind::Abs, args) = left
        && let Some(value) = super::exact_eval::constant_expr_value(right)
        && let Ok(sign) = value.sign_real()
        && args.len() == 1
        && ((sign == Ordering::Less && matches!(op, RelOp::Lt | RelOp::Le))
            || (sign == Ordering::Equal && op == RelOp::Lt))
    {
        return true;
    }
    if matches!(left, Expr::Func(FuncKind::Sqrt, args) if args.len() == 1)
        && let Some(value) = super::exact_eval::constant_expr_value(right)
        && value.sign_real().ok() == Some(Ordering::Less)
        && matches!(op, RelOp::Lt | RelOp::Le)
    {
        return true;
    }
    if let Expr::Pow(base, _) = left
        && super::exact_eval::valid_exp_base(base)
        && let Some(value) = super::exact_eval::constant_expr_value(right)
        && value
            .sign_real()
            .is_ok_and(|sign| sign != Ordering::Greater)
        && matches!(op, RelOp::Lt | RelOp::Le)
    {
        return true;
    }
    false
}
fn empty_inequality(ctx: &VerificationContext<'_>, op: RelOp, left: &Expr, right: &Expr) -> bool {
    if empty_shape_pair(op, left, right) || empty_shape_pair(flip_rel(op), right, left) {
        return true;
    }
    let Some(var) = super::obligations::target_symbol(ctx, ctx.original_problem) else {
        return false;
    };
    let Some((numer, denom)) = rational_eval::univariate_fraction(left, right, &var) else {
        return false;
    };
    let no_roots = |poly: &UniPoly| sturm::real_root_count(poly).is_ok_and(|count| count == 0);
    if !no_roots(&numer) || !no_roots(&denom) {
        return false;
    }
    let sample = QuadSurd::from_rat(&Rat::zero());
    in_domain(ctx, &var, &sample) && !holds_at(ctx.original_problem, &var, &sample, op)
}
pub(crate) fn sqrt_argument(expr: &Expr) -> Option<&Expr> {
    match expr {
        Expr::Func(FuncKind::Sqrt, args) => args.first(),
        _ => None,
    }
}
pub(crate) fn sqrt_sum(expr: &Expr) -> Option<(&Expr, &Expr)> {
    let Expr::Add(items) = expr else {
        return None;
    };
    let [first, second] = items.as_slice() else {
        return None;
    };
    Some((sqrt_argument(first)?, sqrt_argument(second)?))
}
pub(crate) fn sqrt_sum_square(first: &Expr, second: &Expr, other: &Expr) -> Expr {
    let square = Expr::pow(other.clone(), Expr::int(2));
    let inside = Expr::add(vec![
        first.clone(),
        Expr::mul(vec![Expr::int(-1), second.clone()]),
        Expr::mul(vec![Expr::int(-1), square.clone()]),
    ]);
    let left = Expr::pow(inside, Expr::int(2));
    let right = Expr::mul(vec![Expr::int(4), second.clone(), square]);
    difference_expr(&left, &right)
}
#[cfg(test)]
#[allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]
mod tests {
    use super::*;
    #[test]
    fn compare_surds_fails_closed_on_budget_exhaustion() {
        let big = Int::from_u64(2).checked_pow(40_000).unwrap();
        let huge = Rat::zero().checked_sub(&Rat::from_int(big)).unwrap();
        let left = QuadSurd::new(huge, Rat::one(), Int::from_i64(2)).unwrap();
        let right = QuadSurd::new(Rat::zero(), Rat::from_i64(-1), Int::from_i64(3)).unwrap();
        assert!(compare_surds(&left, &right).is_none());
    }
}
