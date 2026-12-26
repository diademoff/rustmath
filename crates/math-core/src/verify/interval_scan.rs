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

/// Checks only the problem's intrinsic domain constraints (ignoring untrusted `solution.domain`)
/// so a forged constraint cannot shrink the domain to certify a false `NoSolution`.
pub(super) fn in_intrinsic_domain(
    ctx: &VerificationContext<'_>,
    var: &SymbolId,
    point: &QuadSurd,
) -> bool {
    let intrinsic = crate::ast::Domain {
        base_set: ctx.active_domain.base_set,
        constraints: std::collections::BTreeSet::new(),
    };
    domain_check::violated_constraint(&intrinsic, ctx.original_problem, var, point).is_none()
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

use super::interval_roots::{between, outer_above, outer_below};
pub(crate) use super::interval_roots::{roots_of, sorted_critical};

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
    roots
        .iter()
        .all(|root| !in_intrinsic_domain(ctx, &var, root))
}
fn sqrt_equation_empty(ctx: &VerificationContext<'_>, left: &Expr, right: &Expr) -> bool {
    let Some((radicand, other)) = isolated_single_sqrt(left, right) else {
        return false;
    };
    let Some(var) = super::obligations::target_symbol(ctx, ctx.original_problem) else {
        return false;
    };
    let squared = Expr::pow(other.clone(), Expr::int(2));
    let Some((numer, _)) = rational_eval::univariate_fraction(&radicand, &squared, &var) else {
        return false;
    };
    if numer.is_zero() {
        return false;
    }
    if sturm::real_root_count(&numer) == Ok(0) {
        return true;
    }
    let Some(roots) = roots_of(&numer) else {
        return false;
    };
    if sturm::real_root_count(&numer) != Ok(roots.len()) {
        return false;
    }
    roots.iter().all(|root| {
        !in_intrinsic_domain(ctx, &var, root)
            || super::exact_eval::eval_at_point(&other, &var, root)
                .and_then(|value| value.sign_real().ok())
                == Some(Ordering::Less)
    })
}

/// Extracts `(radicand, rhs)` so `left = right` is equivalent to `sqrt(radicand) = rhs`.
pub(crate) fn isolated_single_sqrt(left: &Expr, right: &Expr) -> Option<(Expr, Expr)> {
    let diff = difference_expr(left, right);
    let mut terms = Vec::new();
    flatten_add_refs(&diff, &mut terms);
    let mut found: Option<(Rat, Expr)> = None;
    let mut rest = Vec::new();
    for term in terms {
        if let Some((coeff, radicand)) = scaled_sqrt_term(term) {
            if found.is_some() {
                return None;
            }
            found = Some((coeff, radicand.clone()));
        } else {
            if contains_sqrt(term) {
                return None;
            }
            rest.push(Expr::mul(vec![Expr::int(-1), term.clone()]));
        }
    }
    let (coeff, radicand) = found?;
    if coeff.is_zero() {
        return None;
    }
    let rhs_sum = match rest.len() {
        0 => Expr::int(0),
        1 => rest.remove(0),
        _ => Expr::add(rest),
    };
    let inv = Rat::one().checked_div(&coeff).ok()?;
    let rhs = if inv.is_one() {
        rhs_sum
    } else {
        Expr::mul(vec![Expr::Rat(inv), rhs_sum])
    };
    Some((radicand, rhs))
}

fn flatten_add_refs<'a>(expr: &'a Expr, out: &mut Vec<&'a Expr>) {
    match expr {
        Expr::Add(items) => {
            for item in items {
                flatten_add_refs(item, out);
            }
        }
        other => out.push(other),
    }
}

fn flatten_mul_refs<'a>(expr: &'a Expr, out: &mut Vec<&'a Expr>) {
    match expr {
        Expr::Mul(items) => {
            for item in items {
                flatten_mul_refs(item, out);
            }
        }
        other => out.push(other),
    }
}

fn scaled_sqrt_term(expr: &Expr) -> Option<(Rat, &Expr)> {
    if let Some(arg) = sqrt_argument(expr) {
        return Some((Rat::one(), arg));
    }
    let mut factors = Vec::new();
    flatten_mul_refs(expr, &mut factors);
    let mut coeff = Rat::one();
    let mut radicand = None;
    for factor in factors {
        if let Some(val) = super::exact_eval::constant_rational(factor) {
            coeff = coeff.checked_mul(&val).ok()?;
        } else {
            let arg = sqrt_argument(factor)?;
            if radicand.is_some() {
                return None;
            }
            radicand = Some(arg);
        }
    }
    (!coeff.is_zero()).then_some((coeff, radicand?))
}

fn contains_sqrt(expr: &Expr) -> bool {
    matches!(expr, Expr::Func(FuncKind::Sqrt, _)) || expr.any_child(contains_sqrt)
}

fn two_sqrt_equation_empty(ctx: &VerificationContext<'_>, left: &Expr, right: &Expr) -> bool {
    let ((first, second), other) = match (sqrt_pair(left), sqrt_pair(right)) {
        (Some(pair), None) => (pair, right),
        (None, Some(pair)) => (pair, left),
        _ => return false,
    };
    let Some(var) = super::obligations::target_symbol(ctx, ctx.original_problem) else {
        return false;
    };
    let squared = sqrt_sum_square(first, second, other);
    let Some((numer, _)) = rational_eval::univariate_fraction(&squared, &Expr::int(0), &var) else {
        return false;
    };
    if numer.is_zero() {
        return false;
    }
    if sturm::real_root_count(&numer) == Ok(0) {
        return true;
    }
    let Some(roots) = roots_of(&numer) else {
        return false;
    };
    if sturm::real_root_count(&numer) != Ok(roots.len()) {
        return false;
    }
    roots.iter().all(|root| {
        !in_intrinsic_domain(ctx, &var, root)
            || super::exact_eval::eval_at_point(ctx.original_problem, &var, root)
                .is_some_and(|value| !value.is_zero())
    })
}

fn sqrt_pair(expr: &Expr) -> Option<(&Expr, &Expr)> {
    let Expr::Add(items) = expr else {
        return None;
    };
    let [first, second] = items.as_slice() else {
        return None;
    };
    Some((signed_sqrt_arg(first)?, signed_sqrt_arg(second)?))
}

fn signed_sqrt_arg(expr: &Expr) -> Option<&Expr> {
    if let Some(arg) = sqrt_argument(expr) {
        return Some(arg);
    }
    let Expr::Mul(items) = expr else {
        return None;
    };
    let [first, second] = items.as_slice() else {
        return None;
    };
    if matches!(first, Expr::Int(v) if *v == Int::from_i64(-1)) {
        return sqrt_argument(second);
    }
    if matches!(second, Expr::Int(v) if *v == Int::from_i64(-1)) {
        return sqrt_argument(first);
    }
    None
}

fn abs_equation_empty(ctx: &VerificationContext<'_>, left: &Expr, right: &Expr) -> bool {
    let Some(var) = super::obligations::target_symbol(ctx, ctx.original_problem) else {
        return false;
    };
    let (inner, other) = match (abs_argument(left), abs_argument(right)) {
        (Some(a), None) => (a, right),
        (None, Some(a)) => (a, left),
        _ => return super::interval_roots::single_abs_empty(ctx, left, right, &var),
    };
    let lhs_sq = Expr::pow(inner.clone(), Expr::int(2));
    let rhs_sq = Expr::pow(other.clone(), Expr::int(2));
    let Some((numer, _)) = rational_eval::univariate_fraction(&lhs_sq, &rhs_sq, &var) else {
        return false;
    };
    if numer.is_zero() {
        return false;
    }
    if sturm::real_root_count(&numer) == Ok(0) {
        return true;
    }
    let Some(roots) = roots_of(&numer) else {
        return false;
    };
    if sturm::real_root_count(&numer) != Ok(roots.len()) {
        return false;
    }
    roots.iter().all(|root| {
        !in_intrinsic_domain(ctx, &var, root)
            || super::exact_eval::eval_at_point(other, &var, root)
                .and_then(|value| value.sign_real().ok())
                == Some(Ordering::Less)
    })
}

fn abs_argument(expr: &Expr) -> Option<&Expr> {
    match expr {
        Expr::Func(FuncKind::Abs, args) if args.len() == 1 => args.first(),
        _ => None,
    }
}

fn same_base_exp_empty(ctx: &VerificationContext<'_>, left: &Expr, right: &Expr) -> bool {
    let (Expr::Pow(bl, el), Expr::Pow(br, er)) = (left, right) else {
        return false;
    };
    let Some((p, q)) = super::exact_eval_power::common_base_exponents(bl, br) else {
        return false;
    };
    let Some(var) = super::obligations::target_symbol(ctx, ctx.original_problem) else {
        return false;
    };
    let scaled_l = Expr::mul(vec![Expr::int(p), el.as_ref().clone()]);
    let scaled_r = Expr::mul(vec![Expr::int(q), er.as_ref().clone()]);
    let Some((numer, _)) = rational_eval::univariate_fraction(&scaled_l, &scaled_r, &var) else {
        return false;
    };
    !numer.is_zero() && sturm::real_root_count(&numer) == Ok(0)
}

fn empty_equation(ctx: &VerificationContext<'_>, left: &Expr, right: &Expr) -> bool {
    if same_base_log_empty(ctx, left, right)
        || super::domain_filter_log_ext::diff_linear_log_empty(ctx, left, right)
        || sqrt_equation_empty(ctx, left, right)
        || two_sqrt_equation_empty(ctx, left, right)
        || super::radical_empty::proves_empty(ctx, left, right)
        || abs_equation_empty(ctx, left, right)
        || same_base_exp_empty(ctx, left, right)
        || super::exp_log_ext_verify::proves_empty_exp_log(ctx)
    {
        return true;
    }
    let sign = super::exact_eval::constant_expr_value(right)
        .and_then(|value| value.sign_real().ok())
        .or_else(|| super::rat_interval::is_interval_negative(right).then_some(Ordering::Less));
    let Some(sign) = sign else {
        return false;
    };
    match left {
        Expr::Pow(base, _) => {
            let Some(base_value) = super::exact_eval::constant_expr_value(base) else {
                return false;
            };
            let exponential = base_value.sign_real().ok() == Some(Ordering::Greater)
                && base_value != eval::one_surd();
            exponential && matches!(sign, Ordering::Less | Ordering::Equal)
        }
        Expr::Func(FuncKind::Abs | FuncKind::Sqrt, _) => sign == Ordering::Less,
        Expr::Func(FuncKind::Root, args) => {
            let even = args
                .first()
                .and_then(super::exact_eval::as_int)
                .and_then(Int::to_i64)
                .is_some_and(|degree| degree >= 2 && degree % 2 == 0);
            even && sign == Ordering::Less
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
    if super::ineq_chart::nth_root_argument(left).is_some_and(|(d, _)| d.is_multiple_of(2))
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
    if empty_shape_pair(op, left, right)
        || empty_shape_pair(flip_rel(op), right, left)
        || super::ineq_trans_verify::empty_abs_inequality(ctx, op, left, right)
        || super::ineq_trans_verify::empty_shape_inequality(ctx, op)
    {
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

    use super::super::interval_roots::compare_surds;
    #[test]
    fn compare_surds_fails_closed_on_budget_exhaustion() {
        let big = Int::from_u64(2).checked_pow(40_000).unwrap();
        let huge = Rat::zero().checked_sub(&Rat::from_int(big)).unwrap();
        let left = QuadSurd::new(huge, Rat::one(), Int::from_i64(2)).unwrap();
        let right = QuadSurd::new(Rat::zero(), Rat::from_i64(-1), Int::from_i64(3)).unwrap();
        assert!(compare_surds(&left, &right).is_none());
    }
}
