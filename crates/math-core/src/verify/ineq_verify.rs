//! Independent inequality and interval-sign verification.

use core::cmp::Ordering;

use crate::ast::{
    Answer, Condition, Constraint, Endpoint, Expr, FuncKind, Interval, RelOp, SymbolId,
    Unsupported, VerifyFailure,
};
use crate::canon::interval::cmp_endpoint;
use crate::canon::surd::QuadSurd;
use crate::num::Int;

use super::ineq_shapes::{add_roots, root_complete, shape_boundaries};
use super::interval_scan::rel_parts;
use super::obligations::VerificationContext;
use super::solution::difference_expr;
use super::{eval, exact_eval, interval_scan};

fn flip(op: RelOp) -> RelOp {
    match op {
        RelOp::Lt => RelOp::Gt,
        RelOp::Gt => RelOp::Lt,
        RelOp::Le => RelOp::Ge,
        RelOp::Ge => RelOp::Le,
        RelOp::Eq | RelOp::Neq => op,
    }
}

pub(crate) fn holds(op: RelOp, sign: Ordering) -> bool {
    match op {
        RelOp::Neq => sign != Ordering::Equal,
        RelOp::Lt => sign == Ordering::Less,
        RelOp::Le => sign != Ordering::Greater,
        RelOp::Gt => sign == Ordering::Greater,
        RelOp::Ge => sign != Ordering::Less,
        RelOp::Eq => sign == Ordering::Equal,
    }
}

/// Verifies that an inequality step preserves its direction.
pub(crate) fn check_inequality_preserved(
    ctx: &VerificationContext<'_>,
    step: &crate::ast::Step,
    scale: Option<&Expr>,
    flipped: bool,
) -> Option<VerifyFailure> {
    let Some((op1, l1, r1)) = rel_parts(&step.before) else {
        return Some(VerifyFailure::NonZeroResidual);
    };
    let Some((op2, l2, r2)) = rel_parts(&step.after) else {
        return Some(VerifyFailure::NonZeroResidual);
    };
    if op1 == RelOp::Eq || op2 == RelOp::Eq {
        return Some(VerifyFailure::NonZeroResidual);
    }
    match scale {
        None => {
            if flipped || op1 != op2 {
                return Some(VerifyFailure::InequalityDirectionInvalid);
            }
            let before = difference_expr(l1, r1);
            let after = difference_expr(l2, r2);
            (!eval::eval_diff_is_zero(&before, &after)).then_some(VerifyFailure::NonZeroResidual)
        }
        Some(factor) => scaled_step(ctx, (op1, l1, r1), (op2, l2, r2), factor, flipped),
    }
}
fn scaled_step(
    ctx: &VerificationContext<'_>,
    before: (RelOp, &Expr, &Expr),
    after: (RelOp, &Expr, &Expr),
    factor: &Expr,
    flipped: bool,
) -> Option<VerifyFailure> {
    let sign = match factor_sign(ctx, factor) {
        Ok(sign) if sign != Ordering::Equal => sign,
        _ => return Some(VerifyFailure::FactorNotProvablyNonZero(factor.clone())),
    };
    let direction_ok = if sign == Ordering::Greater {
        !flipped && before.0 == after.0
    } else {
        flipped && after.0 == flip(before.0)
    };
    if !direction_ok {
        return Some(VerifyFailure::InequalityDirectionInvalid);
    }
    let left = difference_expr(before.1, before.2);
    let right = difference_expr(after.1, after.2);
    let scaled_right = Expr::mul(vec![factor.clone(), right.clone()]);
    let scaled_left = Expr::mul(vec![factor.clone(), left.clone()]);
    (eval::eval_diff_is_zero(&left, &scaled_right) || eval::eval_diff_is_zero(&scaled_left, &right))
        .then_some(())
        .map_or(Some(VerifyFailure::NonZeroResidual), |()| None)
}
fn factor_sign(ctx: &VerificationContext<'_>, factor: &Expr) -> Result<Ordering, Unsupported> {
    if let Some(value) = exact_eval::constant_expr_value(factor) {
        return value.sign_real();
    }
    for constraint in &ctx.active_domain.constraints {
        match constraint {
            Constraint::Positive(expr) if eval::equivalent(expr, factor) => {
                return Ok(Ordering::Greater);
            }
            Constraint::Negative(expr) if eval::equivalent(expr, factor) => {
                return Ok(Ordering::Less);
            }
            _ => {}
        }
    }
    if let Some(poly) = super::sym_surd::poly_of(factor)
        && let Some(sign) = super::sym_surd::sign_of(ctx.active_domain, &poly)
    {
        return match sign {
            super::sym_surd::Sign::Positive => Ok(Ordering::Greater),
            super::sym_surd::Sign::Negative => Ok(Ordering::Less),
            super::sym_surd::Sign::Zero => Ok(Ordering::Equal),
            _ => Err(Unsupported::OutOfScope("factor_sign_unknown")),
        };
    }
    Err(Unsupported::OutOfScope("factor_sign_unknown"))
}

/// Verifies an interval sign chart against the untouched original inequality.
pub(crate) fn check_interval_sign_proof(
    ctx: &VerificationContext<'_>,
    step: &crate::ast::Step,
) -> Option<VerifyFailure> {
    if ctx.active_domain.base_set == crate::ast::BaseSet::Complex {
        return Some(VerifyFailure::IntervalSignMismatch);
    }
    let normalized = super::ineq_trans_verify::shifted_log(ctx.original_problem)
        .or_else(|| super::ineq_trans_verify::normalize_negative_scale(ctx.original_problem));
    match normalized.as_ref() {
        Some(problem) => check_normalized(&ctx.with_problem(problem), step),
        None => check_normalized(ctx, step),
    }
}

fn check_normalized(
    ctx: &VerificationContext<'_>,
    _step: &crate::ast::Step,
) -> Option<VerifyFailure> {
    let Some(Answer::IntervalSet { var, intervals }) = ctx.answer else {
        return Some(VerifyFailure::IntervalSignMismatch);
    };
    if intervals.is_empty() {
        return Some(VerifyFailure::IntervalSignMismatch);
    }
    let Some(expected_var) = super::obligations::target_symbol(ctx, ctx.original_problem) else {
        return Some(VerifyFailure::IntervalSignMismatch);
    };
    if var != &expected_var {
        return Some(VerifyFailure::IntervalSignMismatch);
    }
    let Some((op, _, _)) = rel_parts(ctx.original_problem) else {
        return Some(VerifyFailure::IntervalSignMismatch);
    };
    if op == RelOp::Eq {
        let Some(expected) = abs_sum_intervals(ctx.original_problem, &expected_var) else {
            return Some(VerifyFailure::IntervalSignMismatch);
        };
        return (expected.as_slice() != intervals.as_slice())
            .then_some(VerifyFailure::IntervalSignMismatch);
    }
    if has_parameter_endpoints(intervals, &expected_var)
        || has_parameter_domain(ctx.active_domain, &expected_var)
    {
        return super::branch_ineq::check(
            ctx.original_problem,
            ctx.active_domain,
            &expected_var,
            intervals,
        );
    }
    if let Some(verdict) = super::ineq_trans_verify::check_linear_log(ctx, var, intervals) {
        return verdict;
    }
    if validate_intervals(intervals).is_none() {
        return Some(VerifyFailure::IntervalSignMismatch);
    }
    let mut critical = endpoints(intervals);
    shape_boundaries(ctx.original_problem, var, &mut critical);
    derived_boundaries(ctx.original_problem, var, &mut critical);
    rational_fraction_roots(ctx.original_problem, var, &mut critical);
    let Some(critical) = interval_scan::sorted_critical(critical) else {
        return Some(VerifyFailure::IntervalSignMismatch);
    };
    if !root_complete(ctx.original_problem, var, &critical) {
        return Some(VerifyFailure::IntervalSignMismatch);
    }
    if !critical_points_match(ctx, var, op, intervals, &critical) {
        return Some(VerifyFailure::IntervalSignMismatch);
    }
    samples_match(ctx, var, op, intervals, &critical)
}

/// True when an endpoint carries a parameter other than the target variable.
fn has_parameter_endpoints(intervals: &[Interval], var: &SymbolId) -> bool {
    intervals.iter().any(|interval| {
        [interval.lower().endpoint(), interval.upper().endpoint()]
            .into_iter()
            .any(|endpoint| match endpoint {
                Endpoint::Finite(expr) => expr.free_symbols().iter().any(|symbol| symbol != var),
                Endpoint::NegInf | Endpoint::PosInf => false,
            })
    })
}

/// True when the active domain constrains a parameter rather than the variable.
fn has_parameter_domain(domain: &crate::ast::Domain, var: &SymbolId) -> bool {
    domain.constraints.iter().any(|constraint| {
        let expr = match constraint {
            Constraint::NonZero(expr)
            | Constraint::NonNegative(expr)
            | Constraint::Positive(expr)
            | Constraint::Negative(expr)
            | Constraint::Zero(expr) => expr,
        };
        let symbols = expr.free_symbols();
        !symbols.is_empty() && !symbols.contains(var)
    })
}
pub(super) fn validate_intervals(intervals: &[Interval]) -> Option<()> {
    let condition = Condition::empty();
    for interval in intervals {
        let ordering = cmp_endpoint(
            interval.lower().endpoint(),
            interval.upper().endpoint(),
            &condition,
        )?;
        let valid = ordering == Ordering::Less
            || (ordering == Ordering::Equal
                && interval.lower().is_inclusive()
                && interval.upper().is_inclusive());
        if !valid {
            return None;
        }
    }
    for pair in intervals.windows(2) {
        let ordering = cmp_endpoint(
            pair[0].upper().endpoint(),
            pair[1].lower().endpoint(),
            &condition,
        )?;
        let disjoint = ordering == Ordering::Less
            || (ordering == Ordering::Equal
                && !pair[0].upper().is_inclusive()
                && !pair[1].lower().is_inclusive());
        if !disjoint {
            return None;
        }
    }
    Some(())
}
fn endpoints(intervals: &[Interval]) -> Vec<QuadSurd> {
    let mut values = Vec::new();
    for interval in intervals {
        for endpoint in [interval.lower().endpoint(), interval.upper().endpoint()] {
            if let Endpoint::Finite(expr) = endpoint
                && let Some(value) = exact_eval::constant_expr_value(expr)
            {
                values.push(value);
            }
        }
    }
    values
}
pub(super) fn derived_boundaries(expr: &Expr, var: &SymbolId, out: &mut Vec<QuadSurd>) {
    match expr {
        Expr::Rel(_, left, right) => {
            derived_boundaries(left, var, out);
            derived_boundaries(right, var, out);
        }
        Expr::Add(items) | Expr::Mul(items) | Expr::System(items) => {
            for item in items {
                derived_boundaries(item, var, out);
            }
        }
        Expr::Pow(base, exponent) => {
            if exact_eval::as_int(exponent).is_some_and(Int::is_negative) {
                add_roots(base, var, out);
            }
            derived_boundaries(base, var, out);
            derived_boundaries(exponent, var, out);
        }
        Expr::Func(kind, args) => {
            boundary_function(kind, args, var, out);
            for arg in args {
                derived_boundaries(arg, var, out);
            }
        }
        _ => {}
    }
}
fn rational_fraction_roots(expr: &Expr, var: &SymbolId, out: &mut Vec<QuadSurd>) {
    let Some((_, left, right)) = rel_parts(expr) else {
        return;
    };
    let Some((numer, denom)) = super::rational_eval::univariate_fraction(left, right, var) else {
        return;
    };
    if let Some(roots) = interval_scan::roots_of(&numer) {
        out.extend(roots);
    }
    if let Some(roots) = interval_scan::roots_of(&denom) {
        out.extend(roots);
    }
}
fn boundary_function(kind: &FuncKind, args: &[Expr], var: &SymbolId, out: &mut Vec<QuadSurd>) {
    match kind {
        FuncKind::Sqrt | FuncKind::Ln | FuncKind::Log10 | FuncKind::Abs => {
            if let [argument] = args {
                add_roots(argument, var, out);
            }
        }
        FuncKind::Root => {
            if let [degree, radicand] = args
                && exact_eval::as_int(degree).is_some_and(Int::is_positive)
                && exact_eval::as_int(degree)
                    .and_then(Int::to_i64)
                    .is_some_and(|value| value % 2 == 0)
            {
                add_roots(radicand, var, out);
            }
        }
        FuncKind::Log => {
            if let [argument, base] = args {
                add_roots(argument, var, out);
                add_roots(base, var, out);
                let shifted = Expr::add(vec![base.clone(), Expr::int(-1)]);
                add_roots(&shifted, var, out);
            }
        }
        _ => {}
    }
}
fn critical_points_match(
    ctx: &VerificationContext<'_>,
    var: &SymbolId,
    op: RelOp,
    intervals: &[Interval],
    critical: &[QuadSurd],
) -> bool {
    for point in critical {
        let expected = interval_scan::in_domain(ctx, var, point)
            && interval_scan::holds_at(ctx.original_problem, var, point, op);
        if expected != interval_scan::point_in_intervals(intervals, point) {
            return false;
        }
    }
    true
}
fn samples_match(
    ctx: &VerificationContext<'_>,
    var: &SymbolId,
    op: RelOp,
    intervals: &[Interval],
    critical: &[QuadSurd],
) -> Option<VerifyFailure> {
    let Some(samples) = interval_scan::cell_samples(critical) else {
        return Some(VerifyFailure::IntervalSignMismatch);
    };
    for sample in samples {
        let holds = interval_scan::in_domain(ctx, var, &sample)
            && interval_scan::holds_at(ctx.original_problem, var, &sample, op);
        if holds != interval_scan::point_in_intervals(intervals, &sample) {
            return Some(VerifyFailure::IntervalSignMismatch);
        }
    }
    None
}

pub(crate) fn abs_sum_intervals(problem: &Expr, var: &SymbolId) -> Option<Vec<Interval>> {
    super::ineq_shapes_abs::abs_eq_intervals(problem, var)
}
