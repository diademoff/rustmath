//! Independent verification of one-variable inequality systems.

use core::cmp::Ordering;

use crate::ast::{Answer, Condition, Expr, Interval, RelOp, SymbolId, VerifyFailure};
use crate::canon::interval::cmp_endpoint;
use crate::canon::surd::QuadSurd;

use super::interval_scan::{self, rel_parts};
use super::obligations::VerificationContext;
use super::rational_eval;

/// True for a system whose members are all inequalities.
pub(crate) fn is_system(problem: &Expr) -> bool {
    matches!(problem, Expr::System(items) if items.len() >= 2 && items.iter().all(is_member))
}

fn is_member(item: &Expr) -> bool {
    matches!(
        item,
        Expr::Rel(RelOp::Lt | RelOp::Le | RelOp::Gt | RelOp::Ge, _, _)
    )
}

fn members(problem: &Expr) -> Option<&[Expr]> {
    match problem {
        Expr::System(items) if items.len() >= 2 => Some(items),
        _ => None,
    }
}

/// Verifies an interval answer against every member inequality.
pub(crate) fn check_interval_sign_proof(ctx: &VerificationContext<'_>) -> Option<VerifyFailure> {
    let Some(Answer::IntervalSet { var, intervals }) = ctx.answer else {
        return Some(VerifyFailure::IntervalSignMismatch);
    };
    if intervals.is_empty() {
        return Some(VerifyFailure::IntervalSignMismatch);
    }
    matches_system(ctx, var, intervals, VerifyFailure::IntervalSignMismatch)
}

/// Verifies that the member inequalities have an empty intersection.
pub(crate) fn check_no_solution(ctx: &VerificationContext<'_>) -> Option<VerifyFailure> {
    let Some(Answer::NoSolution { .. }) = ctx.answer else {
        return Some(VerifyFailure::NoSolutionUnproved);
    };
    let Some(var) = super::obligations::target_symbol(ctx, ctx.original_problem) else {
        return Some(VerifyFailure::NoSolutionUnproved);
    };
    matches_system(ctx, &var, &[], VerifyFailure::NoSolutionUnproved)
}

fn matches_system(
    ctx: &VerificationContext<'_>,
    var: &SymbolId,
    intervals: &[Interval],
    failure: VerifyFailure,
) -> Option<VerifyFailure> {
    if validate_intervals(intervals).is_none() {
        return Some(failure);
    }
    let Some(items) = members(ctx.original_problem) else {
        return Some(failure);
    };
    let Some(critical) = critical_points(items, var) else {
        return Some(failure);
    };
    let Some(samples) = interval_scan::cell_samples(&critical) else {
        return Some(failure);
    };
    for point in samples.iter().chain(critical.iter()) {
        let expected = interval_scan::in_domain(ctx, var, point)
            && items.iter().all(|item| member_holds(item, var, point));
        if expected != interval_scan::point_in_intervals(intervals, point) {
            return Some(failure);
        }
    }
    None
}

fn member_holds(item: &Expr, var: &SymbolId, point: &QuadSurd) -> bool {
    let Some((op, _, _)) = rel_parts(item) else {
        return false;
    };
    interval_scan::holds_at(item, var, point, op)
}

fn critical_points(items: &[Expr], var: &SymbolId) -> Option<Vec<QuadSurd>> {
    let mut critical = Vec::new();
    for item in items {
        let (op, left, right) = rel_parts(item)?;
        if op == RelOp::Eq {
            return None;
        }
        let (numer, denom) = rational_eval::univariate_fraction(left, right, var)?;
        critical.extend(interval_scan::roots_of(&numer)?);
        critical.extend(interval_scan::roots_of(&denom)?);
    }
    interval_scan::sorted_critical(critical)
}

fn validate_intervals(intervals: &[Interval]) -> Option<()> {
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

#[cfg(test)]
#[allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]
mod tests {
    use super::*;
    use crate::ast::Bound;

    #[test]
    fn closed_point_interval_is_valid() {
        let interval =
            Interval::new(Bound::closed(Expr::int(3)), Bound::closed(Expr::int(3))).unwrap();
        assert!(validate_intervals(&[interval]).is_some());
    }

    #[test]
    fn empty_interval_list_is_structurally_valid() {
        assert!(validate_intervals(&[]).is_some());
    }

    #[test]
    fn overlapping_intervals_are_rejected_by_check() {
        let problem = Expr::system(vec![
            Expr::rel(RelOp::Gt, Expr::sym("x"), Expr::int(0)),
            Expr::rel(RelOp::Lt, Expr::sym("x"), Expr::int(5)),
        ]);
        let var = SymbolId::new("x");
        let vars = vec![var.clone()];
        let domain = crate::ast::Domain::real();
        let bad = Answer::IntervalSet {
            var: var.clone(),
            intervals: vec![
                Interval::new(Bound::open(Expr::int(0)), Bound::open(Expr::int(4))).unwrap(),
                Interval::new(Bound::open(Expr::int(2)), Bound::open(Expr::int(5))).unwrap(),
            ],
        };
        let ctx = VerificationContext::new(&problem, Some(&var), &vars, &domain, Some(&bad));
        assert_eq!(
            check_interval_sign_proof(&ctx),
            Some(VerifyFailure::IntervalSignMismatch)
        );
    }
}
