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
    ) || super::ineq_union_verify::is_union(item)
}

fn members(problem: &Expr) -> Option<&[Expr]> {
    match problem {
        Expr::System(items) if items.len() >= 2 => Some(items),
        _ => None,
    }
}

/// Each member must appear once with its own proof, without additional assumptions.
pub(super) fn bound_members(ctx: &VerificationContext<'_>, step: &crate::ast::Step) -> bool {
    use crate::ast::{BranchConnector, CaseItem, CaseSplitKind, StepDetail, SubProofRole};
    let Some(rows) = members(ctx.original_problem) else {
        return false;
    };
    let Some(StepDetail::CaseSplit {
        kind: CaseSplitKind::PiecewiseIntervals,
        connector: BranchConnector::And,
        items,
    }) = &step.detail
    else {
        return false;
    };
    step.before == step.after
        && items.len() == rows.len()
        && items.iter().zip(rows).all(|(item, row)| {
            let CaseItem::Branch {
                guard: None,
                subproof,
            } = item
            else {
                return false;
            };
            subproof.role == SubProofRole::SystemEliminated
                && subproof.problem == *row
                && subproof.target_vars.len() == 1
                && subproof.target_vars.first() == ctx.target_var
                && super::domain_check::intrinsic_only(&subproof.domain, row)
        })
}

/// Verifies an interval answer against every member inequality.
pub(crate) fn check_interval_sign_proof(
    ctx: &VerificationContext<'_>,
    step: Option<&crate::ast::Step>,
) -> Option<VerifyFailure> {
    let Some(Answer::IntervalSet { var, intervals }) = ctx.answer else {
        return Some(VerifyFailure::IntervalSignMismatch);
    };
    if intervals.is_empty() || ctx.target_var != Some(var) {
        return Some(VerifyFailure::IntervalSignMismatch);
    }
    matches_system(ctx, var, intervals, VerifyFailure::IntervalSignMismatch)?;
    if let Some(step) = step
        && matches_verified_subproofs(ctx, step, var, intervals)
    {
        return None;
    }
    Some(VerifyFailure::IntervalSignMismatch)
}

/// Verifies that the member inequalities have an empty intersection.
pub(crate) fn check_no_solution(
    ctx: &VerificationContext<'_>,
    step: Option<&crate::ast::Step>,
) -> Option<VerifyFailure> {
    let Some(Answer::NoSolution {
        base_set: crate::ast::BaseSet::Real,
    }) = ctx.answer
    else {
        return Some(VerifyFailure::NoSolutionUnproved);
    };
    let Some(var) = super::obligations::target_symbol(ctx, ctx.original_problem) else {
        return Some(VerifyFailure::NoSolutionUnproved);
    };
    matches_system(ctx, &var, &[], VerifyFailure::NoSolutionUnproved)?;
    if let Some(step) = step
        && matches_verified_subproofs(ctx, step, &var, &[])
    {
        return None;
    }
    Some(VerifyFailure::NoSolutionUnproved)
}

/// Certifies that `claimed` equals the exact intersection of every independently
/// verified member `SubProof` attached to `step`.
fn matches_verified_subproofs(
    ctx: &VerificationContext<'_>,
    step: &crate::ast::Step,
    var: &SymbolId,
    claimed: &[Interval],
) -> bool {
    use crate::ast::{CaseItem, StepDetail};
    if !super::domain_check::intrinsic_only(ctx.active_domain, ctx.original_problem)
        || !bound_members(ctx, step)
        || validate_intervals(claimed).is_none()
    {
        return false;
    }
    let Some(StepDetail::CaseSplit { items, .. }) = &step.detail else {
        return false;
    };
    let mut acc: Vec<Interval> = vec![Interval::all_reals()];
    for item in items {
        let CaseItem::Branch { subproof, .. } = item else {
            return false;
        };
        let member_ivs = match &subproof.answer {
            Answer::IntervalSet { var: mv, intervals } if mv == var => intervals.as_slice(),
            Answer::NoSolution {
                base_set: crate::ast::BaseSet::Real,
            } => &[],
            _ => return false,
        };
        let Some(next) = intersect_interval_lists(&acc, member_ivs) else {
            return false;
        };
        acc = next;
    }
    let Ok(expected) = crate::canon::interval::coalesce_intervals(acc, &Condition::empty()) else {
        return false;
    };
    expected.len() == claimed.len() && expected.iter().zip(claimed).all(|(a, b)| interval_eq(a, b))
}

fn intersect_interval_lists(lhs: &[Interval], rhs: &[Interval]) -> Option<Vec<Interval>> {
    let mut out = Vec::new();
    for a in lhs {
        for b in rhs {
            if let Some(iv) = intersect_pair(a, b)? {
                out.push(iv);
            }
        }
    }
    crate::canon::interval::coalesce_intervals(out, &Condition::empty()).ok()
}

fn intersect_pair(a: &Interval, b: &Interval) -> Option<Option<Interval>> {
    let cond = Condition::empty();
    let lower = match cmp_endpoint(a.lower().endpoint(), b.lower().endpoint(), &cond)? {
        Ordering::Greater => a.lower().clone(),
        Ordering::Less => b.lower().clone(),
        Ordering::Equal => {
            if !a.lower().is_inclusive() || b.lower().is_inclusive() {
                a.lower().clone()
            } else {
                b.lower().clone()
            }
        }
    };
    let upper = match cmp_endpoint(a.upper().endpoint(), b.upper().endpoint(), &cond)? {
        Ordering::Less => a.upper().clone(),
        Ordering::Greater => b.upper().clone(),
        Ordering::Equal => {
            if !a.upper().is_inclusive() || b.upper().is_inclusive() {
                a.upper().clone()
            } else {
                b.upper().clone()
            }
        }
    };
    let ord = cmp_endpoint(lower.endpoint(), upper.endpoint(), &cond)?;
    let valid = ord == Ordering::Less
        || (ord == Ordering::Equal && lower.is_inclusive() && upper.is_inclusive());
    Some(valid.then(|| Interval::new(lower, upper).ok()).flatten())
}

fn interval_eq(a: &Interval, b: &Interval) -> bool {
    let cond = Condition::empty();
    a.lower().is_inclusive() == b.lower().is_inclusive()
        && a.upper().is_inclusive() == b.upper().is_inclusive()
        && cmp_endpoint(a.lower().endpoint(), b.lower().endpoint(), &cond) == Some(Ordering::Equal)
        && cmp_endpoint(a.upper().endpoint(), b.upper().endpoint(), &cond) == Some(Ordering::Equal)
}

fn matches_system(
    ctx: &VerificationContext<'_>,
    var: &SymbolId,
    intervals: &[Interval],
    failure: VerifyFailure,
) -> Option<VerifyFailure> {
    if !super::domain_check::intrinsic_only(ctx.active_domain, ctx.original_problem)
        || validate_intervals(intervals).is_none()
    {
        return Some(failure);
    }
    let Some(items) = members(ctx.original_problem) else {
        return Some(failure);
    };
    let normalized: Vec<_> = items
        .iter()
        .map(|item| monotone(item, var).unwrap_or_else(|| item.clone()))
        .collect();
    let items = normalized.as_slice();
    let Some(mut critical) = critical_points(items, var) else {
        return Some(failure);
    };
    for iv in intervals {
        for bound in [iv.lower(), iv.upper()] {
            if let crate::ast::Endpoint::Finite(expr) = bound.endpoint() {
                let Some(v) = super::exact_eval::constant_expr_value(expr) else {
                    return Some(failure);
                };
                critical.push(v);
            }
        }
    }
    let Some(critical) = interval_scan::sorted_critical(critical) else {
        return Some(failure);
    };
    let Some(samples) = interval_scan::cell_samples(&critical) else {
        return Some(failure);
    };
    for point in samples.iter().chain(critical.iter()) {
        let expected = interval_scan::in_intrinsic_domain(ctx, var, point)
            && items.iter().all(|item| member_holds(item, var, point));
        if expected != interval_scan::point_in_intervals(intervals, point) {
            return Some(failure);
        }
    }
    None
}

fn same_base_exp_monotone(op: RelOp, l: &Expr, r: &Expr) -> Option<Expr> {
    if let (Expr::Func(crate::ast::FuncKind::Sqrt, la), Expr::Func(crate::ast::FuncKind::Sqrt, ra)) =
        (l, r)
        && la.len() == 1
        && ra.len() == 1
    {
        return Some(Expr::rel(op, la[0].clone(), ra[0].clone()));
    }
    let (Expr::Pow(bl, el), Expr::Pow(br, er)) = (l, r) else {
        return None;
    };
    let rl = super::exact_eval::constant_rational(bl)?;
    let rr = super::exact_eval::constant_rational(br)?;
    if rl != rr || !rl.is_positive() || rl.is_one() {
        return None;
    }
    Some(if rl < crate::num::Rat::one() {
        Expr::rel(op, er.as_ref().clone(), el.as_ref().clone())
    } else {
        Expr::rel(op, el.as_ref().clone(), er.as_ref().clone())
    })
}

// Replace each monotone comparison by an equivalent rational one before intersecting.
pub(super) fn monotone(item: &Expr, var: &SymbolId) -> Option<Expr> {
    use super::exact_eval::constant_rational;
    use crate::num::Rat;
    let (op, l, r) = rel_parts(item)?;
    if let Some(same) = same_base_exp_monotone(op, l, r) {
        return Some(same);
    }
    let (lhs, rhs, swap) = if l.free_symbols().contains(var) {
        (l, r, false)
    } else {
        (r, l, true)
    };
    if !rhs.free_symbols().is_empty() {
        return None;
    }
    let target = constant_rational(rhs)?;
    let (a, b, reverse) = match lhs {
        Expr::Func(crate::ast::FuncKind::Abs, args) if args.len() == 1 && !target.is_negative() => {
            (
                Expr::pow(args[0].clone(), Expr::int(2)),
                Expr::Rat(target.checked_pow(2).ok()?),
                false,
            )
        }
        Expr::Pow(base, exp) => {
            let radix = constant_rational(base)?;
            if !radix.is_positive() || radix.is_one() || !target.is_positive() {
                return None;
            }
            let n = (-64..=64).find(|&n| radix.checked_pow(n).ok().as_ref() == Some(&target))?;
            (
                exp.as_ref().clone(),
                Expr::int(i64::from(n)),
                radix < Rat::one(),
            )
        }
        Expr::Func(crate::ast::FuncKind::Log, args) if args.len() == 2 => {
            let radix = constant_rational(&args[1])?;
            if !radix.is_positive() || radix.is_one() {
                return None;
            }
            let bound = rational_power(&radix, &target)?;
            (args[0].clone(), bound, radix < Rat::one())
        }
        Expr::Func(crate::ast::FuncKind::Log10, args) if args.len() == 1 => {
            let ten = Rat::from_i64(10);
            let bound = rational_power(&ten, &target)?;
            (args[0].clone(), bound, false)
        }
        _ => return None,
    };
    Some(if swap != reverse {
        Expr::rel(op, b, a)
    } else {
        Expr::rel(op, a, b)
    })
}

fn rational_power(radix: &crate::num::Rat, exp: &crate::num::Rat) -> Option<Expr> {
    let val = if exp.is_integer() {
        let n = i32::try_from(exp.numer().to_i64()?).ok()?;
        if n.unsigned_abs() > 32 {
            return None;
        }
        radix.checked_pow(n).ok()?
    } else {
        let base_expr = if radix.is_integer() {
            Expr::Int(radix.numer())
        } else {
            Expr::Rat(radix.clone())
        };
        let surd =
            super::exact_eval::constant_expr_value(&Expr::pow(base_expr, Expr::Rat(exp.clone())))?;
        if !surd.b().is_zero() {
            return None;
        }
        surd.a().clone()
    };
    Some(if val.is_integer() {
        Expr::Int(val.numer())
    } else {
        Expr::Rat(val)
    })
}

fn member_holds(item: &Expr, var: &SymbolId, point: &QuadSurd) -> bool {
    if super::ineq_union_verify::is_union(item)
        && let Expr::FuncCall { args, .. } = item
    {
        return args.iter().any(|sub| member_holds(sub, var, point));
    }
    if let Some(ans) = super::ineq_log_sum_verify::system_member_holds(item, var, point) {
        return ans;
    }
    let Some((op, _, _)) = rel_parts(item) else {
        return false;
    };
    interval_scan::holds_at(item, var, point, op)
}

fn critical_points(items: &[Expr], var: &SymbolId) -> Option<Vec<QuadSurd>> {
    let mut critical = Vec::new();
    for item in items {
        if super::ineq_union_verify::is_union(item)
            && let Expr::FuncCall { args, .. } = item
        {
            critical.extend(critical_points(args, var)?);
            continue;
        }
        let (op, left, right) = rel_parts(item)?;
        if op == RelOp::Eq {
            return None;
        }
        if let Some((numer, denom)) = rational_eval::univariate_fraction(left, right, var) {
            critical.extend(interval_scan::roots_of(&numer)?);
            critical.extend(interval_scan::roots_of(&denom)?);
        } else if let Some(log_crit) = super::ineq_log_sum_verify::system_member_critical(item, var)
        {
            critical.extend(log_crit);
        } else {
            let mut item_crit = Vec::new();
            super::ineq_shapes::shape_boundaries(item, var, &mut item_crit);
            let sorted = interval_scan::sorted_critical(item_crit)?;
            if !super::ineq_shapes::root_complete(item, var, &sorted) {
                return None;
            }
            critical.extend(sorted);
        }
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
            check_interval_sign_proof(&ctx, None),
            Some(VerifyFailure::IntervalSignMismatch)
        );
    }
}
