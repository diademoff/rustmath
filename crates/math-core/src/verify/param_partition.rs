//! Parametric case-split partition completeness checking.

use std::collections::{BTreeMap, BTreeSet};

use crate::ast::{
    Answer, Condition, ConditionalBranch, Constraint, Domain, Expr, Guard,
    MAX_CONDITIONAL_BRANCHES, RelOp, SymbolId, VerifyFailure,
};
use crate::num::Rat;

use super::eval;
use super::obligations::VerificationContext;

pub(super) const MAX_PARTITION_STEPS: usize = 256;
pub(super) const MAX_GUARDS_PER_BRANCH: usize = 16;

pub(crate) fn check_partition_ctx(ctx: &VerificationContext<'_>) -> Option<VerifyFailure> {
    match ctx.answer {
        Some(Answer::Conditional { branches }) => {
            check_partition(ctx.original_problem, branches, ctx.active_domain).err()
        }
        _ => Some(VerifyFailure::ParametricPartitionIncomplete),
    }
}
pub(super) fn check_partition(
    problem: &Expr,
    branches: &[ConditionalBranch],
    active: &Domain,
) -> Result<(), VerifyFailure> {
    if branches.is_empty() {
        return Err(VerifyFailure::ParametricPartitionIncomplete);
    }
    if branches.len() > MAX_CONDITIONAL_BRANCHES {
        return Err(VerifyFailure::BudgetExceeded("conditional_branch_budget"));
    }
    let problem_domain = problem_intrinsic_domain(problem, active.base_set);
    for (index, branch) in branches.iter().enumerate() {
        if matches!(*branch.answer, Answer::Conditional { .. }) {
            return Err(VerifyFailure::ParametricPartitionIncomplete);
        }
        if branch.domain.base_set != active.base_set
            || matches!(
                *branch.answer,
                Answer::NoSolution { base_set }
                    if active.base_set != crate::ast::BaseSet::Real || base_set != active.base_set
            )
        {
            return Err(VerifyFailure::ParametricBranchInvalid {
                branch_index: index,
            });
        }
        if !domain_covers(&branch.domain, &branch.condition) {
            return Err(VerifyFailure::ParametricBranchInvalid {
                branch_index: index,
            });
        }
        if !domain_within(&problem_domain, &branch.domain, &branch.condition) {
            return Err(VerifyFailure::ParametricPartitionIncomplete);
        }
    }
    let conditions = branches
        .iter()
        .map(|b| active_implied_stripped(&b.condition, &problem_domain))
        .collect::<Vec<_>>();
    let mut budget = MAX_PARTITION_STEPS;
    partition_complete(&conditions, &mut budget)
        .then_some(())
        .ok_or(VerifyFailure::ParametricPartitionIncomplete)
}

/// Derives the intrinsic domain from `problem` alone, never trusting solver-added guards.
pub(super) fn problem_intrinsic_domain(problem: &Expr, base_set: crate::ast::BaseSet) -> Domain {
    let mut required = BTreeSet::new();
    super::domain_check::collect_required(problem, base_set, &mut required);
    Domain {
        base_set,
        constraints: required,
    }
}

/// Removes guards already guaranteed by the original problem's intrinsic domain.
fn active_implied_stripped(condition: &Condition, problem_domain: &Domain) -> BTreeSet<Guard> {
    condition
        .guards()
        .iter()
        .filter(|guard| {
            let Some(constraint) = guard_constraint(guard) else {
                return true;
            };
            super::domain_check_imply::covers_set(problem_domain, &BTreeSet::from([constraint]))
                .is_err()
        })
        .cloned()
        .collect()
}
fn domain_within(active: &Domain, domain: &Domain, condition: &Condition) -> bool {
    let mut extended = active.clone();
    for guard in condition.guards() {
        if let Some(constraint) = guard_constraint(guard) {
            extended.insert(constraint);
        }
    }
    let bindings = condition_bindings(condition);
    for present in &active.constraints {
        extended.insert(specialized_constraint(present, &bindings));
    }
    domain.constraints.iter().all(|added| {
        extended
            .constraints
            .iter()
            .any(|present| compatible_constraint(present, added))
            || matches!(
                added,
                Constraint::NonZero(expr)
                    if super::sym_surd::poly_of(expr)
                        .is_some_and(|poly| super::sym_surd::nonzero(&extended, &poly))
            )
    })
}

pub(super) fn condition_bindings(condition: &Condition) -> BTreeMap<SymbolId, Expr> {
    let mut bindings = BTreeMap::new();
    for guard in condition.guards() {
        if guard.op() == RelOp::Eq
            && let Some((symbol, value)) = constant_root(guard.lhs())
        {
            bindings.insert(symbol, super::numeric_eval::rat_expr(&value));
        }
    }
    bindings
}

fn specialized_constraint(
    constraint: &Constraint,
    bindings: &BTreeMap<SymbolId, Expr>,
) -> Constraint {
    if bindings.is_empty() {
        return constraint.clone();
    }
    let substitute = |expr: &Expr| crate::ast::substitution::substitute(expr, bindings);
    match constraint {
        Constraint::NonZero(expr) => Constraint::NonZero(substitute(expr)),
        Constraint::NonNegative(expr) => Constraint::NonNegative(substitute(expr)),
        Constraint::Positive(expr) => Constraint::Positive(substitute(expr)),
        Constraint::Negative(expr) => Constraint::Negative(substitute(expr)),
        Constraint::Zero(expr) => Constraint::Zero(substitute(expr)),
    }
}

fn compatible_constraint(present: &Constraint, added: &Constraint) -> bool {
    same_constraint(present, added) || constraint_implies(present, added)
}
fn constraint_implies(from: &Constraint, to: &Constraint) -> bool {
    let (subject_from, subject_to) = match (from, to) {
        (Constraint::NonZero(a), Constraint::NonZero(b))
        | (Constraint::NonNegative(a), Constraint::NonNegative(b))
        | (Constraint::Positive(a), Constraint::Positive(b))
        | (Constraint::Negative(a), Constraint::Negative(b))
        | (Constraint::Zero(a), Constraint::Zero(b)) => (a, b),
        (Constraint::Positive(a), Constraint::NonZero(b) | Constraint::NonNegative(b))
        | (Constraint::Negative(a), Constraint::NonZero(b))
        | (Constraint::Zero(a), Constraint::NonNegative(b)) => (a, b),
        _ => return false,
    };
    eval::equivalent(subject_from, subject_to)
}
fn domain_covers(domain: &Domain, condition: &Condition) -> bool {
    condition.guards().iter().all(|guard| {
        guard_constraint(guard).is_some_and(|needed| constraint_covered(domain, &needed))
    })
}
pub(super) fn guard_constraint(guard: &Guard) -> Option<Constraint> {
    Some(match guard.op() {
        RelOp::Eq => Constraint::Zero(guard.lhs().clone()),
        RelOp::Neq => Constraint::NonZero(guard.lhs().clone()),
        RelOp::Gt => Constraint::Positive(guard.lhs().clone()),
        RelOp::Ge => Constraint::NonNegative(guard.lhs().clone()),
        RelOp::Lt => Constraint::Negative(guard.lhs().clone()),
        RelOp::Le => Constraint::NonNegative(Expr::mul(vec![Expr::int(-1), guard.lhs().clone()])),
    })
}
fn constraint_covered(domain: &Domain, needed: &Constraint) -> bool {
    domain.constraints.iter().any(|present| {
        same_constraint(present, needed)
            || matches!(
                (present, needed),
                (Constraint::Positive(a), Constraint::NonZero(b) | Constraint::NonNegative(b))
                    | (Constraint::Negative(a), Constraint::NonZero(b))
                    if eval::equivalent(a, b)
            )
    })
}
fn same_constraint(left: &Constraint, right: &Constraint) -> bool {
    match (left, right) {
        (Constraint::NonZero(a), Constraint::NonZero(b))
        | (Constraint::NonNegative(a), Constraint::NonNegative(b))
        | (Constraint::Positive(a), Constraint::Positive(b))
        | (Constraint::Negative(a), Constraint::Negative(b))
        | (Constraint::Zero(a), Constraint::Zero(b)) => eval::equivalent(a, b),
        _ => false,
    }
}
pub(super) fn partition_complete(conditions: &[BTreeSet<Guard>], budget: &mut usize) -> bool {
    if *budget == 0 {
        return false;
    }
    *budget -= 1;
    if conditions
        .iter()
        .any(|condition| condition.len() > MAX_GUARDS_PER_BRANCH)
    {
        return false;
    }
    if conditions.len() == 1 && conditions[0].is_empty() {
        return true;
    }
    for expr in candidate_exprs(conditions) {
        let groups = split_zero(conditions, &expr)
            .or_else(|| split_ternary(conditions, &expr))
            .or_else(|| split_order(conditions, &expr));
        if let Some(groups) = groups
            && groups.iter().all(|group| partition_complete(group, budget))
        {
            return true;
        }
    }
    finite_splits(conditions, budget) || super::param_partition_1d::linear_1d_complete(conditions)
}
fn candidate_exprs(conditions: &[BTreeSet<Guard>]) -> Vec<Expr> {
    conditions
        .iter()
        .flat_map(|c| c.iter().map(|g| g.lhs().clone()))
        .collect::<BTreeSet<_>>()
        .into_iter()
        .collect()
}
fn guard_on(condition: &BTreeSet<Guard>, expr: &Expr, op: RelOp) -> bool {
    condition.iter().any(|g| g.op() == op && g.lhs() == expr)
}
/// Removes only the exact guard selected by the split, never other guards on the same lhs.
fn strip(condition: &BTreeSet<Guard>, expr: &Expr, op: RelOp) -> BTreeSet<Guard> {
    condition
        .iter()
        .filter(|guard| !(guard.op() == op && guard.lhs() == expr))
        .cloned()
        .collect()
}
fn split_zero(conditions: &[BTreeSet<Guard>], expr: &Expr) -> Option<Vec<Vec<BTreeSet<Guard>>>> {
    let mut left = Vec::new();
    let mut right = Vec::new();
    for condition in conditions {
        match (
            guard_on(condition, expr, RelOp::Eq),
            guard_on(condition, expr, RelOp::Neq),
        ) {
            (true, false) => left.push(strip(condition, expr, RelOp::Eq)),
            (false, true) => right.push(strip(condition, expr, RelOp::Neq)),
            _ => return None,
        }
    }
    (!left.is_empty() && !right.is_empty()).then_some(vec![left, right])
}
fn split_ternary(conditions: &[BTreeSet<Guard>], expr: &Expr) -> Option<Vec<Vec<BTreeSet<Guard>>>> {
    let ops = [RelOp::Lt, RelOp::Eq, RelOp::Gt];
    let mut groups = [Vec::new(), Vec::new(), Vec::new()];
    for condition in conditions {
        let hits = ops
            .iter()
            .filter(|op| guard_on(condition, expr, **op))
            .count();
        if hits != 1 {
            return None;
        }
        let index = ops.iter().position(|op| guard_on(condition, expr, *op))?;
        groups[index].push(strip(condition, expr, ops[index]));
    }
    groups
        .iter()
        .all(|group| !group.is_empty())
        .then(|| groups.to_vec())
}
fn split_order(conditions: &[BTreeSet<Guard>], expr: &Expr) -> Option<Vec<Vec<BTreeSet<Guard>>>> {
    for (below_op, above_op) in [(RelOp::Le, RelOp::Gt), (RelOp::Lt, RelOp::Ge)] {
        let mut below = Vec::new();
        let mut above = Vec::new();
        let mut valid = true;
        for condition in conditions {
            match (
                guard_on(condition, expr, below_op),
                guard_on(condition, expr, above_op),
            ) {
                (true, false) => below.push(strip(condition, expr, below_op)),
                (false, true) => above.push(strip(condition, expr, above_op)),
                _ => {
                    valid = false;
                    break;
                }
            }
        }
        if valid && !below.is_empty() && !above.is_empty() {
            return Some(vec![below, above]);
        }
    }
    None
}
fn finite_splits(conditions: &[BTreeSet<Guard>], budget: &mut usize) -> bool {
    let mut by_symbol: BTreeMap<SymbolId, Vec<Expr>> = BTreeMap::new();
    for condition in conditions {
        for guard in condition {
            if matches!(guard.op(), RelOp::Eq | RelOp::Neq)
                && let Some(symbol) = constant_root(guard.lhs()).map(|(symbol, _)| symbol)
            {
                let guards = by_symbol.entry(symbol).or_default();
                if !guards.contains(guard.lhs()) {
                    guards.push(guard.lhs().clone());
                }
            }
        }
    }
    by_symbol
        .values()
        .any(|guards| finite_split(conditions, guards, budget))
}
fn finite_split(conditions: &[BTreeSet<Guard>], guards: &[Expr], budget: &mut usize) -> bool {
    if guards.is_empty() {
        return false;
    }
    let mut groups = vec![Vec::new(); guards.len()];
    let mut complement = Vec::new();
    for condition in conditions {
        let mut selected = None;
        let mut not_count = 0;
        for (index, guard) in guards.iter().enumerate() {
            if guard_on(condition, guard, RelOp::Eq) && selected.replace(index).is_some() {
                return false;
            }
            if guard_on(condition, guard, RelOp::Neq) {
                not_count += 1;
            }
        }
        match selected {
            Some(index) if not_count == 0 => {
                groups[index].push(strip(condition, &guards[index], RelOp::Eq));
            }
            None if not_count == guards.len() => {
                let stripped = guards.iter().fold(condition.clone(), |acc, guard| {
                    strip(&acc, guard, RelOp::Neq)
                });
                complement.push(stripped);
            }
            _ => return false,
        }
    }
    if groups.iter().any(Vec::is_empty) || complement.is_empty() {
        return false;
    }
    groups.push(complement);
    groups.iter().all(|group| partition_complete(group, budget))
}
pub(super) fn constant_root(lhs: &Expr) -> Option<(SymbolId, Rat)> {
    match lhs {
        Expr::Symbol(symbol) => Some((symbol.clone(), Rat::zero())),
        Expr::Add(items) if items.len() == 2 => {
            let mut symbol = None;
            let mut constant = None;
            for item in items {
                match item {
                    Expr::Symbol(name) if symbol.is_none() => symbol = Some(name.clone()),
                    Expr::Int(value) if constant.is_none() => {
                        constant = Some(Rat::from_int(value.clone()))
                    }
                    Expr::Rat(value) if constant.is_none() => constant = Some(value.clone()),
                    _ => return None,
                }
            }
            Some((symbol?, Rat::zero().checked_sub(&constant?).ok()?))
        }
        _ => None,
    }
}
