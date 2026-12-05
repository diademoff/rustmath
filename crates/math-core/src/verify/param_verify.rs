//! Independent verification of parametric case splits.
#[rustfmt::skip]
mod dense {
use std::collections::{BTreeMap, BTreeSet};
use crate::ast::{
    Answer, BranchReport, Condition, ConditionalBranch, Constraint, Domain, Expr, Guard, RelOp,
    SymbolId, VerifyFailure, MAX_CONDITIONAL_BRANCHES,
};
use crate::num::Rat; use super::super::branch_ineq;
use super::super::eval;
use super::super::obligations::{target_symbol, verify_step, VerificationContext};
use super::super::sym_surd;
use super::super::system_verify;
const MAX_PARTITION_STEPS: usize = 256;
const MAX_GUARDS_PER_BRANCH: usize = 16;
pub(crate) fn check_partition_ctx(ctx: &VerificationContext<'_>) -> Option<VerifyFailure> {
    match ctx.answer {
        Some(Answer::Conditional { branches }) => check_partition(branches, ctx.active_domain).err(),
        _ => Some(VerifyFailure::ParametricPartitionIncomplete),
    }
}
fn check_partition(branches: &[ConditionalBranch], active: &Domain) -> Result<(), VerifyFailure> {
    if branches.is_empty() {
        return Err(VerifyFailure::ParametricPartitionIncomplete);
    }
    if branches.len() > MAX_CONDITIONAL_BRANCHES {
        return Err(VerifyFailure::BudgetExceeded("conditional_branch_budget"));
    }
    for (index, branch) in branches.iter().enumerate() {
        if matches!(*branch.answer, Answer::Conditional { .. }) {
            return Err(VerifyFailure::ParametricPartitionIncomplete);
        }
        if !domain_covers(&branch.domain, &branch.condition) {
            return Err(VerifyFailure::ParametricBranchInvalid { branch_index: index });
        }
        if !domain_within(active, &branch.domain, &branch.condition) {
            return Err(VerifyFailure::ParametricPartitionIncomplete);
        }
    }
    let conditions = branches.iter().map(|b| b.condition.guards().clone()).collect::<Vec<_>>();
    let mut budget = MAX_PARTITION_STEPS;
    partition_complete(&conditions, &mut budget).then_some(()).ok_or(VerifyFailure::ParametricPartitionIncomplete)
}
fn domain_within(active: &Domain, domain: &Domain, condition: &Condition) -> bool {
    let mut extended = active.clone();
    for guard in condition.guards() {
        if let Some(constraint) = guard_constraint(guard) {
            extended.insert(constraint);
        }
    }
    domain.constraints.iter().all(|added| {
        extended.constraints.iter().any(|present| compatible_constraint(present, added))
    })
}
fn compatible_constraint(present: &Constraint, added: &Constraint) -> bool {
    same_constraint(present, added)
        || constraint_implies(present, added)
        || constraint_implies(added, present)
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
fn guard_constraint(guard: &Guard) -> Option<Constraint> {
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
fn partition_complete(conditions: &[BTreeSet<Guard>], budget: &mut usize) -> bool {
    if *budget == 0 {
        return false;
    }
    *budget -= 1;
    if conditions.iter().any(|condition| condition.len() > MAX_GUARDS_PER_BRANCH) {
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
    finite_splits(conditions, budget)
}
fn candidate_exprs(conditions: &[BTreeSet<Guard>]) -> Vec<Expr> {
    conditions.iter().flat_map(|c| c.iter().map(|g| g.lhs().clone())).collect::<BTreeSet<_>>().into_iter().collect()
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
        let hits = ops.iter().filter(|op| guard_on(condition, expr, **op)).count();
        if hits != 1 {
            return None;
        }
        let index = ops.iter().position(|op| guard_on(condition, expr, *op))?;
        groups[index].push(strip(condition, expr, ops[index]));
    }
    groups.iter().all(|group| !group.is_empty()).then(|| groups.to_vec())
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
    by_symbol.values().any(|guards| finite_split(conditions, guards, budget))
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
fn constant_root(lhs: &Expr) -> Option<(SymbolId, Rat)> {
    match lhs {
        Expr::Symbol(symbol) => Some((symbol.clone(), Rat::zero())),
        Expr::Add(items) if items.len() == 2 => {
            let mut symbol = None;
            let mut constant = None;
            for item in items {
                match item {
                    Expr::Symbol(name) if symbol.is_none() => symbol = Some(name.clone()),
                    Expr::Int(value) if constant.is_none() => constant = Some(Rat::from_int(value.clone())),
                    Expr::Rat(value) if constant.is_none() => constant = Some(value.clone()),
                    _ => return None,
                }
            }
            Some((symbol?, Rat::zero().checked_sub(&constant?).ok()?))
        }
        _ => None,
    }
}
pub(crate) fn verify_conditional(problem: &Expr, target_vars: &[SymbolId], branches: &[ConditionalBranch], active: &Domain) -> (Vec<BranchReport>, Vec<VerifyFailure>) {
    if let Err(failure) = check_partition(branches, active) {
        return (Vec::new(), vec![failure]);
    }
    let mut reports = Vec::with_capacity(branches.len());
    let mut failures = Vec::new();
    for (index, branch) in branches.iter().enumerate() {
        let report = verify_branch(problem, target_vars, branch, index);
        if !report.passed() {
            failures.push(VerifyFailure::ParametricBranchInvalid { branch_index: index });
        }
        reports.push(report);
    }
    (reports, failures)
}
fn verify_branch(
    problem: &Expr,
    target_vars: &[SymbolId],
    branch: &ConditionalBranch,
    index: usize,
) -> BranchReport {
    let domain = branch_domain(&branch.domain, &branch.condition);
    let substituted = substitute_params(problem, &branch.condition);
    let ctx = VerificationContext {
        original_problem: &substituted,
        target_var: target_vars.first(),
        target_vars,
        active_domain: &domain,
        answer: Some(&branch.answer),
    };
    let mut step_reports = Vec::with_capacity(branch.steps.len());
    for (step_index, step) in branch.steps.iter().enumerate() {
        step_reports.push(verify_step(&ctx, step, step_index));
    }
    let mut failures = Vec::new();
    for (position, pair) in branch.steps.windows(2).enumerate() {
        if !eval::equivalent(&pair[0].after, &pair[1].before) {
            failures.push(VerifyFailure::StepChainBroken { index: position + 1 });
        }
    }
    if let Some(failure) = check_branch_answer(&ctx) {
        failures.push(failure);
    }
    BranchReport::new(index, step_reports, failures)
}
fn branch_domain(domain: &Domain, condition: &Condition) -> Domain {
    let mut branch = domain.clone();
    for guard in condition.guards() {
        if let Some(constraint) = guard_constraint(guard) {
            branch.insert(constraint);
        }
    }
    branch
}
fn substitute_params(problem: &Expr, condition: &Condition) -> Expr {
    let mut bindings = BTreeMap::new();
    for guard in condition.guards() {
        if guard.op() == RelOp::Eq
            && let Some((symbol, value)) = constant_root(guard.lhs())
        {
            bindings.insert(symbol, rat_expr(&value));
        }
    }
    substitute_expr(problem, &bindings, 0)
}
fn rat_expr(value: &Rat) -> Expr {
    if value.is_integer() { Expr::Int(value.numer()) } else { Expr::Rat(value.clone()) }
}
fn substitute_expr(expr: &Expr, bindings: &BTreeMap<SymbolId, Expr>, depth: usize) -> Expr {
    if depth > 64 { return expr.clone(); }
    let next = depth + 1;
    match expr {
        Expr::Symbol(name) => bindings.get(name).cloned().unwrap_or_else(|| expr.clone()),
        Expr::Pow(base, exponent) => Expr::pow(substitute_expr(base, bindings, next), substitute_expr(exponent, bindings, next)),
        Expr::Mul(items) => Expr::mul(substitute_items(items, bindings, next)),
        Expr::Add(items) => Expr::add(substitute_items(items, bindings, next)),
        Expr::Func(kind, args) => Expr::func(*kind, substitute_items(args, bindings, next)),
        Expr::Rel(op, left, right) => Expr::rel(*op, substitute_expr(left, bindings, next), substitute_expr(right, bindings, next)),
        Expr::System(items) => Expr::system(substitute_items(items, bindings, next)),
        _ => expr.clone(),
    }
}
fn substitute_items(items: &[Expr], bindings: &BTreeMap<SymbolId, Expr>, depth: usize) -> Vec<Expr> {
    items.iter().map(|item| substitute_expr(item, bindings, depth)).collect()
}
fn check_branch_answer(ctx: &VerificationContext<'_>) -> Option<VerifyFailure> {
    match ctx.answer? {
        Answer::RootSet { roots, .. } => {
            let Some(var) = target_symbol(ctx, ctx.original_problem) else {
                return Some(VerifyFailure::NonZeroResidual);
            };
            sym_surd::check_roots(ctx.original_problem, ctx.active_domain, &var, roots)
        }
        Answer::NoSolution { .. } => check_no_solution(ctx),
        Answer::Identity(_) => {
            let Some(var) = target_symbol(ctx, ctx.original_problem) else {
                return Some(VerifyFailure::IdentityUnproved);
            };
            super::super::solution::check_symbolic_identity(ctx.original_problem, ctx.active_domain, &var)
        }
        Answer::IntervalSet { var, intervals } => {
            let Some(target) = target_symbol(ctx, ctx.original_problem) else {
                return Some(VerifyFailure::IntervalSignMismatch);
            };
            if *var != target {
                return Some(VerifyFailure::IntervalSignMismatch);
            }
            branch_ineq::check(ctx.original_problem, ctx.active_domain, &target, intervals)
        }
        Answer::SystemSolution { .. } => system_verify::check_system_answer(ctx),
        Answer::Expr(_) | Answer::Conditional { .. } => Some(VerifyFailure::NonZeroResidual),
    }
}
fn check_no_solution(ctx: &VerificationContext<'_>) -> Option<VerifyFailure> {
    if matches!(ctx.original_problem, Expr::System(_)) {
        return system_verify::check_system_no_solution(ctx);
    }
    let Some(var) = target_symbol(ctx, ctx.original_problem) else {
        return Some(VerifyFailure::NoSolutionUnproved);
    };
    if matches!(ctx.original_problem, Expr::Rel(RelOp::Eq, _, _)) {
        return super::super::solution::check_symbolic_no_solution(
            ctx.original_problem,
            ctx.active_domain,
            &var,
        );
    }
    match branch_ineq::proves_empty(ctx.original_problem, ctx.active_domain, &var) {
        Some(true) => None,
        _ => Some(VerifyFailure::NoSolutionUnproved),
    }
}

#[cfg(test)]
#[rustfmt::skip]
#[allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]
mod tests {
    use super::*;
    use crate::ast::{Answer, BaseSet, Confidence};

    fn branch(condition: Condition, domain: Domain) -> ConditionalBranch {
        ConditionalBranch::new(condition, Vec::new(), Answer::NoSolution { base_set: BaseSet::Real }, domain, Confidence::Proved)
    }
    fn condition(guards: Vec<Guard>) -> Condition { Condition::from_guards(guards) }
    fn domain(constraints: Vec<Constraint>) -> Domain {
        let mut domain = Domain::real();
        for constraint in constraints { domain.insert(constraint); }
        domain
    }

    #[test]
    fn rejects_extra_conflicting_guard_on_same_expression() {
        let p = Expr::sym("p");
        let branches = vec![
            branch(
                condition(vec![Guard::zero(p.clone()), Guard::positive(p.clone())]),
                domain(vec![Constraint::zero(p.clone()), Constraint::positive(p.clone())]),
            ),
            branch(
                condition(vec![Guard::non_zero(p.clone())]),
                domain(vec![Constraint::non_zero(p)]),
            ),
        ];
        assert_eq!(
            check_partition(&branches, &Domain::real()),
            Err(VerifyFailure::ParametricPartitionIncomplete)
        );
    }

    #[test]
    fn rejects_fabricated_domain_constraint() {
        let p = Expr::sym("p");
        let h = Expr::sym("h");
        let branches = vec![
            branch(
                condition(vec![Guard::zero(p.clone())]),
                domain(vec![Constraint::zero(p.clone()), Constraint::zero(h)]),
            ),
            branch(
                condition(vec![Guard::non_zero(p.clone())]),
                domain(vec![Constraint::non_zero(p)]),
            ),
        ];
        assert_eq!(
            check_partition(&branches, &Domain::real()),
            Err(VerifyFailure::ParametricPartitionIncomplete)
        );
    }

    #[test]
    fn budget_exhaustion_fails_closed() {
        let conditions = vec![BTreeSet::new()];
        let mut budget = 0;
        assert!(!partition_complete(&conditions, &mut budget));
    }

    #[test]
    fn guard_cap_fails_closed() {
        let guards = (0..=MAX_GUARDS_PER_BRANCH)
            .map(|index| Guard::positive(Expr::sym(&format!("p{index}"))))
            .collect();
        let conditions = vec![guards];
        let mut budget = MAX_PARTITION_STEPS;
        assert!(!partition_complete(&conditions, &mut budget));
    }
}
}
pub(crate) use dense::*;
