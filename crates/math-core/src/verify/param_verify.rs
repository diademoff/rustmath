//! Independent verification of parametric case splits.

use std::collections::BTreeMap;

use crate::ast::{
    Answer, BranchReport, Condition, ConditionalBranch, Domain, Expr, RelOp, SymbolId,
    VerifyFailure,
};
use crate::num::Rat;

use super::chain_equiv::chain_equiv;
use super::obligations::{VerificationContext, target_symbol, verify_step};
use super::param_partition::{check_partition, constant_root, guard_constraint};
use super::{branch_ineq, sym_surd, system_verify};

pub(crate) use super::param_partition::check_partition_ctx;

pub(crate) fn verify_conditional(
    problem: &Expr,
    target_vars: &[SymbolId],
    branches: &[ConditionalBranch],
    active: &Domain,
) -> (Vec<BranchReport>, Vec<VerifyFailure>) {
    if let Err(failure) = check_partition(branches, active) {
        return (Vec::new(), vec![failure]);
    }
    let mut reports = Vec::with_capacity(branches.len());
    let mut failures = Vec::new();
    for (index, branch) in branches.iter().enumerate() {
        let report = verify_branch(problem, target_vars, branch, index);
        if !report.passed() {
            failures.push(VerifyFailure::ParametricBranchInvalid {
                branch_index: index,
            });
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
    let ctx = VerificationContext::new(
        &substituted,
        target_vars.first(),
        target_vars,
        &domain,
        Some(&branch.answer),
    );
    let mut step_reports = Vec::with_capacity(branch.steps.len());
    for (step_index, step) in branch.steps.iter().enumerate() {
        step_reports.push(verify_step(&ctx, step, step_index));
    }
    let mut failures = Vec::new();
    for (position, pair) in branch.steps.windows(2).enumerate() {
        if !chain_equiv(&pair[0].after, &pair[1].before) {
            failures.push(VerifyFailure::StepChainBroken {
                index: position + 1,
            });
        }
    }
    if let Some(first) = branch.steps.first()
        && !chain_equiv(&first.before, &substituted)
    {
        failures.push(VerifyFailure::StepChainBroken { index: 0 });
    }
    if let Some(failure) = check_branch_answer(&ctx) {
        failures.push(failure);
    }
    if let Some(failure) = super::solution::implication_closure(&substituted, &branch.steps) {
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
    if value.is_integer() {
        Expr::Int(value.numer())
    } else {
        Expr::Rat(value.clone())
    }
}
fn substitute_expr(expr: &Expr, bindings: &BTreeMap<SymbolId, Expr>, depth: usize) -> Expr {
    if depth > 64 {
        return expr.clone();
    }
    let next = depth + 1;
    match expr {
        Expr::Symbol(name) => bindings.get(name).cloned().unwrap_or_else(|| expr.clone()),
        Expr::Pow(base, exponent) => Expr::pow(
            substitute_expr(base, bindings, next),
            substitute_expr(exponent, bindings, next),
        ),
        Expr::Mul(items) => Expr::mul(substitute_items(items, bindings, next)),
        Expr::Add(items) => Expr::add(substitute_items(items, bindings, next)),
        Expr::Func(kind, args) => Expr::func(*kind, substitute_items(args, bindings, next)),
        Expr::Rel(op, left, right) => Expr::rel(
            *op,
            substitute_expr(left, bindings, next),
            substitute_expr(right, bindings, next),
        ),
        Expr::System(items) => Expr::system(substitute_items(items, bindings, next)),
        _ => expr.clone(),
    }
}
fn substitute_items(
    items: &[Expr],
    bindings: &BTreeMap<SymbolId, Expr>,
    depth: usize,
) -> Vec<Expr> {
    items
        .iter()
        .map(|item| substitute_expr(item, bindings, depth))
        .collect()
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
            super::solution::check_symbolic_identity(ctx.original_problem, ctx.active_domain, &var)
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
        Answer::Antiderivative { .. } | Answer::Diverges { .. } => {
            Some(VerifyFailure::NonZeroResidual)
        }
        Answer::Complex(_)
        | Answer::Series(_)
        | Answer::Eigen(_)
        | Answer::Conic(_)
        | Answer::FunctionAnalysis(_)
        | Answer::PeriodicSet { .. }
        | Answer::PeriodicIntervalSet { .. }
        | Answer::SolutionTuples { .. }
        | Answer::Ode(_) => Some(VerifyFailure::NonZeroResidual),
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
        return super::solution::check_symbolic_no_solution(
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
#[allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]
mod tests {
    use super::*;
    use crate::ast::{Answer, BaseSet, Confidence, Constraint, Guard};
    use std::collections::BTreeSet;

    use super::super::param_partition::{
        MAX_GUARDS_PER_BRANCH, MAX_PARTITION_STEPS, partition_complete,
    };

    fn branch(condition: Condition, domain: Domain) -> ConditionalBranch {
        ConditionalBranch::new(
            condition,
            Vec::new(),
            Answer::NoSolution {
                base_set: BaseSet::Real,
            },
            domain,
            Confidence::Proved,
        )
    }
    fn condition(guards: Vec<Guard>) -> Condition {
        Condition::from_guards(guards)
    }
    fn domain(constraints: Vec<Constraint>) -> Domain {
        let mut domain = Domain::real();
        for constraint in constraints {
            domain.insert(constraint);
        }
        domain
    }

    #[test]
    fn rejects_extra_conflicting_guard_on_same_expression() {
        let p = Expr::sym("p");
        let branches = vec![
            branch(
                condition(vec![Guard::zero(p.clone()), Guard::positive(p.clone())]),
                domain(vec![
                    Constraint::zero(p.clone()),
                    Constraint::positive(p.clone()),
                ]),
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
