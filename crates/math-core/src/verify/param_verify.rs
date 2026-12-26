//! Independent verification of parametric case splits.

use std::collections::BTreeMap;

use crate::ast::{
    Answer, BranchReport, Condition, ConditionalBranch, Domain, Expr, Obligation, RelOp, SymbolId,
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
    if let Err(failure) = check_partition(problem, branches, active) {
        return (Vec::new(), vec![failure]);
    }
    let mut reports = Vec::with_capacity(branches.len());
    let mut failures = Vec::new();
    for (index, branch) in branches.iter().enumerate() {
        let report = verify_branch(problem, target_vars, branch, index, active);
        if !report.passed() {
            failures.push(VerifyFailure::ParametricBranchInvalid {
                branch_index: index,
            });
        }
        reports.push(report);
    }
    (reports, failures)
}
#[path = "param_inequality_system.rs"]
mod inequality_system;
fn constrains_unknown(
    problem: &Expr,
    branch: &ConditionalBranch,
    target_vars: &[SymbolId],
) -> bool {
    matches!(problem, Expr::System(_))
        && branch
            .condition
            .guards()
            .iter()
            .flat_map(|g| g.lhs().free_symbols())
            .any(|v| target_vars.contains(&v))
}
fn verify_branch(
    problem: &Expr,
    target_vars: &[SymbolId],
    branch: &ConditionalBranch,
    index: usize,
    active: &Domain,
) -> BranchReport {
    let substituted = substitute_params(problem, &branch.condition);
    let domain = branch_domain(problem, &substituted, active.base_set, &branch.condition);
    if constrains_unknown(problem, branch, target_vars)
        || branch.domain.base_set != active.base_set
        || has_contradictory_guards(&domain)
    {
        return BranchReport::new(
            index,
            Vec::new(),
            vec![VerifyFailure::ParametricBranchInvalid {
                branch_index: index,
            }],
        );
    }
    let ctx = VerificationContext::new(
        &substituted,
        target_vars.first(),
        target_vars,
        &domain,
        Some(&branch.answer),
    );
    if super::ineq_sys_verify::is_system(problem) {
        return inequality_system::verify(&ctx, branch, index);
    }
    let mut step_reports = Vec::with_capacity(branch.steps.len());
    for (step_index, step) in branch.steps.iter().enumerate() {
        step_reports.push(verify_step(&ctx, step, step_index));
    }
    let mut failures = Vec::new();
    let chain_ok = |a: &Expr, b: &Expr| {
        if domain.base_set == crate::ast::BaseSet::Complex {
            super::eval::eval_diff_is_zero_in(a, b, domain.base_set)
        } else {
            chain_equiv(a, b)
        }
    };
    for (position, pair) in branch.steps.windows(2).enumerate() {
        if !chain_ok(&pair[0].after, &pair[1].before) {
            failures.push(VerifyFailure::StepChainBroken {
                index: position + 1,
            });
        }
    }
    if let Some(first) = branch.steps.first()
        && !chain_ok(&first.before, &substituted)
    {
        failures.push(VerifyFailure::StepChainBroken { index: 0 });
    }
    if let Some(failure) = check_branch_answer(&ctx, branch) {
        failures.push(failure);
    }
    if let Some(failure) = super::solution::implication_closure(&substituted, &branch.steps) {
        failures.push(failure);
    }
    BranchReport::new(index, step_reports, failures)
}
fn branch_domain(
    problem: &Expr,
    substituted: &Expr,
    base_set: crate::ast::BaseSet,
    condition: &Condition,
) -> Domain {
    let mut domain = super::param_partition::problem_intrinsic_domain(problem, base_set);
    for constraint in
        super::param_partition::problem_intrinsic_domain(substituted, base_set).constraints
    {
        domain.insert(constraint);
    }
    for guard in condition.guards() {
        if let Some(constraint) = guard_constraint(guard) {
            domain.insert(constraint);
        }
    }
    domain
}

fn has_false_constant_guard(domain: &Domain, zeros: &[crate::poly::multivar::MultiPoly]) -> bool {
    use crate::ast::Constraint as C;
    if zeros
        .iter()
        .any(|z| z.as_constant().is_some_and(|c| !c.is_zero()))
    {
        return true;
    }
    domain.constraints.iter().any(|c| match c {
        C::NonZero(e) => sym_surd::poly_of(e).is_some_and(|p| p.is_zero()),
        C::Positive(e) => {
            sym_surd::poly_of(e).is_some_and(|p| p.as_constant().is_some_and(|v| !v.is_positive()))
        }
        C::Negative(e) => {
            sym_surd::poly_of(e).is_some_and(|p| p.as_constant().is_some_and(|v| !v.is_negative()))
        }
        C::NonNegative(e) => {
            sym_surd::poly_of(e).is_some_and(|p| p.as_constant().is_some_and(|v| v.is_negative()))
        }
        _ => false,
    })
}

fn has_contradictory_guards(domain: &Domain) -> bool {
    use crate::ast::Constraint as C;
    let zeros = sym_surd::zero_constraints(domain);
    if has_false_constant_guard(domain, &zeros) {
        return true;
    }
    if !zeros.is_empty()
        && domain
            .constraints
            .iter()
            .any(|constraint| match constraint {
                C::NonZero(expr) | C::Positive(expr) | C::Negative(expr) => sym_surd::poly_of(expr)
                    .is_some_and(|poly| {
                        zeros
                            .iter()
                            .any(|z| z == &poly || sym_surd::divisible(&poly, z))
                    }),
                _ => false,
            })
    {
        return true;
    }
    let positives: Vec<_> = domain
        .constraints
        .iter()
        .filter_map(|c| match c {
            C::Positive(e) => sym_surd::poly_of(e),
            _ => None,
        })
        .collect();
    let nonnegs: Vec<_> = domain
        .constraints
        .iter()
        .filter_map(|c| match c {
            C::NonNegative(e) => sym_surd::poly_of(e),
            _ => None,
        })
        .collect();
    let negatives: Vec<_> = domain
        .constraints
        .iter()
        .filter_map(|c| match c {
            C::Negative(e) => sym_surd::poly_of(e),
            _ => None,
        })
        .collect();
    let opposite = |a: &crate::poly::multivar::MultiPoly, b: &crate::poly::multivar::MultiPoly| {
        a.checked_add(b).is_ok_and(|sum| sum.is_zero())
    };
    positives.iter().any(|p| {
        negatives.iter().any(|n| n == p)
            || positives.iter().any(|q| opposite(p, q))
            || nonnegs.iter().any(|nn| opposite(p, nn))
    }) || negatives
        .iter()
        .any(|n| nonnegs.iter().any(|nn| nn == n) || negatives.iter().any(|m| opposite(n, m)))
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
        Expr::Matrix(rows) => Expr::matrix(
            rows.iter()
                .map(|row| substitute_items(row, bindings, next))
                .collect(),
        ),
        Expr::Det(inner) => Expr::det(substitute_expr(inner, bindings, next)),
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
fn check_branch_answer(
    ctx: &VerificationContext<'_>,
    branch: &ConditionalBranch,
) -> Option<VerifyFailure> {
    if let Some(res) = super::param_v43_rad_abs_verify::check_branch_answer(ctx, branch) {
        return res;
    }
    match ctx.answer? {
        Answer::RootSet { roots, .. } => {
            let Some(var) = target_symbol(ctx, ctx.original_problem) else {
                return Some(VerifyFailure::NonZeroResidual);
            };
            match sym_surd::check_roots(ctx.original_problem, ctx.active_domain, &var, roots) {
                Some(VerifyFailure::NonZeroResidual) if radical_root_step(branch) => None,
                other => other,
            }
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
        Answer::Expr(_) => match branch.steps.last() {
            Some(last) if matches!(last.obligation, Obligation::MatrixCheck { .. }) => {
                let Obligation::MatrixCheck { kind } = last.obligation else {
                    return Some(VerifyFailure::NonZeroResidual);
                };
                super::matrix_verify::check_matrix_answer(
                    kind,
                    ctx.answer?,
                    &last.after,
                    ctx.active_domain.base_set,
                )
            }
            _ => Some(VerifyFailure::NonZeroResidual),
        },
        Answer::Conditional { .. } => Some(VerifyFailure::NonZeroResidual),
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
/// A branch whose last step passed `RootIsolation` already certifies its roots.
fn radical_root_step(branch: &ConditionalBranch) -> bool {
    branch
        .steps
        .last()
        .is_some_and(|step| matches!(step.obligation, Obligation::RootIsolation { .. }))
}
fn check_no_solution(ctx: &VerificationContext<'_>) -> Option<VerifyFailure> {
    let claimed = match ctx.answer {
        Some(Answer::NoSolution { base_set }) => Some(*base_set),
        _ => None,
    };
    if !super::tcb_gates::no_solution_base_set_allowed(ctx.active_domain.base_set, claimed) {
        return Some(VerifyFailure::NoSolutionUnproved);
    }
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
            check_partition(&Expr::int(0), &branches, &Domain::real()),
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
            check_partition(&Expr::int(0), &branches, &Domain::real()),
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
