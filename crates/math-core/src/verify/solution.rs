//! Whole-solution cross-step audit.
use super::eval;
use super::interval_scan;
use super::obligations::{VerificationContext, target_symbol, verify_step};
use super::rational_eval::{univariate, univariate_fraction};
use super::sym_surd::{self, Sign};
use super::{param_verify, sturm, system_verify};
use crate::ast::{
    AlternativeSolution, Answer, BaseSet, Domain, Expr, Obligation, RelOp, Report, Root, Solution,
    Step, StepReport, SymbolId, VerifyFailure,
};
use crate::canon::surd::QuadSurd;
use crate::num::{Int, Rat};
use std::collections::BTreeMap;
/// Independently verifies every step, chain and alternative of a solution.
#[must_use]
pub fn verify(solution: &Solution) -> Report {
    let target = solution
        .target_vars
        .first()
        .cloned()
        .or_else(|| infer_target(&solution.problem));
    let context = VerificationContext {
        original_problem: &solution.problem,
        target_var: target.as_ref(),
        target_vars: &solution.target_vars,
        active_domain: &solution.domain,
        answer: Some(&solution.answer),
    };
    let (mut step_reports, mut cross_step_failures) = verify_steps(&context, &solution.steps);
    let mut branch_reports = Vec::new();
    if let Some(failure) = check_answer(&solution.steps, &solution.answer) {
        cross_step_failures.push(failure);
    }
    if let Answer::Conditional { branches } = &solution.answer {
        let (reports, failures) = param_verify::verify_conditional(
            &solution.problem,
            &solution.target_vars,
            branches,
            &solution.domain,
        );
        branch_reports.extend(reports);
        cross_step_failures.extend(failures);
    }
    if matches!(solution.answer, Answer::SystemSolution { .. })
        && let Some(failure) = system_verify::check_system_answer(&context)
    {
        cross_step_failures.push(failure);
    }
    if let Some(failure) = validate_targets(&solution.target_vars, &solution.problem) {
        cross_step_failures.push(failure);
    }
    if let Some(failure) = implication_closure(&solution.problem, &solution.steps) {
        cross_step_failures.push(failure);
    }
    verify_alternatives(
        &solution.problem,
        target.as_ref(),
        &solution.alternatives,
        &mut step_reports,
        &mut cross_step_failures,
    );
    Report::with_branches(step_reports, branch_reports, cross_step_failures)
}
fn verify_alternatives(
    problem: &Expr,
    target: Option<&SymbolId>,
    alternatives: &[AlternativeSolution],
    step_reports: &mut Vec<StepReport>,
    failures: &mut Vec<VerifyFailure>,
) {
    for alternative in alternatives {
        let context = VerificationContext {
            original_problem: problem,
            target_var: target,
            target_vars: &alternative.target_vars,
            active_domain: &alternative.domain,
            answer: Some(&alternative.answer),
        };
        let (reports, step_failures) = verify_steps(&context, &alternative.steps);
        for report in &reports {
            if let Some(failure) = &report.failure {
                failures.push(failure.clone());
            }
        }
        step_reports.extend(reports);
        failures.extend(step_failures);
        if let Some(failure) = check_answer(&alternative.steps, &alternative.answer) {
            failures.push(failure);
        }
        if let Some(failure) = validate_targets(&alternative.target_vars, problem) {
            failures.push(failure);
        }
        if let Some(failure) = implication_closure(problem, &alternative.steps) {
            failures.push(failure);
        }
    }
}
fn verify_steps(
    ctx: &VerificationContext<'_>,
    steps: &[Step],
) -> (Vec<StepReport>, Vec<VerifyFailure>) {
    let mut reports = Vec::with_capacity(steps.len());
    for (index, step) in steps.iter().enumerate() {
        reports.push(verify_step(ctx, step, index));
    }
    let mut failures = Vec::new();
    for (index, pair) in steps.windows(2).enumerate() {
        if !eval::equivalent(&pair[0].after, &pair[1].before) {
            failures.push(VerifyFailure::StepChainBroken { index: index + 1 });
        }
    }
    (reports, failures)
}
fn check_answer(steps: &[Step], answer: &Answer) -> Option<VerifyFailure> {
    let Some(last) = steps.iter().rev().find(|step| {
        matches!(
            step.obligation,
            Obligation::ExprIdentity
                | Obligation::RootIsolation { .. }
                | Obligation::NoSolutionProof
                | Obligation::IdentityProof
                | Obligation::DomainFilter { .. }
                | Obligation::IntervalSignProof
                | Obligation::ParametricCaseSplit
                | Obligation::SystemSubstitution
        )
    }) else {
        return Some(VerifyFailure::NonZeroResidual);
    };
    match &last.obligation {
        Obligation::ExprIdentity => match answer {
            Answer::Expr(value) if eval::equivalent(value, &last.after) => None,
            _ => Some(VerifyFailure::NonZeroResidual),
        },
        Obligation::RootIsolation { .. } | Obligation::DomainFilter { .. } => match answer {
            Answer::RootSet { .. } => None,
            _ => Some(VerifyFailure::VietaMismatch),
        },
        Obligation::NoSolutionProof => match answer {
            Answer::NoSolution { .. } => None,
            _ => Some(VerifyFailure::NoSolutionUnproved),
        },
        Obligation::IdentityProof => match answer {
            Answer::Identity(_) => None,
            _ => Some(VerifyFailure::IdentityUnproved),
        },
        Obligation::IntervalSignProof => match answer {
            Answer::IntervalSet { .. } => None,
            _ => Some(VerifyFailure::IntervalSignMismatch),
        },
        Obligation::ParametricCaseSplit => match answer {
            Answer::Conditional { .. } => None,
            _ => Some(VerifyFailure::ParametricPartitionIncomplete),
        },
        Obligation::SystemSubstitution => match answer {
            Answer::SystemSolution { .. } => None,
            _ => Some(VerifyFailure::SystemRankMismatch),
        },
        _ => Some(VerifyFailure::NonZeroResidual),
    }
}
fn validate_targets(target_vars: &[crate::ast::SymbolId], problem: &Expr) -> Option<VerifyFailure> {
    let symbols = problem.free_symbols();
    for var in target_vars {
        if !symbols.contains(var) {
            return Some(VerifyFailure::InvalidRoot(Expr::Symbol(var.clone())));
        }
    }
    None
}
fn implication_closure(problem: &Expr, steps: &[Step]) -> Option<VerifyFailure> {
    let inequality = matches!(problem, Expr::Rel(op, _, _) if *op != crate::ast::RelOp::Eq);
    for (index, step) in steps.iter().enumerate() {
        if step.obligation != Obligation::ImplicationStep {
            continue;
        }
        let closed = steps[index + 1..]
            .iter()
            .any(|later| match &later.obligation {
                Obligation::NoSolutionProof => true,
                Obligation::DomainFilter { .. } => !inequality,
                Obligation::IntervalSignProof => inequality,
                _ => false,
            });
        if !closed {
            return Some(VerifyFailure::UnfilteredImplication);
        }
    }
    None
}
pub(crate) fn difference_expr(left: &Expr, right: &Expr) -> Expr {
    Expr::add(vec![
        left.clone(),
        Expr::mul(vec![Expr::int(-1), right.clone()]),
    ])
}
pub(crate) fn vieta_totals(roots: &[Root]) -> Option<(QuadSurd, QuadSurd)> {
    let mut sum = eval::zero_surd();
    let mut product = eval::one_surd();
    for root in roots {
        let value = eval::constant_value(&root.expr)?;
        let multiplicity = u32::from(root.multiplicity);
        let scale = QuadSurd::from_rat(&Rat::from_int(Int::from_u64(u64::from(multiplicity))));
        let term = value.checked_mul(&scale).ok()?;
        sum = sum.checked_add(&term).ok()?;
        product = product
            .checked_mul(&value.checked_pow(multiplicity).ok()?)
            .ok()?;
    }
    Some((sum, product))
}
pub(crate) fn check_no_solution(ctx: &VerificationContext<'_>) -> Option<VerifyFailure> {
    if matches!(ctx.original_problem, Expr::System(_)) {
        return system_verify::check_system_no_solution(ctx);
    }
    let residual = eval::equation_residual(ctx.original_problem).ok().flatten();
    if let Some(value) = residual.as_ref().and_then(eval::constant_of) {
        return if value.is_zero() {
            Some(VerifyFailure::NoSolutionUnproved)
        } else {
            None
        };
    }
    if let Some(Answer::NoSolution { base_set }) = ctx.answer
        && *base_set != ctx.active_domain.base_set
    {
        return Some(VerifyFailure::NoSolutionUnproved);
    }
    if ctx.active_domain.base_set != BaseSet::Real {
        return Some(VerifyFailure::NoSolutionUnproved);
    }
    if interval_scan::proves_empty_solution_set(ctx) {
        return None;
    }
    if inequality_empty(ctx) {
        return None;
    }
    if empty_numerator(ctx) {
        return None;
    }
    if let Some(var) = target_symbol(ctx, ctx.original_problem)
        && check_symbolic_no_solution(ctx.original_problem, ctx.active_domain, &var).is_none()
    {
        return None;
    }
    let Some(poly) = residual else {
        return Some(VerifyFailure::NoSolutionUnproved);
    };
    let Some(var) = target_symbol(ctx, ctx.original_problem) else {
        return Some(VerifyFailure::NoSolutionUnproved);
    };
    if negative_quadratic_discriminant(&poly, &var) {
        None
    } else {
        Some(VerifyFailure::NoSolutionUnproved)
    }
}
/// True when an inequality is false on every cell and boundary point.
fn inequality_empty(ctx: &VerificationContext<'_>) -> bool {
    let Some((op, left, right)) = interval_scan::rel_parts(ctx.original_problem) else {
        return false;
    };
    if op == RelOp::Eq {
        return false;
    }
    let Some(var) = target_symbol(ctx, ctx.original_problem) else {
        return false;
    };
    let Some((numer, denom)) = univariate_fraction(left, right, &var) else {
        return false;
    };
    let (Some(numer_roots), Some(denom_roots)) = (real_roots(&numer), real_roots(&denom)) else {
        return false;
    };
    let mut critical = numer_roots;
    critical.extend(denom_roots);
    let Some(critical) = interval_scan::sorted_critical(critical) else {
        return false;
    };
    let Some(samples) = interval_scan::cell_samples(&critical) else {
        return false;
    };
    !samples.iter().chain(critical.iter()).any(|point| {
        interval_scan::in_domain(ctx, &var, point)
            && interval_scan::holds_at(ctx.original_problem, &var, point, op)
    })
}

fn real_roots(poly: &crate::poly::unipoly::UniPoly) -> Option<Vec<QuadSurd>> {
    interval_scan::roots_of(poly).or_else(|| {
        sturm::real_root_count(poly)
            .ok()
            .filter(|count| *count == 0)
            .map(|_| Vec::new())
    })
}

/// True when the equation's cleared numerator has no real root.
fn empty_numerator(ctx: &VerificationContext<'_>) -> bool {
    let Expr::Rel(RelOp::Eq, left, right) = ctx.original_problem else {
        return false;
    };
    let Some(var) = target_symbol(ctx, ctx.original_problem) else {
        return false;
    };
    let Some((numer, _)) = univariate_fraction(left, right, &var) else {
        return false;
    };
    if numer.is_zero() {
        return false;
    }
    sturm::real_root_count(&numer).is_ok_and(|count| count == 0)
}

/// True when the univariate polynomial has degree two and a negative discriminant.
fn negative_quadratic_discriminant(poly: &eval::Polynomial, var: &SymbolId) -> bool {
    let Some(coefficients) = univariate(poly, var) else {
        return false;
    };
    if coefficients.keys().any(|degree| *degree > 2) {
        return false;
    }
    let Some(a) = rational(&coefficient(&coefficients, 2)) else {
        return false;
    };
    if a.is_zero() {
        return false;
    }
    let Some(b) = rational(&coefficient(&coefficients, 1)) else {
        return false;
    };
    let Some(c) = rational(&coefficient(&coefficients, 0)) else {
        return false;
    };
    let (Some(b_squared), Some(product)) = (b.checked_mul(&b).ok(), a.checked_mul(&c).ok()) else {
        return false;
    };
    let Some(four_ac) = Rat::from_i64(4).checked_mul(&product).ok() else {
        return false;
    };
    b_squared
        .checked_sub(&four_ac)
        .is_ok_and(|discriminant| discriminant.is_negative())
}
pub(crate) fn check_identity(ctx: &VerificationContext<'_>) -> Option<VerifyFailure> {
    let Expr::Rel(RelOp::Eq, left, right) = ctx.original_problem else {
        return Some(VerifyFailure::IdentityUnproved);
    };
    if eval::eval_diff_is_zero(left, right) {
        return None;
    }
    let Some(var) = target_symbol(ctx, ctx.original_problem) else {
        return Some(VerifyFailure::IdentityUnproved);
    };
    check_symbolic_identity(ctx.original_problem, ctx.active_domain, &var)
}
/// Symbolic identity check reducing every coefficient modulo `Zero` guards.
pub(crate) fn check_symbolic_identity(
    problem: &Expr,
    domain: &Domain,
    var: &SymbolId,
) -> Option<VerifyFailure> {
    let Some(coeffs) = sym_surd::equation_coeffs(problem, var) else {
        return Some(VerifyFailure::IdentityUnproved);
    };
    let zeros = sym_surd::zero_constraints(domain);
    let ok = coeffs
        .values()
        .all(|poly| poly.is_zero() || zeros.iter().any(|zero| sym_surd::divisible(poly, zero)));
    if ok {
        None
    } else {
        Some(VerifyFailure::IdentityUnproved)
    }
}
/// Symbolic no-solution check for degree-`<= 2` equations.
pub(crate) fn check_symbolic_no_solution(
    problem: &Expr,
    domain: &Domain,
    var: &SymbolId,
) -> Option<VerifyFailure> {
    let Some(coeffs) = sym_surd::equation_coeffs(problem, var) else {
        return Some(VerifyFailure::NoSolutionUnproved);
    };
    match *coeffs.keys().next_back().unwrap_or(&0) {
        0 => match sym_surd::sign_of(domain, &sym_surd::coeff(&coeffs, 0)) {
            Some(Sign::Zero) | None => Some(VerifyFailure::NoSolutionUnproved),
            Some(_) => None,
        },
        2 => {
            let Ok(disc) = sym_surd::discriminant(
                &sym_surd::coeff(&coeffs, 2),
                &sym_surd::coeff(&coeffs, 1),
                &sym_surd::coeff(&coeffs, 0),
            ) else {
                return Some(VerifyFailure::NoSolutionUnproved);
            };
            (sym_surd::sign_of(domain, &disc) == Some(Sign::Negative))
                .then_some(())
                .map_or(Some(VerifyFailure::NoSolutionUnproved), |()| None)
        }
        _ => Some(VerifyFailure::NoSolutionUnproved),
    }
}
pub(crate) fn coefficient(coefficients: &BTreeMap<u32, QuadSurd>, degree: u32) -> QuadSurd {
    coefficients
        .get(&degree)
        .cloned()
        .unwrap_or_else(eval::zero_surd)
}
fn rational(value: &QuadSurd) -> Option<Rat> {
    if value.b().is_zero() {
        Some(value.a().clone())
    } else {
        None
    }
}
fn infer_target(problem: &Expr) -> Option<crate::ast::SymbolId> {
    let symbols = problem.free_symbols();
    if symbols.len() == 1 {
        symbols.into_iter().next()
    } else {
        None
    }
}
pub(crate) fn root_from_after(step: &Step, var: &SymbolId) -> Vec<Root> {
    if let Expr::Rel(RelOp::Eq, left, right) = &step.after {
        if matches!(left.as_ref(), Expr::Symbol(name) if name == var) {
            return vec![Root {
                expr: right.as_ref().clone(),
                multiplicity: 1,
            }];
        }
        if matches!(right.as_ref(), Expr::Symbol(name) if name == var) {
            return vec![Root {
                expr: left.as_ref().clone(),
                multiplicity: 1,
            }];
        }
    }
    Vec::new()
}
