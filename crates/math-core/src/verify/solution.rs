//! Whole-solution cross-step audit.

use std::collections::BTreeMap;

use crate::ast::{
    Answer, BaseSet, Expr, Obligation, Report, Root, Solution, Step, StepReport, VerifyFailure,
};
use crate::canon::surd::QuadSurd;
use crate::num::{Int, Rat};

use super::eval;
use super::obligations::{VerificationContext, target_symbol, univariate, verify_step};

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
    if let Some(failure) = check_answer(&solution.steps, &solution.answer) {
        cross_step_failures.push(failure);
    }
    for alternative in &solution.alternatives {
        let alternative_context = VerificationContext {
            original_problem: &solution.problem,
            target_var: target.as_ref(),
            target_vars: &alternative.target_vars,
            active_domain: &alternative.domain,
            answer: Some(&alternative.answer),
        };
        let (reports, failures) = verify_steps(&alternative_context, &alternative.steps);
        for report in &reports {
            if let Some(failure) = &report.failure {
                cross_step_failures.push(failure.clone());
            }
        }
        step_reports.extend(reports);
        cross_step_failures.extend(failures);
        if let Some(failure) = check_answer(&alternative.steps, &alternative.answer) {
            cross_step_failures.push(failure);
        }
    }
    Report::new(step_reports, cross_step_failures)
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
        )
    }) else {
        return Some(VerifyFailure::NonZeroResidual);
    };
    match &last.obligation {
        Obligation::ExprIdentity => match answer {
            Answer::Expr(value) if eval::equivalent(value, &last.after) => None,
            _ => Some(VerifyFailure::NonZeroResidual),
        },
        Obligation::RootIsolation { .. } => match answer {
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
        _ => Some(VerifyFailure::NonZeroResidual),
    }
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
    let Some(poly) = eval::equation_residual(ctx.original_problem).ok().flatten() else {
        return Some(VerifyFailure::NoSolutionUnproved);
    };
    if let Some(value) = eval::constant_of(&poly) {
        return if value.is_zero() {
            Some(VerifyFailure::NoSolutionUnproved)
        } else {
            None
        };
    }
    if ctx.active_domain.base_set != BaseSet::Real {
        return Some(VerifyFailure::NoSolutionUnproved);
    }
    let Some(var) = target_symbol(ctx, ctx.original_problem) else {
        return Some(VerifyFailure::NoSolutionUnproved);
    };
    let Some(coefficients) = univariate(&poly, &var) else {
        return Some(VerifyFailure::NoSolutionUnproved);
    };
    if coefficients.keys().any(|degree| *degree > 2) {
        return Some(VerifyFailure::NoSolutionUnproved);
    }
    let Some(a) = rational(&coefficient(&coefficients, 2)) else {
        return Some(VerifyFailure::NoSolutionUnproved);
    };
    if a.is_zero() {
        return Some(VerifyFailure::NoSolutionUnproved);
    }
    let Some(b) = rational(&coefficient(&coefficients, 1)) else {
        return Some(VerifyFailure::NoSolutionUnproved);
    };
    let Some(c) = rational(&coefficient(&coefficients, 0)) else {
        return Some(VerifyFailure::NoSolutionUnproved);
    };
    let Some(b_squared) = b.checked_mul(&b).ok() else {
        return Some(VerifyFailure::NoSolutionUnproved);
    };
    let Some(product) = a.checked_mul(&c).ok() else {
        return Some(VerifyFailure::NoSolutionUnproved);
    };
    let Some(four_ac) = Rat::from_i64(4).checked_mul(&product).ok() else {
        return Some(VerifyFailure::NoSolutionUnproved);
    };
    let Some(discriminant) = b_squared.checked_sub(&four_ac).ok() else {
        return Some(VerifyFailure::NoSolutionUnproved);
    };
    if discriminant.is_negative() {
        None
    } else {
        Some(VerifyFailure::NoSolutionUnproved)
    }
}

pub(crate) fn check_identity(ctx: &VerificationContext<'_>) -> Option<VerifyFailure> {
    match eval::equation_residual(ctx.original_problem) {
        Ok(Some(poly)) if poly.is_empty() => None,
        _ => Some(VerifyFailure::IdentityUnproved),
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
