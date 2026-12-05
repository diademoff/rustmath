//! Whole-solution cross-step audit.
use std::cmp::Ordering;

use super::calc_support::IntegralParts;
use super::calc_verify::primitive;
use super::obligations::{VerificationContext, target_symbol, verify_step};
use super::{domain_check, eval, interval_roots, sturm, trig_equiv};
use super::{param_verify, system_verify};
use crate::ast::{
    AlternativeSolution, Answer, Confidence, Expr, Obligation, RelOp, Report, Root,
    SeriesCheckKind, Solution, Step, StepReport, SymbolId, VerifyFailure,
};
use crate::canon::surd::QuadSurd;
use crate::num::{Int, Rat};
use crate::poly::unipoly::UniPoly;
use std::collections::BTreeMap;
/// Independently verifies every step, chain and alternative of a solution.
#[must_use]
pub fn verify(solution: &Solution) -> Report {
    let target = solution.target_vars.first().cloned().or_else(|| {
        let mut symbols = solution.problem.free_symbols();
        (symbols.len() == 1).then(|| symbols.pop_first()).flatten()
    });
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
    let primary_has_numeric = step_reports
        .iter()
        .any(|r| r.confidence == Some(Confidence::Numeric));
    if solution.confidence == Confidence::Proved && primary_has_numeric {
        cross_step_failures.push(VerifyFailure::FalseProvedDowngrade);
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
        let alt_has_numeric = reports
            .iter()
            .any(|r| r.confidence == Some(Confidence::Numeric));
        if alternative.confidence == Confidence::Proved && alt_has_numeric {
            failures.push(VerifyFailure::FalseProvedDowngrade);
        }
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
    let Some(last) = steps.iter().rev().find(|step| is_answer_step(step)) else {
        return Some(VerifyFailure::NonZeroResidual);
    };
    match &last.obligation {
        Obligation::ComplexIdentity { .. }
        | Obligation::CombinatoricsCheck
        | Obligation::MatrixCheck { .. } => {
            super::matrix_verify::check_m4_answer(&last.obligation, answer, &last.after)
        }
        Obligation::SeriesCheck { kind } => check_series_answer(kind, answer, &last.after),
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
        Obligation::OdeCheck { .. } => match answer {
            Answer::Ode(_) => None,
            _ => Some(VerifyFailure::OdeMismatch),
        },
        Obligation::ConicCheck => match answer {
            Answer::Conic(_) => None,
            _ => Some(VerifyFailure::ConicMismatch),
        },
        Obligation::FunctionAnalysisCheck => match answer {
            Answer::FunctionAnalysis(_) => None,
            _ => Some(VerifyFailure::FunctionAnalysisMismatch),
        },
        Obligation::DerivativeCheck
        | Obligation::AntiderivativeCheck
        | Obligation::LimitCheck
        | Obligation::DefiniteIntegralCheck
        | Obligation::AreaCheck => calc_answer(&last.obligation, answer, &last.after),
        _ => Some(VerifyFailure::NonZeroResidual),
    }
}
fn check_series_answer(k: &SeriesCheckKind, ans: &Answer, after: &Expr) -> Option<VerifyFailure> {
    use SeriesCheckKind::*;
    let ok = match k {
        FiniteDirect | Telescoping | GeometricSum => {
            matches!(ans, Answer::Expr(value) if eval::equivalent(value, after))
        }
        ConvergenceTest | PowerRadiusAndInterval => matches!(ans, Answer::Series(_)),
    };
    (!ok).then_some(VerifyFailure::SeriesMismatch)
}
#[rustfmt::skip]
fn is_answer_step(step: &Step) -> bool {
    matches!(step.obligation, Obligation::ExprIdentity | Obligation::RootIsolation { .. } | Obligation::ComplexIdentity { .. } | Obligation::CombinatoricsCheck | Obligation::MatrixCheck { .. } | Obligation::SeriesCheck { .. } | Obligation::NoSolutionProof | Obligation::IdentityProof | Obligation::DomainFilter { .. } | Obligation::IntervalSignProof | Obligation::ParametricCaseSplit | Obligation::SystemSubstitution | Obligation::OdeCheck { .. } | Obligation::ConicCheck | Obligation::FunctionAnalysisCheck | Obligation::DerivativeCheck | Obligation::AntiderivativeCheck | Obligation::LimitCheck | Obligation::DefiniteIntegralCheck | Obligation::AreaCheck)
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
pub(crate) use super::solution_sym::{
    check_no_solution, check_symbolic_identity, check_symbolic_no_solution,
};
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
pub(crate) fn coefficient(coefficients: &BTreeMap<u32, QuadSurd>, degree: u32) -> QuadSurd {
    coefficients
        .get(&degree)
        .cloned()
        .unwrap_or_else(eval::zero_surd)
}
pub(crate) fn root_from_after(step: &Step, var: &SymbolId) -> Vec<Root> {
    let Expr::Rel(RelOp::Eq, left, right) = &step.after else {
        return Vec::new();
    };
    let expr = if matches!(left.as_ref(), Expr::Symbol(name) if name == var) {
        right.as_ref()
    } else if matches!(right.as_ref(), Expr::Symbol(name) if name == var) {
        left.as_ref()
    } else {
        return Vec::new();
    };
    vec![Root {
        expr: expr.clone(),
        multiplicity: 1,
    }]
}
fn calc_answer(obligation: &Obligation, answer: &Answer, after: &Expr) -> Option<VerifyFailure> {
    match (obligation, answer) {
        (
            Obligation::AntiderivativeCheck,
            Answer::Antiderivative {
                expr,
                var,
                constant,
            },
        ) if constant != var
            && !expr.free_symbols().contains(constant)
            && trig_equiv::equivalent(expr, after) =>
        {
            None
        }
        (_, Answer::Expr(value)) if trig_equiv::equivalent(value, after) => None,
        (Obligation::LimitCheck | Obligation::DefiniteIntegralCheck, Answer::Diverges { .. }) => {
            None
        }
        (Obligation::AntiderivativeCheck, _) => Some(VerifyFailure::AntiderivativeMismatch),
        (Obligation::DerivativeCheck, _) => Some(VerifyFailure::DerivativeMismatch),
        (Obligation::LimitCheck, _) => Some(VerifyFailure::LimitMismatch),
        (Obligation::DefiniteIntegralCheck, _) => Some(VerifyFailure::DefiniteIntegralMismatch),
        _ => Some(VerifyFailure::AreaPartitionIncomplete),
    }
}
pub(crate) fn exact_area(parts: &IntegralParts, claimed: &Expr, step: &Step) -> Option<bool> {
    let (f, Confidence::Proved) = primitive(parts, step)? else {
        return None;
    };
    let poly = UniPoly::from_expr(&parts.body, &parts.var).ok().flatten()?;
    let (mut start, mut end) = (quad_bound(&parts.lower)?, quad_bound(&parts.upper)?);
    if start.cmp_real(&end).ok()? == Ordering::Greater {
        std::mem::swap(&mut start, &mut end);
    }
    let mut all_roots = interval_roots::roots_of(&poly)?;
    all_roots.sort_by(|l, r| l.cmp_real(r).unwrap_or(Ordering::Equal));
    all_roots.dedup_by(|l, r| l.cmp_real(r).ok() == Some(Ordering::Equal));
    if sturm::real_root_count(&poly).ok()? != all_roots.len() {
        return None;
    }
    let mut points = vec![start.clone()];
    points.extend(all_roots.into_iter().filter(|r| inside(r, &start, &end)));
    points.push(end);
    let mut total = QuadSurd::from_rat(&Rat::zero());
    for pair in points.windows(2) {
        total = total
            .checked_add(&area_piece(&f, &parts.var, &pair[0], &pair[1])?)
            .ok()?;
    }
    Some(eval::eval_diff_is_zero(&total.to_expr(), claimed))
}
fn inside(value: &QuadSurd, start: &QuadSurd, end: &QuadSurd) -> bool {
    value.cmp_real(start).ok() == Some(Ordering::Greater)
        && value.cmp_real(end).ok() == Some(Ordering::Less)
}
fn quad_bound(expr: &Expr) -> Option<QuadSurd> {
    QuadSurd::try_from_expr(expr).ok().flatten()
}
fn area_piece(f: &Expr, var: &SymbolId, start: &QuadSurd, end: &QuadSurd) -> Option<QuadSurd> {
    let piece = primitive_at(f, var, end)?
        .checked_sub(&primitive_at(f, var, start)?)
        .ok()?;
    if piece.sign_real().ok() != Some(Ordering::Less) {
        return Some(piece);
    }
    piece
        .checked_mul(&QuadSurd::from_rat(&Rat::from_i64(-1)))
        .ok()
}
fn primitive_at(f: &Expr, var: &SymbolId, point: &QuadSurd) -> Option<QuadSurd> {
    eval::constant_value(&domain_check::substitute_expr(f, var, &point.to_expr()))
}
