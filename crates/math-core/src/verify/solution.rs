//! Whole-solution cross-step audit.
use super::chain_equiv::chain_equiv;
use super::obligations::{VerificationContext, target_symbol, verify_step_full};
use super::solution_area::calc_answer;
pub(crate) use super::solution_area::exact_area;
use super::{eval, param_verify, solution_alt, system_verify};
use crate::ast::{
    Answer, BranchReport, Confidence, Expr, MethodId, Obligation, RelOp, Report, Root,
    SeriesCheckKind, Solution, Step, StepReport, SymbolId, VerifyFailure,
};
use crate::canon::surd::QuadSurd;
use crate::num::{Int, Rat};
use std::collections::BTreeMap;
/// Independently verifies every step, chain and alternative of a solution.
#[must_use]
pub fn verify(solution: &Solution) -> Report {
    let target = solution.target_vars.first().cloned().or_else(|| {
        let mut symbols = solution.problem.free_symbols();
        (symbols.len() == 1).then(|| symbols.pop_first()).flatten()
    });
    let context = VerificationContext {
        anchor_first_step: is_anchored_method(solution.method),
        ..VerificationContext::new(
            &solution.problem,
            target.as_ref(),
            &solution.target_vars,
            &solution.domain,
            Some(&solution.answer),
        )
    };
    let (step_reports, mut cross_step_failures) = verify_steps(&context, &solution.steps);
    let mut branch_reports = Vec::new();
    let extra = [
        check_answer(&solution.steps, &solution.answer),
        super::ode_step_linear::missing_singular_failure(solution),
    ];
    cross_step_failures.extend(extra.into_iter().flatten());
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
    if solution.confidence == Confidence::Proved && has_numeric(&step_reports, &branch_reports) {
        cross_step_failures.push(VerifyFailure::FalseProvedDowngrade);
    }
    let alternative_reports = solution_alt::verify_alternatives(
        &solution.problem,
        target.as_ref(),
        &solution.alternatives,
    );
    Report::with_all(
        step_reports,
        branch_reports,
        alternative_reports,
        cross_step_failures,
    )
}
fn has_numeric(step_reports: &[StepReport], branch_reports: &[BranchReport]) -> bool {
    step_reports
        .iter()
        .any(|report| report.effective_confidence() == Some(Confidence::Numeric))
        || branch_reports
            .iter()
            .flat_map(|branch| branch.step_reports.iter())
            .any(|report| report.effective_confidence() == Some(Confidence::Numeric))
}
pub(crate) fn is_anchored_method(method: MethodId) -> bool {
    method.is_integral()
        || matches!(
            method,
            MethodId::ArithmeticStandard
                | MethodId::LinearStandard
                | MethodId::QuadraticFormula
                | MethodId::QuadraticFactoring
                | MethodId::QuadraticVieta
                | MethodId::QuadraticCompletingSquare
                | MethodId::HigherPolyRationalRoots
                | MethodId::RationalEqStandard
                | MethodId::RadicalEqIsolateSquare
                | MethodId::ExponentialEqStandard
                | MethodId::LogarithmicEqStandard
                | MethodId::AbsoluteEqSplit
                | MethodId::ParametricStandard
                | MethodId::InequalityLinear
                | MethodId::InequalitySignChart
                | MethodId::InequalityParametric
                | MethodId::SystemParametric
                | MethodId::SystemGaussian
                | MethodId::SystemSubstitution
                | MethodId::SystemElimination
                | MethodId::SystemCramer
                | MethodId::SystemMatrixInverse
                | MethodId::TrigStandard
                | MethodId::DerivStandard
                | MethodId::DerivHigherOrder
                | MethodId::LimitDirect
                | MethodId::LimitAlgebraic
                | MethodId::LimitLHopital
                | MethodId::LimitTaylor
        )
}
pub(crate) fn verify_steps(
    ctx: &VerificationContext<'_>,
    steps: &[Step],
) -> (Vec<StepReport>, Vec<VerifyFailure>) {
    let mut reports = Vec::with_capacity(steps.len());
    let mut prior_bindings = ctx.prior_bindings.clone();
    let mut failures = Vec::new();
    for (index, step) in steps.iter().enumerate() {
        let step_ctx = VerificationContext {
            original_problem: ctx.original_problem,
            target_var: ctx.target_var,
            target_vars: ctx.target_vars,
            active_domain: ctx.active_domain,
            answer: ctx.answer,
            anchor_first_step: ctx.anchor_first_step,
            prior_bindings: prior_bindings.clone(),
        };
        let (report, produced) = verify_step_full(&step_ctx, step, index, 0);
        if report.passed() {
            for (sym, value) in produced {
                prior_bindings.entry(sym).or_insert(value);
            }
        }
        reports.push(report);
    }
    for (index, pair) in steps.windows(2).enumerate() {
        if !chain_equiv(&pair[0].after, &pair[1].before) {
            failures.push(VerifyFailure::StepChainBroken { index: index + 1 });
        }
    }
    if ctx.anchor_first_step
        && let Some(first) = steps.first()
        && !chain_equiv(&first.before, ctx.original_problem)
    {
        failures.push(VerifyFailure::StepChainBroken { index: 0 });
    }
    (reports, failures)
}
pub(crate) fn check_answer(steps: &[Step], answer: &Answer) -> Option<VerifyFailure> {
    let Some(last) = steps.last().filter(|step| is_answer_step(step)) else {
        return Some(VerifyFailure::NonZeroResidual);
    };
    match &last.obligation {
        Obligation::ComplexIdentity { .. }
        | Obligation::CombinatoricsCheck
        | Obligation::MatrixCheck { .. } => {
            super::matrix_verify::check_m4_answer(&last.obligation, answer, &last.after)
        }
        Obligation::SeriesCheck { kind } => check_series_answer(kind, answer, &last.after),
        Obligation::ExprIdentity | Obligation::TrigIdentity => match answer {
            Answer::Expr(value)
                if eval::equivalent(value, &last.after)
                    || super::trig_equiv::equivalent(value, &last.after) =>
            {
                None
            }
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
        _ if is_calc_answer(&last.obligation) => calc_answer(&last.obligation, answer, &last.after),
        _ => Some(VerifyFailure::NonZeroResidual),
    }
}
fn is_calc_answer(obligation: &Obligation) -> bool {
    matches!(
        obligation,
        Obligation::DerivativeCheck
            | Obligation::AntiderivativeCheck
            | Obligation::AntiderivativeBackSubst { .. }
            | Obligation::LimitCheck
            | Obligation::DefiniteIntegralCheck
            | Obligation::AreaCheck
    )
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
fn is_answer_step(step: &Step) -> bool {
    is_calc_answer(&step.obligation)
        || matches!(
            step.obligation,
            Obligation::ExprIdentity
                | Obligation::TrigIdentity
                | Obligation::RootIsolation { .. }
                | Obligation::ComplexIdentity { .. }
                | Obligation::CombinatoricsCheck
                | Obligation::MatrixCheck { .. }
                | Obligation::SeriesCheck { .. }
                | Obligation::NoSolutionProof
                | Obligation::IdentityProof
                | Obligation::DomainFilter { .. }
                | Obligation::IntervalSignProof
                | Obligation::ParametricCaseSplit
                | Obligation::SystemSubstitution
                | Obligation::OdeCheck { .. }
                | Obligation::ConicCheck
                | Obligation::FunctionAnalysisCheck
        )
}
pub(crate) fn validate_targets(
    target_vars: &[crate::ast::SymbolId],
    problem: &Expr,
) -> Option<VerifyFailure> {
    let symbols = problem.free_symbols();
    for var in target_vars {
        if !symbols.contains(var) {
            return Some(VerifyFailure::InvalidRoot(Expr::Symbol(var.clone())));
        }
    }
    None
}
pub(crate) fn implication_closure(problem: &Expr, steps: &[Step]) -> Option<VerifyFailure> {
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
