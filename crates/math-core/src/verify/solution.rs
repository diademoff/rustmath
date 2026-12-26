//! Whole-solution cross-step audit.
use super::chain_equiv::chain_equiv;
use super::obligations::{VerificationContext, target_symbol, verify_step_full};
use super::solution_area::calc_answer;
pub(crate) use super::solution_area::exact_area;
use super::{eval, param_verify, solution_alt, system_verify};
use crate::ast::{
    Answer, BranchReport, Confidence, Expr, Obligation, RelOp, Report, Root, SeriesCheckKind,
    Solution, Step, StepReport, SymbolId, VerifyFailure,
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
    let context = VerificationContext::new(
        &solution.problem,
        target.as_ref(),
        &solution.target_vars,
        &solution.domain,
        Some(&solution.answer),
    );
    let (step_reports, mut cross_step_failures) = verify_steps(&context, &solution.steps);
    cross_step_failures.extend(super::param_proof::check(
        &context,
        solution.method,
        solution.confidence,
        &solution.steps,
    ));
    let mut branch_reports = Vec::new();
    let extra = [
        check_answer(&solution.steps, &solution.answer, solution.domain.base_set),
        super::ode_step_linear::missing_singular_failure(solution),
    ];
    cross_step_failures.extend(extra.into_iter().flatten());
    let (closure_problem, closure_steps) = closure_slice(solution, &step_reports);
    if let Answer::Conditional { branches } = &solution.answer {
        let (reports, failures) = param_verify::verify_conditional(
            closure_problem,
            &solution.target_vars,
            branches,
            &solution.domain,
        );
        branch_reports.extend(reports);
        cross_step_failures.extend(failures);
    }
    if matches!(solution.answer, Answer::SystemSolution { .. })
        && !problem_has_derivative(&solution.problem)
        && let Some(failure) = system_verify::check_system_answer(&context)
    {
        cross_step_failures.push(failure);
    }
    cross_step_failures.extend(validate_targets(&solution.target_vars, &solution.problem));
    cross_step_failures.extend(implication_closure(closure_problem, closure_steps));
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

fn problem_has_derivative(problem: &Expr) -> bool {
    matches!(problem, Expr::Deriv { .. }) || problem.any_child(problem_has_derivative)
}
pub(crate) fn verify_steps(
    ctx: &VerificationContext<'_>,
    steps: &[Step],
) -> (Vec<StepReport>, Vec<VerifyFailure>) {
    verify_steps_at_depth(ctx, steps, 0)
}
pub(crate) fn verify_steps_at_depth(
    ctx: &VerificationContext<'_>,
    steps: &[Step],
    depth: usize,
) -> (Vec<StepReport>, Vec<VerifyFailure>) {
    let mut reports = Vec::with_capacity(steps.len());
    let mut prior_bindings = ctx.prior_bindings.clone();
    let mut effective_problem = ctx.original_problem;
    for (index, step) in steps.iter().enumerate() {
        let step_ctx = VerificationContext {
            original_problem: effective_problem,
            prior_bindings: prior_bindings.clone(),
            ..*ctx
        };
        let (report, produced) = verify_step_full(&step_ctx, step, index, depth);
        if report.passed() {
            if index == 0 && is_det_rel_expansion(step, effective_problem) {
                effective_problem = &step.after;
            }
            for (sym, value) in produced {
                prior_bindings.entry(sym).or_insert(value);
            }
        }
        reports.push(report);
    }
    let mut failures = Vec::new();
    let step_eq = |a: &Expr, b: &Expr| {
        if ctx.active_domain.base_set == crate::ast::BaseSet::Complex {
            a == b
                || eval::eval_diff_is_zero_in(a, b, crate::ast::BaseSet::Complex)
                || complex_system_eq(a, b)
        } else {
            chain_equiv(a, b) || super::log_normal::identity_under(a, b, ctx.active_domain)
        }
    };
    for (index, pair) in steps.windows(2).enumerate() {
        if !step_eq(&pair[0].after, &pair[1].before) {
            failures.push(VerifyFailure::StepChainBroken { index: index + 1 });
        }
    }
    if steps.first().is_some_and(|first| {
        !step_eq(&first.before, ctx.original_problem)
            && !(ctx.active_domain.base_set == crate::ast::BaseSet::Real
                && super::exact_eval_root::expand_real_squares(ctx.original_problem)
                    .is_some_and(|reduced| chain_equiv(&first.before, &reduced)))
    }) {
        failures.push(VerifyFailure::StepChainBroken { index: 0 });
    }
    (reports, failures)
}
fn closure_slice<'a>(
    solution: &'a Solution,
    step_reports: &[StepReport],
) -> (&'a Expr, &'a [Step]) {
    match solution.steps.first() {
        Some(first)
            if is_det_rel_expansion(first, &solution.problem)
                && step_reports.first().is_some_and(StepReport::passed) =>
        {
            (&first.after, &solution.steps[1..])
        }
        _ => (&solution.problem, solution.steps.as_slice()),
    }
}

fn is_det_rel_expansion(step: &Step, problem: &Expr) -> bool {
    let valid_kind = matches!(
        step.obligation,
        Obligation::MatrixCheck {
            kind: crate::ast::MatrixCheckKind::Determinant
        } | Obligation::DerivativeCheck
    );
    valid_kind
        && matches!(step.before, Expr::Rel(..))
        && matches!(step.after, Expr::Rel(..))
        && step.before == *problem
}

fn complex_system_eq(a: &Expr, b: &Expr) -> bool {
    let (Expr::System(xs), Expr::System(ys)) = (a, b) else {
        return false;
    };
    xs.len() == ys.len()
        && xs.iter().zip(ys).all(|(x, y)| match (x, y) {
            (Expr::Rel(op1, l1, r1), Expr::Rel(op2, l2, r2)) if op1 == op2 => {
                eval::eval_diff_is_zero_in(l1, l2, crate::ast::BaseSet::Complex)
                    && eval::eval_diff_is_zero_in(r1, r2, crate::ast::BaseSet::Complex)
            }
            _ => false,
        })
}

#[allow(clippy::too_many_lines)]
pub(crate) fn check_answer(
    steps: &[Step],
    answer: &Answer,
    base_set: crate::ast::BaseSet,
) -> Option<VerifyFailure> {
    let Some(last) = steps.last().filter(|step| is_answer_step(step)) else {
        return Some(VerifyFailure::NonZeroResidual);
    };
    match &last.obligation {
        Obligation::IntegralStep { subst: None } => {
            (!matches!(answer, Answer::Expr(value) if value == &last.after))
                .then_some(VerifyFailure::DefiniteIntegralMismatch)
        }
        Obligation::ComplexIdentity { .. }
        | Obligation::CombinatoricsCheck
        | Obligation::MatrixCheck { .. } => {
            super::matrix_verify::check_m4_answer(&last.obligation, answer, &last.after, base_set)
        }
        Obligation::MatrixDecompCheck { .. } => match answer {
            Answer::Expr(value) if value == &last.after => None,
            _ => Some(VerifyFailure::MatrixMismatch),
        },
        Obligation::SeriesCheck { kind } => check_series_answer(kind, answer, &last.after),
        Obligation::ExprIdentity | Obligation::TrigIdentity | Obligation::NumberTheoryCheck => {
            let eq = |value: &Expr| {
                if base_set == crate::ast::BaseSet::Complex {
                    eval::eval_diff_is_zero_in(value, &last.after, base_set)
                } else {
                    eval::equivalent(value, &last.after)
                        || super::trig_equiv::equivalent(value, &last.after)
                }
            };
            match answer {
                Answer::Expr(value) if eq(value) => None,
                _ => Some(VerifyFailure::NonZeroResidual),
            }
        }
        Obligation::RootIsolation { .. } | Obligation::DomainFilter { .. } => match answer {
            Answer::RootSet { .. } => None,
            _ => Some(VerifyFailure::VietaMismatch),
        },
        Obligation::NoSolutionProof => match answer {
            Answer::NoSolution { .. } => None,
            _ => Some(VerifyFailure::NoSolutionUnproved),
        },
        Obligation::TrigEquationProof => match answer {
            Answer::PeriodicSet { .. } => None,
            _ => Some(VerifyFailure::NonZeroResidual),
        },
        Obligation::TrigInequalityProof => match answer {
            Answer::PeriodicIntervalSet { .. } => None,
            _ => Some(VerifyFailure::IntervalSignMismatch),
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
        Obligation::NonlinearSystemProof => match answer {
            Answer::SolutionTuples { .. } | Answer::NoSolution { .. } => None,
            _ => Some(VerifyFailure::NonlinearTupleMismatch),
        },
        Obligation::OdeCheck { .. } => match answer {
            Answer::Ode(_) => None,
            _ => Some(VerifyFailure::OdeMismatch),
        },
        Obligation::OdeSystemCheck => match answer {
            Answer::SystemSolution { .. } => None,
            _ => Some(VerifyFailure::OdeMismatch),
        },
        Obligation::LaplaceCheck => match answer {
            Answer::Expr(value) if eval::equivalent(value, &last.after) => None,
            _ => Some(VerifyFailure::NonZeroResidual),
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
            | Obligation::ImplicitDerivCheck
            | Obligation::GradientCheck
            | Obligation::TaylorCheck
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
fn is_final_integral_substitution(step: &Step) -> bool {
    fn contains_integral(e: &Expr) -> bool {
        matches!(e, Expr::Integral { .. }) || e.any_child(contains_integral)
    }
    matches!(step.before, Expr::Mul(_))
        && matches!(step.obligation, Obligation::IntegralStep { subst: None })
        && matches!(&step.detail, Some(crate::ast::StepDetail::SubProof(proof))
            if matches!(proof.problem, Expr::Integral { bounds: Some(_), .. }))
        && !contains_integral(&step.after)
}
fn is_answer_step(step: &Step) -> bool {
    is_final_integral_substitution(step)
        || is_calc_answer(&step.obligation)
        || matches!(
            step.obligation,
            Obligation::ExprIdentity
                | Obligation::TrigIdentity
                | Obligation::TrigEquationProof
                | Obligation::TrigInequalityProof
                | Obligation::RootIsolation { .. }
                | Obligation::ComplexIdentity { .. }
                | Obligation::CombinatoricsCheck
                | Obligation::NumberTheoryCheck
                | Obligation::MatrixCheck { .. }
                | Obligation::MatrixDecompCheck { .. }
                | Obligation::SeriesCheck { .. }
                | Obligation::NoSolutionProof
                | Obligation::IdentityProof
                | Obligation::DomainFilter { .. }
                | Obligation::IntervalSignProof
                | Obligation::ParametricCaseSplit
                | Obligation::SystemSubstitution
                | Obligation::NonlinearSystemProof
                | Obligation::OdeCheck { .. }
                | Obligation::OdeSystemCheck
                | Obligation::LaplaceCheck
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
        if !symbols.contains(var) && !is_formula_rebound_const(problem, var.as_str()) {
            return Some(VerifyFailure::InvalidRoot(Expr::Symbol(var.clone())));
        }
    }
    None
}

fn is_formula_rebound_const(problem: &Expr, name: &str) -> bool {
    let Expr::System(eqs) = problem else {
        return false;
    };
    let target_const = match name {
        "e" => crate::ast::MathConst::E,
        "pi" => crate::ast::MathConst::Pi,
        _ => return false,
    };
    eqs.iter().any(|eq| {
        matches!(
            eq,
            Expr::Rel(RelOp::Eq, l, r)
                if **l == Expr::Const(target_const) || **r == Expr::Const(target_const)
        )
    })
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
                Obligation::NoSolutionProof | Obligation::IntervalSignProof => true,
                Obligation::DomainFilter { .. } => !inequality,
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
    if super::domain_check::check_domain(ctx.active_domain, left, right).is_err() {
        return Some(VerifyFailure::IdentityUnproved);
    }
    if eval::eval_diff_is_zero_in(left, right, ctx.active_domain.base_set)
        || super::log_normal::identity_under(left, right, ctx.active_domain)
    {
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
