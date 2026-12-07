//! The seven M1 obligation decision procedures.

use std::collections::BTreeMap;

use crate::ast::{
    Answer, Confidence, Domain, Expr, Obligation, Step, StepDetail, StepKind, StepReport, SymbolId,
    VerifyFailure,
};

use super::chain_equiv::chain_equiv;
use super::obligations_check::{
    check_eq_add_sub, check_eq_scale, check_expr_identity, check_root_isolation, check_substitution,
};
use super::tcb_gates::{
    calc_gate, check_opaque_guard, conclusion_obligation_allowed, detail_substeps_combo_allowed,
};
use super::{
    calc_verify, comb_verify, complex_verify, conic_verify, diagnostics::dump_failure,
    domain_check, domain_filter, func_verify, ineq_verify, matrix_step, matrix_verify, ode_verify,
    param_verify, series_verify, system_verify,
};

/// Everything an independent decision procedure may rely on.
#[derive(Debug)]
pub struct VerificationContext<'a> {
    /// The original problem equation.
    pub original_problem: &'a Expr,
    /// Explicit target variable, when the caller knows it.
    pub target_var: Option<&'a SymbolId>,
    /// Full ordered unknown list (M2 systems and parametric problems).
    pub target_vars: &'a [SymbolId],
    /// Domain accumulated by the solver.
    pub active_domain: &'a Domain,
    /// Final answer, when one is available.
    pub answer: Option<&'a Answer>,
    /// Whether the first submitted step must start from `original_problem`.
    pub anchor_first_step: bool,
    /// Facts already established before the current step.
    pub prior_bindings: BTreeMap<SymbolId, Expr>,
}

impl<'a> VerificationContext<'a> {
    /// Builds a context with no anchoring and no prior bindings.
    #[must_use]
    pub fn new(
        original_problem: &'a Expr,
        target_var: Option<&'a SymbolId>,
        target_vars: &'a [SymbolId],
        active_domain: &'a Domain,
        answer: Option<&'a Answer>,
    ) -> Self {
        Self {
            original_problem,
            target_var,
            target_vars,
            active_domain,
            answer,
            anchor_first_step: false,
            prior_bindings: BTreeMap::new(),
        }
    }
}

/// Verifies one step without calling `rules` or `engine`.
#[must_use]
pub fn verify_step(ctx: &VerificationContext<'_>, step: &Step, step_index: usize) -> StepReport {
    verify_step_at_depth(ctx, step, step_index, 0)
}

/// Verifies one step at an explicit nesting depth.
#[must_use]
pub(crate) fn verify_step_at_depth(
    ctx: &VerificationContext<'_>,
    step: &Step,
    step_index: usize,
    depth: usize,
) -> StepReport {
    verify_step_full(ctx, step, step_index, depth).0
}

/// Verifies one step and returns the bindings established by its detail.
pub(crate) fn verify_step_full(
    ctx: &VerificationContext<'_>,
    step: &Step,
    step_index: usize,
    depth: usize,
) -> (StepReport, BTreeMap<SymbolId, Expr>) {
    let failure = if ctx.anchor_first_step
        && step_index == 0
        && !chain_equiv(&step.before, ctx.original_problem)
    {
        Some(VerifyFailure::StepChainBroken { index: 0 })
    } else {
        check_step(ctx, step)
    };
    if let Some(failure) = failure {
        dump_failure(ctx.original_problem, &step.rule, &step.before, &failure);
        let report = StepReport {
            step_index,
            rule: step.rule.clone(),
            confidence: None,
            failure: Some(failure),
            detail_failures: Vec::new(),
            substep_reports: Vec::new(),
        };
        return (report, BTreeMap::new());
    }
    let mut report = StepReport::new(step_index, step.rule.clone(), Some(step.confidence));
    let mut confidence = Some(step.confidence);
    let mut produced = BTreeMap::new();
    if step.detail.is_some() {
        let (detail_confidence, failures, bindings) =
            super::detail::verify_detail(ctx, step, depth);
        report.detail_failures = failures;
        produced = bindings;
        fold_confidence(&mut confidence, detail_confidence);
        verify_attached_substeps(ctx, step, depth, &produced, &mut report, &mut confidence);
    } else if !step.substeps.is_empty() {
        let empty = BTreeMap::new();
        verify_attached_substeps(ctx, step, depth, &empty, &mut report, &mut confidence);
    }
    match confidence {
        Some(Confidence::Numeric) if step.confidence == Confidence::Proved => {
            report.failure = Some(VerifyFailure::FalseProvedDowngrade);
            report.confidence = None;
        }
        Some(value) => report.confidence = Some(value),
        None => report.confidence = None,
    }
    (report, produced)
}

fn verify_attached_substeps(
    ctx: &VerificationContext<'_>,
    step: &Step,
    depth: usize,
    bindings: &BTreeMap<SymbolId, Expr>,
    report: &mut StepReport,
    confidence: &mut Option<Confidence>,
) {
    if step.substeps.is_empty() {
        return;
    }
    let (sub_confidence, reports, failures) =
        super::detail::verify_substeps(ctx, step, depth, bindings);
    report.substep_reports = reports;
    report.detail_failures.extend(failures);
    fold_confidence(confidence, sub_confidence);
}

fn fold_confidence(total: &mut Option<Confidence>, value: Option<Confidence>) {
    *total = match (*total, value) {
        (Some(first), Some(second)) => Some(first.combine(second)),
        _ => None,
    };
}

/// Verifies a step list at an explicit nesting depth.
pub(crate) fn verify_steps_at_depth(
    ctx: &VerificationContext<'_>,
    steps: &[Step],
    depth: usize,
) -> (Vec<StepReport>, Vec<VerifyFailure>) {
    let mut reports = Vec::with_capacity(steps.len());
    for (index, step) in steps.iter().enumerate() {
        reports.push(verify_step_at_depth(ctx, step, index, depth));
    }
    let mut failures = Vec::new();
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

fn self_guarding(obligation: &Obligation) -> bool {
    matches!(
        obligation,
        Obligation::ImplicationStep
            | Obligation::ApplyInjective { .. }
            | Obligation::DomainFilter { .. }
            | Obligation::IntervalSignProof
            | Obligation::NoSolutionProof
            | Obligation::DerivativeCheck
            | Obligation::AntiderivativeCheck
            | Obligation::LimitCheck
            | Obligation::DefiniteIntegralCheck
            | Obligation::AreaCheck
            | Obligation::TrigIdentity
            | Obligation::DerivStep
            | Obligation::IntegralStep { .. }
            | Obligation::AntiderivativeBackSubst { .. }
            | Obligation::LimitStep { .. }
            | Obligation::FtcEvalBar
            | Obligation::SeriesCheck { .. }
            | Obligation::ConicCheck
            | Obligation::FunctionAnalysisCheck
            | Obligation::OdeCheck { .. }
            | Obligation::OdeStep { .. }
            | Obligation::SumStep
    )
}
fn conclusion_allowed(step: &Step) -> bool {
    step.kind != StepKind::Conclusion
        || conclusion_obligation_allowed(
            &step.obligation,
            step.before == step.after,
            step.detail.is_some(),
        )
}

fn domain_violation(ctx: &VerificationContext<'_>, step: &Step) -> Option<VerifyFailure> {
    if self_guarding(&step.obligation) {
        return None;
    }
    domain_check::check_domain(ctx.active_domain, &step.before, &step.after).err()
}

fn precheck_step(ctx: &VerificationContext<'_>, step: &Step) -> Option<VerifyFailure> {
    if let Some(failure) = check_opaque_guard(step) {
        return Some(failure);
    }
    let is_subproof_or_split = matches!(
        step.detail,
        Some(StepDetail::SubProof(_) | StepDetail::CaseSplit { .. })
    );
    if !detail_substeps_combo_allowed(is_subproof_or_split, !step.substeps.is_empty()) {
        return Some(VerifyFailure::InvalidStepDetail(
            "substeps_with_subproof_or_case_split",
        ));
    }
    if !conclusion_allowed(step) {
        return Some(VerifyFailure::InvalidConclusion);
    }
    domain_violation(ctx, step)
}

fn compositional_result(
    ctx: &VerificationContext<'_>,
    step: &Step,
    obligation: &Obligation,
) -> Option<Result<Confidence, VerifyFailure>> {
    Some(match obligation {
        Obligation::TrigIdentity => super::trig_equiv_identities::check_trig_identity(ctx, step),
        Obligation::DerivStep => super::calc_step::check_deriv_step(ctx, step),
        Obligation::IntegralStep { subst } => {
            super::calc_step::check_integral_step(ctx, step, subst.as_ref())
        }
        Obligation::AntiderivativeBackSubst { var, expr } => {
            super::calc_step::check_antiderivative_back_subst(ctx, step, var, expr)
        }
        Obligation::LimitStep { kind } => super::calc_step::check_limit_step(ctx, step, kind),
        Obligation::FtcEvalBar => super::calc_step::check_ftc_eval_bar(ctx, step),
        Obligation::OdeStep {
            dependent,
            independent,
            kind,
        } => super::ode_step::check_ode_step(ctx, step, dependent, independent, kind),
        Obligation::SumStep => super::sum_step::check_sum_step(ctx, step),
        _ => return None,
    })
}

fn check_step(ctx: &VerificationContext<'_>, step: &Step) -> Option<VerifyFailure> {
    if let Some(failure) = precheck_step(ctx, step) {
        return Some(failure);
    }
    if let Some(result) = compositional_result(ctx, step, &step.obligation) {
        return calc_gate(step, result);
    }
    match &step.obligation {
        Obligation::ExprIdentity => check_expr_identity(step),
        Obligation::EqAddSub => check_eq_add_sub(step),
        Obligation::EqScale { factor } => check_eq_scale(ctx, step, factor),
        Obligation::Substitution => check_substitution(ctx, step),
        Obligation::RootIsolation { degree } => check_root_isolation(ctx, step, *degree),
        Obligation::NoSolutionProof => super::solution::check_no_solution(ctx),
        Obligation::IdentityProof => super::solution::check_identity(ctx),
        Obligation::InequalityPreserved { scale, flipped } => {
            ineq_verify::check_inequality_preserved(ctx, step, scale.as_ref(), *flipped)
        }
        Obligation::ImplicationStep => domain_filter::check_implication_step(ctx, step),
        Obligation::ApplyInjective { kind } => {
            domain_filter::check_apply_injective(ctx, step, *kind)
        }
        Obligation::DomainFilter { discarded } => {
            domain_filter::check_domain_filter(ctx, step, discarded)
        }
        Obligation::IntervalSignProof => ineq_verify::check_interval_sign_proof(ctx, step),
        Obligation::ParametricCaseSplit => param_verify::check_partition_ctx(ctx),
        Obligation::SystemEquivStep => system_verify::check_system_equiv_step(ctx, step),
        Obligation::SystemSubstitution => system_verify::check_system_substitution(ctx, step),
        Obligation::DerivativeCheck => calc_gate(step, calc_verify::check_derivative(ctx, step)),
        Obligation::AntiderivativeCheck => {
            calc_gate(step, calc_verify::check_antiderivative(ctx, step))
        }
        Obligation::LimitCheck => calc_gate(step, calc_verify::check_limit(ctx, step)),
        Obligation::DefiniteIntegralCheck => {
            calc_gate(step, calc_verify::check_definite(ctx, step))
        }
        Obligation::AreaCheck => calc_gate(step, calc_verify::check_area(ctx, step)),
        Obligation::ComplexIdentity { check_polar } => {
            calc_gate(step, complex_verify::check_complex(ctx, step, *check_polar))
        }
        Obligation::CombinatoricsCheck => {
            calc_gate(step, comb_verify::check_combinatorics(ctx, step))
        }
        Obligation::MatrixCheck { kind } => {
            calc_gate(step, matrix_verify::check_matrix(ctx, step, *kind))
        }
        Obligation::MatrixStep { kind } => {
            calc_gate(step, matrix_step::check_matrix_step(ctx, step, *kind))
        }
        Obligation::SeriesCheck { kind } => {
            calc_gate(step, series_verify::check_series(ctx, step, *kind))
        }
        Obligation::ConicCheck => calc_gate(step, conic_verify::check_conic(ctx, step)),
        Obligation::FunctionAnalysisCheck => {
            calc_gate(step, func_verify::check_func_analysis(ctx, step))
        }
        Obligation::OdeCheck { form } => calc_gate(step, ode_verify::check_ode(ctx, step, *form)),
        _ => Some(VerifyFailure::NonZeroResidual),
    }
}

pub(crate) fn target_symbol(ctx: &VerificationContext<'_>, expr: &Expr) -> Option<SymbolId> {
    ctx.target_var.cloned().or_else(|| {
        let symbols = expr.free_symbols();
        if symbols.len() == 1 {
            symbols.into_iter().next()
        } else {
            None
        }
    })
}
