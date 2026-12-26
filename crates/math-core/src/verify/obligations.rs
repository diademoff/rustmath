//! The seven M1 obligation decision procedures.

use std::collections::BTreeMap;

use crate::ast::{
    Answer, Confidence, Domain, Expr, Obligation, Step, StepDetail, StepKind, StepReport, SymbolId,
    VerifyFailure,
};

use super::chain_equiv::is_no_op;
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
            prior_bindings: BTreeMap::new(),
        }
    }

    /// Reuses the context facts with an equivalent rewritten problem.
    #[must_use]
    pub fn with_problem<'b>(&self, original_problem: &'b Expr) -> VerificationContext<'b>
    where
        'a: 'b,
    {
        VerificationContext {
            original_problem,
            target_var: self.target_var,
            target_vars: self.target_vars,
            active_domain: self.active_domain,
            answer: self.answer,
            prior_bindings: self.prior_bindings.clone(),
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
    if let Some(failure) = check_step(ctx, step) {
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
    super::solution::verify_steps_at_depth(ctx, steps, depth)
}

fn self_guarding(obligation: &Obligation) -> bool {
    matches!(
        obligation,
        Obligation::ImplicationStep
            | Obligation::ApplyInjective { .. }
            | Obligation::DomainFilter { .. }
            | Obligation::IntervalSignProof
            | Obligation::NoSolutionProof
            | Obligation::NonlinearSystemProof
            | Obligation::DerivativeCheck
            | Obligation::ImplicitDerivCheck
            | Obligation::GradientCheck
            | Obligation::TaylorCheck
            | Obligation::AntiderivativeCheck
            | Obligation::LimitCheck
            | Obligation::DefiniteIntegralCheck
            | Obligation::AreaCheck
            | Obligation::TrigIdentity
            | Obligation::TrigEquationProof
            | Obligation::TrigInequalityProof
            | Obligation::DerivStep
            | Obligation::IntegralStep { .. }
            | Obligation::AntiderivativeBackSubst { .. }
            | Obligation::LimitStep { .. }
            | Obligation::FtcEvalBar
            | Obligation::SeriesCheck { .. }
            | Obligation::ConicCheck
            | Obligation::FunctionAnalysisCheck
            | Obligation::OdeCheck { .. }
            | Obligation::OdeSystemCheck
            | Obligation::LaplaceCheck
            | Obligation::OdeStep { .. }
            | Obligation::SumStep
            | Obligation::NumberTheoryCheck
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
    if matches!(step.obligation, Obligation::ComplexIdentity { .. }) {
        let mut complex_domain = ctx.active_domain.clone();
        complex_domain.base_set = crate::ast::BaseSet::Complex;
        return domain_check::check_domain(&complex_domain, &step.before, &step.after).err();
    }
    if matches!(step.obligation, Obligation::ExprIdentity)
        && super::system_assumptions_verify::domain_preserved(ctx, step)
    {
        return None;
    }
    domain_check::check_domain(ctx.active_domain, &step.before, &step.after).err()
}

// Internal polynomial atoms deliberately use control-character prefixes.
// Public ASTs may also be constructed without going through the parser.
fn reserved_name(name: &SymbolId) -> bool {
    name.as_str().chars().any(char::is_control)
}
fn reserved_symbol(expr: &Expr) -> bool {
    let own = match expr {
        Expr::Symbol(name) | Expr::FuncCall { name, .. } | Expr::Sum { var: name, .. } => {
            reserved_name(name)
        }
        Expr::Deriv { var, .. }
        | Expr::Integral { var, .. }
        | Expr::Limit { var, .. }
        | Expr::EvalBar { var, .. } => var.as_ref().is_some_and(reserved_name),
        _ => false,
    };
    own || expr.any_child(reserved_symbol)
}

fn precheck_step(ctx: &VerificationContext<'_>, step: &Step) -> Option<VerifyFailure> {
    if reserved_symbol(ctx.original_problem)
        || reserved_symbol(&step.before)
        || reserved_symbol(&step.after)
        || step.args.iter().any(reserved_symbol)
        || matches!(ctx.answer,Some(Answer::Expr(e)|Answer::Antiderivative{expr:e,..}) if reserved_symbol(e))
    {
        return Some(VerifyFailure::OpaqueNotVerifiable);
    }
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
    if let Some(failure) = domain_violation(ctx, step) {
        return Some(failure);
    }
    if step.kind == StepKind::Transform && is_no_op(&step.before, &step.after) {
        return Some(VerifyFailure::NoOpTransform);
    }
    None
}

fn compositional_result(
    ctx: &VerificationContext<'_>,
    step: &Step,
    obligation: &Obligation,
) -> Option<Result<Confidence, VerifyFailure>> {
    Some(match obligation {
        Obligation::TrigIdentity => super::trig_equiv_identities::check_trig_identity(ctx, step),
        Obligation::TrigEquationProof => super::trig_v43_dispatch::check_trig_eq(ctx, step),
        Obligation::TrigInequalityProof => super::trig_v43_dispatch::check_trig_ineq(ctx, step),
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
        Obligation::NonlinearSystemProof => {
            if let Some(res) = super::trig_v43_dispatch::check_system(ctx, step) {
                res
            } else if super::sos_quad_eq_verify::check(ctx, step)
                || super::formula_sys_verify::check(ctx, step).is_some()
                || super::alg_systems_v43_verify::check(ctx, step).is_some()
            {
                Ok(Confidence::Proved)
            } else {
                super::nonlinear_sys_verify::check(ctx, step)
            }
        }
        _ => return None,
    })
}

fn check_no_solution(ctx: &VerificationContext<'_>, step: &Step) -> Option<VerifyFailure> {
    if let Some(result) = super::ode_step::reduction::no_solution(ctx, step) {
        return calc_gate(step, result);
    }
    if super::ineq_union_verify::is_union(ctx.original_problem) {
        return super::ineq_union_verify::check(ctx, step);
    }
    if super::lin_elim_ineq_verify::is_lin_elim_system(ctx.original_problem) {
        return super::lin_elim_ineq_verify::check(ctx, step);
    }
    if let Some(result) = super::trig_v43_dispatch::check_sys_no_solution(ctx, step) {
        return calc_gate(step, result);
    }
    if super::ineq_sys_verify::is_system(ctx.original_problem) {
        if !super::ineq_sys_verify::bound_members(ctx, step) {
            return Some(VerifyFailure::NoSolutionUnproved);
        }
        return super::ineq_sys_verify::check_no_solution(ctx, Some(step));
    }
    if super::sos_quad_eq_verify::check(ctx, step)
        || super::alg_eq_v43_verify::check(ctx, step)
        || super::rad_eq_v43_verify::check(ctx, step)
        || super::exp_eq_v43_verify::check(ctx, step)
        || super::trig_v43_dispatch::check_no_solution(ctx, step)
    {
        return None;
    }
    match super::trig_eq_verify::check_no_solution(ctx) {
        Some(result) => calc_gate(step, result),
        None => super::solution::check_no_solution(ctx),
    }
}

#[allow(clippy::too_many_lines)]
fn check_step(ctx: &VerificationContext<'_>, step: &Step) -> Option<VerifyFailure> {
    if let Some(failure) = precheck_step(ctx, step) {
        return Some(failure);
    }
    if let Some(result) = super::trig_v43_dispatch::check_interval(ctx, step) {
        return calc_gate(step, result);
    }
    if let Some(result) = compositional_result(ctx, step, &step.obligation) {
        return calc_gate(step, result);
    }
    match &step.obligation {
        Obligation::ExprIdentity => {
            if let Some(res) = super::compare_verify::check(ctx, step) {
                res.err()
            } else if super::system_assumptions_verify::check_under_assumptions(ctx, step) {
                None
            } else {
                check_expr_identity(ctx, step).and_then(|failure| {
                    (!super::log_normal::identity_under(
                        &step.before,
                        &step.after,
                        ctx.active_domain,
                    ))
                    .then_some(failure)
                })
            }
        }
        Obligation::EqAddSub => {
            check_eq_add_sub(ctx, step).or_else(|| super::ineq_chart::critical_lines(ctx, step))
        }
        Obligation::EqScale { factor } => check_eq_scale(ctx, step, factor),
        Obligation::Substitution => check_substitution(ctx, step),
        Obligation::RootIsolation { degree } => {
            check_root_isolation(ctx, step, *degree).and_then(|f| {
                (!super::monotone_eq_verify::check(ctx, step)
                    && !super::alg_eq_v43_verify::check(ctx, step)
                    && !super::rad_eq_v43_verify::check(ctx, step)
                    && !super::exp_eq_v43_verify::check(ctx, step)
                    && !super::trig_v43_dispatch::check_roots(ctx, step))
                .then_some(f)
            })
        }
        Obligation::NoSolutionProof => check_no_solution(ctx, step),
        Obligation::IdentityProof
            if super::lin_elim_ineq_verify::is_lin_elim_system(ctx.original_problem) =>
        {
            super::lin_elim_ineq_verify::check(ctx, step)
        }
        Obligation::IdentityProof => super::solution::check_identity(ctx),
        Obligation::InequalityPreserved { scale, flipped } => {
            ineq_verify::check_inequality_preserved(ctx, step, scale.as_ref(), *flipped)
                .or_else(|| super::ineq_chart::critical_lines(ctx, step))
        }
        Obligation::ImplicationStep => domain_filter::check_implication_step(ctx, step),
        Obligation::ApplyInjective { kind } => {
            domain_filter::check_apply_injective(ctx, step, *kind)
        }
        Obligation::DomainFilter { discarded } => {
            domain_filter::check_domain_filter(ctx, step, discarded)
        }
        Obligation::IntervalSignProof
            if super::ineq_union_verify::is_union(ctx.original_problem) =>
        {
            super::ineq_union_verify::check(ctx, step)
        }
        Obligation::IntervalSignProof
            if super::lin_elim_ineq_verify::is_lin_elim_system(ctx.original_problem) =>
        {
            super::lin_elim_ineq_verify::check(ctx, step)
        }
        Obligation::IntervalSignProof
            if super::ineq_sys_verify::is_system(ctx.original_problem) =>
        {
            if !super::ineq_sys_verify::bound_members(ctx, step) {
                return Some(VerifyFailure::IntervalSignMismatch);
            }
            super::ineq_sys_verify::check_interval_sign_proof(ctx, Some(step))
        }
        Obligation::IntervalSignProof => super::ineq_chart::check(ctx, step),
        Obligation::ParametricCaseSplit => param_verify::check_partition_ctx(ctx),
        Obligation::SystemEquivStep => system_verify::check_system_equiv_step(ctx, step),
        Obligation::SystemSubstitution => system_verify::check_system_substitution(ctx, step),
        Obligation::DerivativeCheck => calc_gate(step, calc_verify::check_derivative(ctx, step)),
        Obligation::ImplicitDerivCheck => {
            calc_gate(step, calc_verify::check_implicit_derivative(ctx, step))
        }
        Obligation::GradientCheck => calc_gate(step, calc_verify::check_gradient(ctx, step)),
        Obligation::TaylorCheck => calc_gate(step, calc_verify::check_taylor(ctx, step)),
        Obligation::AntiderivativeCheck => {
            calc_gate(step, calc_verify::check_antiderivative(ctx, step))
        }
        Obligation::LimitCheck => calc_gate(step, calc_verify::check_limit(ctx, step)),
        Obligation::DefiniteIntegralCheck => {
            calc_gate(step, calc_verify::check_definite(ctx, step))
        }
        Obligation::AreaCheck => calc_gate(step, super::trig_v43_dispatch::check_area(ctx, step)),
        Obligation::NumberTheoryCheck => calc_gate(
            step,
            super::trig_v43_dispatch::check_number_theory(ctx, step),
        ),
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
        Obligation::MatrixDecompCheck { kind } => {
            calc_gate(step, super::decomp_verify::check_decomp(ctx, step, *kind))
        }
        Obligation::SeriesCheck { kind } => {
            calc_gate(step, series_verify::check_series(ctx, step, *kind))
        }
        Obligation::ConicCheck => calc_gate(step, conic_verify::check_conic(ctx, step)),
        Obligation::FunctionAnalysisCheck => {
            calc_gate(step, func_verify::check_func_analysis(ctx, step))
        }
        Obligation::OdeCheck { form } => calc_gate(step, ode_verify::check_ode(ctx, step, *form)),
        Obligation::OdeSystemCheck => calc_gate(step, super::ode_system_verify::check(ctx, step)),
        Obligation::LaplaceCheck => calc_gate(step, super::laplace_verify::check(ctx, step)),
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
