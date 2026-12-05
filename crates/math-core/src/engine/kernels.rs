//! Deterministic kernel hooks for algorithmic plan phases.
use super::combinatorics::{eval_kernel, expand_kernel};
use super::poly_extract;
use super::{
    area, definite, deriv, eq_kernels, ineq_extra, ineq_param, ineq_trans, inequality,
    integrate_kernel, limits, m1_kernels, matrix, parametric, radical_eq, rational_eq, systems,
    systems_methods, systems_param,
};
use crate::ast::{
    Answer, BaseSet, Constraint, Expr, MethodId, Obligation, PhaseId, RelOp, SymbolId, Unsupported,
};
use crate::canon::{canon, canon_expand};
/// One candidate kernel rewrite.
#[derive(Clone, Debug)]
pub(crate) struct KernelStep {
    pub(crate) after: Expr,
    pub(crate) obligation: Obligation,
    pub(crate) args: Vec<Expr>,
}
/// A kernel step plus the answer it establishes, when terminal.
#[derive(Clone, Debug)]
pub(crate) struct KernelOutcome {
    pub(crate) step: KernelStep,
    pub(crate) answer: Option<Answer>,
    pub(crate) guards: Vec<Constraint>,
}
/// Dispatches one plan phase to its kernel hook.
pub(crate) fn apply(
    phase: PhaseId,
    method: MethodId,
    current: &Expr,
    problem: &Expr,
    target: Option<&SymbolId>,
    vars: &[SymbolId],
    allow_complex: bool,
) -> Result<Option<KernelOutcome>, Unsupported> {
    match phase {
        PhaseId::NormalizeExpr => expression_step(current, canon(current)?),
        PhaseId::EvalExactArith => expression_step(current, canon_expand(current)?),
        PhaseId::ReduceFractions => expression_step(current, canon(current)?),
        PhaseId::CollectDomain => collect_domain(current, problem, method, target),
        PhaseId::CombineFractions => combine_fractions(current, target),
        PhaseId::FactorPolynomial if method == MethodId::InequalitySignChart => Ok(None),
        PhaseId::FactorPolynomial => factor_polynomial(current, target),
        PhaseId::BuildSignChart => build_sign_chart(method, current, problem, target),
        PhaseId::ClearDenominators => eq_kernels::clear_denominators(problem, target),
        PhaseId::IsolateRadical => Ok(None),
        PhaseId::RaiseBothSides => eq_kernels::raise_both_sides(problem, target),
        PhaseId::ApplyInjective => eq_kernels::apply_injective(method, current, problem, target),
        PhaseId::FilterDomainRoots => {
            eq_kernels::filter_domain_roots(method, current, problem, target)
        }
        PhaseId::SimplifyRadicals | PhaseId::ApplyLogRules => {
            expression_step(current, canon(current)?)
        }
        PhaseId::FinalCanonical => arithmetic_final(current),
        PhaseId::NormalizeSides => expression_step(current, normalize_equation(current)?),
        PhaseId::MoveVarsLeft | PhaseId::MoveConstsRight | PhaseId::CombineLikeTerms => {
            expression_step(current, normalize_equation(current)?)
        }
        PhaseId::DivideLeadingCoeff => m1_kernels::divide_leading(current, target),
        PhaseId::NormalizeStandardForm if method == MethodId::HigherPolyRationalRoots => Ok(None),
        PhaseId::NormalizeStandardForm => standard_form(current),
        PhaseId::AnalyzeParameters => {
            if method == MethodId::InequalityParametric {
                ineq_param::solve(current, problem, target)
            } else {
                parametric::solve(current, problem, target)
            }
        }
        PhaseId::FactorQuadratic => m1_kernels::factor_quadratic(problem, current, target),
        PhaseId::EliminateVariable
        | PhaseId::BackSubstitute
        | PhaseId::ComputeDeterminants
        | PhaseId::InvertMatrix
        | PhaseId::VerifyAnswer
            if systems_methods::is_system(method) =>
        {
            systems::phase(phase, method, current, problem, vars)
        }
        PhaseId::VerifyAnswer => terminal(method, problem, current, target),
        PhaseId::IntegrateStep => integrate_kernel::step(method, current, target),
        PhaseId::IntegrateEvalBounds => match method {
            MethodId::IntegralDefinite => definite::proper_step(current, target),
            MethodId::IntegralImproper => definite::improper_step(current, target),
            _ => Ok(None),
        },
        PhaseId::SplitAtZeros => area::step(current, target),
        PhaseId::OdeSolveGeneral | PhaseId::OdeApplyIvp => {
            super::ode::phase(phase, method, problem)
        }
        PhaseId::ConicCompleteSquare => super::conics::phase(phase, method, problem),
        PhaseId::FuncStudyProperty => super::functions::phase(phase, method, problem),
        phase => matrix::phase(phase, method, current, problem, allow_complex),
    }
}
fn build_sign_chart(
    method: MethodId,
    current: &Expr,
    problem: &Expr,
    target: Option<&SymbolId>,
) -> Result<Option<KernelOutcome>, Unsupported> {
    match method {
        MethodId::InequalityAbsSplit => ineq_extra::abs_solve(current, problem, target),
        MethodId::InequalityTranscendental => {
            ineq_trans::transcendental_solve(current, problem, target)
        }
        _ => inequality::build_sign_chart(method, current, problem, target),
    }
}
/// Dispatches one named YAML kernel.
#[allow(clippy::too_many_arguments)]
pub(crate) fn apply_named(
    name: &str,
    rule_id: &str,
    method: MethodId,
    current: &Expr,
    problem: &Expr,
    target: Option<&SymbolId>,
    vars: &[SymbolId],
    allow_complex: bool,
) -> Result<Option<KernelOutcome>, Unsupported> {
    if let Some(outcome) = apply_m4_named(name, current, problem, target, allow_complex) {
        return outcome;
    }
    match name {
        "ineq_linear_solve" => inequality::linear_scaling(rule_id, current, problem, target),
        "ineq_poly_sign_chart" => inequality::polynomial_final(current, problem, target),
        "ineq_rational_sign_chart" => inequality::rational_final(current, problem, target),
        "ineq_abs_solve" => ineq_extra::abs_solve(current, problem, target),
        "ineq_transcendental_solve" => ineq_trans::transcendental_solve(current, problem, target),
        "ineq_param_solve" => ineq_param::solve(current, problem, target),
        "factor_quadratic" => m1_kernels::factor_quadratic(problem, current, target),
        "quadratic_formula_two_real"
        | "quadratic_formula_double_root"
        | "quadratic_no_real_roots" => {
            m1_kernels::formula_named(name, method, current, problem, target)
        }
        "poly_expand" => expression_step(current, canon_expand(current)?),
        "poly_factor_rational_roots" => factor_polynomial(current, target),
        "rational_together" | "rational_cancel_gcd" => combine_fractions(current, target),
        "powers_logs_simplify" => expression_step(current, canon(current)?),
        "higher_poly_solve" | "rational_eq_solve" | "radical_eq_solve" | "exp_eq_solve"
        | "log_eq_solve" | "abs_eq_solve" => {
            eq_kernels::equation_solve_named(name, method, current, problem, target)
        }
        "param_eq_solve" => parametric::solve(current, problem, target),
        "system_gaussian_rref"
        | "system_substitution"
        | "system_elimination"
        | "system_cramer"
        | "system_matrix_inverse" => systems::named(name, current, problem, vars),
        "system_parametric_solve" => systems_param::solve(current, problem, vars),
        "compute_discriminant" | "zero_product_split" => Ok(None),
        "trig_evaluate" => deriv::trig_evaluate(current, problem),
        "deriv_solve" | "deriv_higher_order" => deriv::differentiate(rule_id, current),
        "limit_direct" | "limit_algebraic" | "limit_lhopital" | "limit_taylor" => {
            limits::solve(name, current, target)
        }
        "integrate_table" => integrate_kernel::step(MethodId::IntegralTable, current, target),
        "integrate_substitution" => {
            integrate_kernel::step(MethodId::IntegralSubstitution, current, target)
        }
        "integrate_by_parts" => integrate_kernel::step(MethodId::IntegralByParts, current, target),
        "integrate_partial_fractions" => {
            integrate_kernel::step(MethodId::IntegralPartialFractions, current, target)
        }
        "integrate_definite" => definite::proper_step(current, target),
        "eval_bar_solve" => definite::eval_bar_step(current, target),
        "integrate_improper" => definite::improper_step(current, target),
        "area_split_zeros" => area::step(current, target),
        _ => Err(Unsupported::OutOfScope("unknown_kernel")),
    }
}
fn apply_m4_named(
    name: &str,
    current: &Expr,
    problem: &Expr,
    target: Option<&SymbolId>,
    allow_complex: bool,
) -> Option<Result<Option<KernelOutcome>, Unsupported>> {
    if let Some(outcome) = matrix::named_kernel(name, current, problem, allow_complex) {
        return Some(outcome);
    }
    if let Some(outcome) = super::conics::named_kernel(name, problem) {
        return Some(outcome);
    }
    if let Some(outcome) = super::functions::named_kernel(name, problem) {
        return Some(outcome);
    }
    if name.starts_with("ode_") {
        return Some(super::ode::named_kernel(name, problem));
    }
    Some(match name {
        "complex_arith_eval" => super::complex::arith_kernel(problem, current),
        "complex_polar_form" => super::complex_polar::polar_kernel(problem, current),
        "complex_poly_roots" => super::complex_roots::poly_roots_kernel(problem, current, target),
        "comb_factorial_eval" | "comb_choose_perm_eval" => eval_kernel(problem, current),
        "comb_binomial_expand" => expand_kernel(problem, current),
        "sum_finite_eval" => super::series::finite_kernel(problem, current),
        "series_convergence_test" => super::series_conv::kernel(problem, current),
        "series_power_radius" => super::series_power::kernel(problem, current),
        _ => return None,
    })
}
pub(crate) fn outcome(
    after: Expr,
    obligation: Obligation,
    answer: Option<Answer>,
    args: Vec<Expr>,
) -> KernelOutcome {
    KernelOutcome {
        step: KernelStep {
            after,
            obligation,
            args,
        },
        answer,
        guards: Vec::new(),
    }
}
fn guarded_outcome(after: Expr, guards: Vec<Constraint>, args: Vec<Expr>) -> KernelOutcome {
    KernelOutcome {
        step: KernelStep {
            after,
            obligation: Obligation::ExprIdentity,
            args,
        },
        answer: None,
        guards,
    }
}
pub(crate) fn no_solution(current: &Expr) -> KernelOutcome {
    outcome(
        current.clone(),
        Obligation::NoSolutionProof,
        Some(Answer::NoSolution {
            base_set: BaseSet::Real,
        }),
        Vec::new(),
    )
}
pub(crate) fn expression_step(
    current: &Expr,
    after: Expr,
) -> Result<Option<KernelOutcome>, Unsupported> {
    if after == *current {
        return Ok(None);
    }
    let obligation = match current {
        Expr::Rel(RelOp::Eq, _, _) => Obligation::EqAddSub,
        Expr::Rel(_, _, _) => Obligation::InequalityPreserved {
            scale: None,
            flipped: false,
        },
        _ => Obligation::ExprIdentity,
    };
    Ok(Some(outcome(after, obligation, None, Vec::new())))
}
fn collect_domain(
    current: &Expr,
    problem: &Expr,
    method: MethodId,
    target: Option<&SymbolId>,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some(var) = target else {
        return Ok(None);
    };
    let guards = match method {
        MethodId::RationalStandard => {
            let Some(rewrite) = poly_extract::rational_rewrite(current, var)? else {
                return Ok(None);
            };
            rewrite.guards
        }
        MethodId::RationalEqStandard => rational_eq::rational_guards(problem, var)?
            .into_iter()
            .map(Constraint::non_zero)
            .collect(),
        MethodId::RadicalEqIsolateSquare => radical_eq::radical_guards(problem, var),
        MethodId::LogarithmicEqStandard => super::log_eq::log_guards(problem, var),
        MethodId::PowersLogsStandard => super::log_eq::powers_logs_guards(problem, current, var),
        _ => return Ok(None),
    };
    if guards.is_empty() {
        return Ok(None);
    }
    let obligation = if matches!(current, Expr::Rel(_, _, _)) {
        Obligation::EqAddSub
    } else {
        Obligation::ExprIdentity
    };
    Ok(Some(KernelOutcome {
        step: KernelStep {
            after: current.clone(),
            obligation,
            args: Vec::new(),
        },
        answer: None,
        guards,
    }))
}
fn combine_fractions(
    current: &Expr,
    target: Option<&SymbolId>,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some(var) = target else {
        return Ok(None);
    };
    let Some(rewrite) = poly_extract::rational_rewrite(current, var)? else {
        return Ok(None);
    };
    if rewrite.after == *current && rewrite.guards.is_empty() {
        return Ok(None);
    }
    Ok(Some(guarded_outcome(
        rewrite.after,
        rewrite.guards,
        Vec::new(),
    )))
}
fn factor_polynomial(
    current: &Expr,
    target: Option<&SymbolId>,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some(var) = target else {
        return Ok(None);
    };
    let Some(after) = poly_extract::factored_expression(current, var)? else {
        return Ok(None);
    };
    expression_step(current, after)
}
fn normalize_equation(current: &Expr) -> Result<Expr, Unsupported> {
    match current {
        Expr::Rel(RelOp::Eq, left, right) => Ok(Expr::rel(RelOp::Eq, canon(left)?, canon(right)?)),
        _ => canon(current),
    }
}
fn standard_form(current: &Expr) -> Result<Option<KernelOutcome>, Unsupported> {
    let Expr::Rel(RelOp::Eq, left, right) = current else {
        return Ok(None);
    };
    let residual = Expr::add(vec![
        left.as_ref().clone(),
        Expr::mul(vec![Expr::int(-1), right.as_ref().clone()]),
    ]);
    let expanded = canon_expand(&residual)?;
    expression_step(current, Expr::rel(RelOp::Eq, expanded, Expr::int(0)))
}
fn arithmetic_final(current: &Expr) -> Result<Option<KernelOutcome>, Unsupported> {
    let value = canon(current)?;
    let answer = Answer::Expr(value.clone());
    Ok(Some(outcome(
        value,
        Obligation::ExprIdentity,
        Some(answer),
        Vec::new(),
    )))
}
pub(crate) fn terminal(
    method: MethodId,
    problem: &Expr,
    current: &Expr,
    target: Option<&SymbolId>,
) -> Result<Option<KernelOutcome>, Unsupported> {
    match method {
        MethodId::ArithmeticStandard => arithmetic_final(current),
        MethodId::LinearStandard => m1_kernels::linear_final(problem, current, target),
        MethodId::QuadraticFactoring | MethodId::QuadraticFormula => {
            m1_kernels::quadratic_final(problem, current, target)
        }
        MethodId::HigherPolyRationalRoots => {
            eq_kernels::higher_poly_final(problem, current, target)
        }
        _ => Ok(None),
    }
}
