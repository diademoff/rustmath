//! Deterministic kernel hooks for algorithmic plan phases.
use super::poly_extract;
use super::{
    area, definite, eq_kernels, ineq_extra, ineq_param, ineq_trans, inequality, integrate_kernel,
    m1_kernels, m2_higher_poly, matrix, parametric, steps_m1_m2, steps_m2_sys, systems,
    systems_methods,
};
use crate::ast::{
    Answer, BaseSet, Constraint, Expr, MethodId, Obligation, PhaseId, RelOp, Step, StepDetail,
    StepKind, SymbolId, Unsupported,
};
use crate::canon::{canon, canon_expand};

pub(crate) use super::kernels_named::apply_named;
/// One candidate kernel rewrite.
#[derive(Clone, Debug)]
pub(crate) struct KernelStep {
    pub(crate) after: Expr,
    pub(crate) obligation: Obligation,
    pub(crate) args: Vec<Expr>,
    pub(crate) kind: StepKind,
    pub(crate) rule: Option<&'static str>,
    pub(crate) detail: Option<StepDetail>,
    pub(crate) substeps: Vec<Step>,
}
/// A kernel step plus the answer it establishes, when terminal.
#[derive(Clone, Debug)]
pub(crate) struct KernelOutcome {
    pub(crate) step: KernelStep,
    pub(crate) answer: Option<Answer>,
    pub(crate) guards: Vec<Constraint>,
    pub(crate) extra_steps: Vec<(Option<&'static str>, KernelStep)>,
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
    if let Some(result) = system_kernel(phase, method, current, problem, vars, allow_complex) {
        return result;
    }
    if let Some(result) = equation_kernel(phase, method, current, problem, target) {
        return result;
    }
    match phase {
        PhaseId::NormalizeExpr => expression_step(current, canon(current)?),
        PhaseId::EvalExactArith => m2_higher_poly::eval_exact_arith(method, current),
        PhaseId::ReduceFractions => expression_step(current, canon(current)?),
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
        PhaseId::OdeSystemSolve => super::ode_system::solve(problem),
        PhaseId::LaplaceDirect => super::m4_laplace::solve(problem, true),
        PhaseId::LaplaceInverse => super::m4_laplace::solve(problem, false),
        PhaseId::ConicCompleteSquare => super::conics::phase(phase, method, problem),
        PhaseId::FuncStudyProperty => super::functions::phase(phase, method, problem),
        phase => matrix::phase(phase, method, current, problem, allow_complex),
    }
}

/// Simplify radicals, preferring the verified denest/rationalize chain.
fn simplify_radicals(current: &Expr) -> Result<Option<KernelOutcome>, Unsupported> {
    if let Some(outcome) = radical_step(current) {
        return Ok(Some(outcome));
    }
    canon(current).and_then(|after| expression_step(current, after))
}

/// Adapts the verified radical chain into one kernel outcome.
fn radical_step(current: &Expr) -> Option<KernelOutcome> {
    let mut steps = super::m2_radicals::radical_chain(current)?;
    let first = steps.remove(0);
    let mut result = outcome(
        first.after.clone(),
        first.obligation.clone(),
        None,
        first.args.clone(),
    );
    result.step.rule = Some(first.rule);
    result.step.detail = first.detail;
    let final_answer = steps
        .last()
        .and_then(|s| s.answer.clone())
        .or(first.answer.clone());
    result.answer = final_answer;
    result.extra_steps = steps
        .into_iter()
        .map(|step| {
            (
                None,
                KernelStep {
                    after: step.after,
                    obligation: step.obligation,
                    args: step.args,
                    kind: step.kind,
                    rule: Some(step.rule),
                    detail: step.detail,
                    substeps: Vec::new(),
                },
            )
        })
        .collect();
    Some(result)
}

fn system_kernel(
    phase: PhaseId,
    method: MethodId,
    current: &Expr,
    problem: &Expr,
    vars: &[SymbolId],
    allow_complex: bool,
) -> Option<Result<Option<KernelOutcome>, Unsupported>> {
    if method == MethodId::SystemNonlinear {
        return Some(super::m2_sys_nonlinear::phase(
            phase, current, problem, vars,
        ));
    }
    if !systems_methods::is_system(method) {
        return None;
    }
    let result = match phase {
        PhaseId::NormalizeSides
        | PhaseId::EliminateVariable
        | PhaseId::BackSubstitute
        | PhaseId::ComputeDeterminants
        | PhaseId::InvertMatrix
        | PhaseId::VerifyAnswer => {
            systems::phase(phase, method, current, problem, vars, allow_complex)
        }
        _ => return None,
    };
    Some(result)
}

fn equation_kernel(
    phase: PhaseId,
    method: MethodId,
    current: &Expr,
    problem: &Expr,
    target: Option<&SymbolId>,
) -> Option<Result<Option<KernelOutcome>, Unsupported>> {
    let result = match phase {
        PhaseId::CollectDomain => {
            super::m2_domain::collect_domain(current, problem, method, target)
        }
        PhaseId::CombineFractions => combine_fractions(current, target),
        PhaseId::FactorPolynomial if method == MethodId::InequalitySignChart => {
            super::ineq_steps::factor_poly_ineq(current, target)
        }
        PhaseId::FactorPolynomial if method == MethodId::HigherPolyRationalRoots => {
            m2_higher_poly::factor_step(current, target)
        }
        PhaseId::FactorPolynomial => m2_higher_poly::factor_polynomial(current, target),
        PhaseId::BuildSignChart => build_sign_chart(method, current, problem, target),
        PhaseId::ClearDenominators => eq_kernels::clear_denominators(problem, target),
        PhaseId::IsolateRadical => steps_m2_sys::isolate_radical(current, problem, target),
        PhaseId::SubstituteExponential => {
            steps_m2_sys::substitute_exponential(current, problem, target)
        }
        PhaseId::RaiseBothSides => eq_kernels::raise_both_sides(current, problem, target),
        PhaseId::ApplyInjective => eq_kernels::apply_injective(method, current, problem, target),
        PhaseId::FilterDomainRoots => {
            eq_kernels::filter_domain_roots(method, current, problem, target)
        }
        PhaseId::SimplifyRadicals if method == MethodId::QuadraticFormula => {
            m1_kernels::simplify_radicals(problem, current, target)
        }
        PhaseId::SimplifyRadicals => powers_or_radicals(current),
        PhaseId::ApplyLogRules if method == MethodId::LogarithmicEqStandard => {
            steps_m2_sys::combine_log_eq_step(current, target)
        }
        PhaseId::ApplyLogRules => logs_or_canon(current),
        PhaseId::FinalCanonical => steps_m1_m2::arithmetic_final(problem, current),
        PhaseId::NormalizeSides => {
            normalize_equation(current).and_then(|after| expression_step(current, after))
        }
        PhaseId::MoveVarsLeft
        | PhaseId::MoveConstsRight
        | PhaseId::CombineLikeTerms
        | PhaseId::DivideLeadingCoeff => linear_move_phase(phase, method, current, problem, target),
        PhaseId::NormalizeStandardForm => standard_form(current, method, target),
        PhaseId::IdentifyCoeffs => m1_kernels::identify_coeffs(current, problem, target),
        PhaseId::ComputeDiscriminant => m1_kernels::discriminant_step(current, problem, target),
        PhaseId::ApplyQuadraticFormula => m1_kernels::formula_step(problem, current, target),
        PhaseId::ZeroProductSplit if method == MethodId::QuadraticFactoring => {
            m1_kernels::zero_product_split(problem, current, target)
        }
        PhaseId::ZeroProductSplit if method == MethodId::HigherPolyRationalRoots => {
            m2_higher_poly::zero_product_step(current, problem, target)
        }
        PhaseId::ZeroProductSplit => Ok(None),
        PhaseId::AlignExpBase => steps_m2_sys::align_exp_base(current, problem, target),
        PhaseId::SplitCases => steps_m2_sys::abs_split(current, problem, target),
        PhaseId::AnalyzeParameters => parametric_kernel(method, current, problem, target),
        PhaseId::FactorQuadratic => m1_kernels::factor_quadratic(problem, current, target),
        _ => return None,
    };
    Some(result)
}

fn linear_move_phase(
    phase: PhaseId,
    method: MethodId,
    current: &Expr,
    problem: &Expr,
    target: Option<&SymbolId>,
) -> Result<Option<KernelOutcome>, Unsupported> {
    if matches!(
        method,
        MethodId::ExponentialEqStandard | MethodId::LogarithmicEqStandard
    ) {
        return super::m1_linear::phase(phase, current, target);
    }
    if phase == PhaseId::DivideLeadingCoeff {
        return m1_kernels::divide_leading(current, target);
    }
    if method == MethodId::InequalityLinear {
        return steps_m2_sys::linear_inequality_phase(phase, current, problem, target);
    }
    normalize_equation(current).and_then(|after| expression_step(current, after))
}

fn powers_or_radicals(current: &Expr) -> Result<Option<KernelOutcome>, Unsupported> {
    if let Some(outcome) = super::powers_logs_eval::powers_roots_step(current)? {
        return Ok(Some(outcome));
    }
    simplify_radicals(current)
}

fn logs_or_canon(current: &Expr) -> Result<Option<KernelOutcome>, Unsupported> {
    if let Some(outcome) = super::powers_logs_eval::log_rules_step(current)? {
        return Ok(Some(outcome));
    }
    canon(current).and_then(|after| expression_step(current, after))
}
fn parametric_kernel(
    method: MethodId,
    current: &Expr,
    problem: &Expr,
    target: Option<&SymbolId>,
) -> Result<Option<KernelOutcome>, Unsupported> {
    if method == MethodId::InequalityParametric {
        ineq_param::solve(current, problem, target)
    } else {
        parametric::solve(current, problem, target)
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
        MethodId::InequalitySystem => super::m2_ineq_system::solve(current, problem, target),
        _ => inequality::build_sign_chart(method, current, problem, target),
    }
}
pub(crate) fn outcome(
    after: Expr,
    obligation: Obligation,
    answer: Option<Answer>,
    args: Vec<Expr>,
) -> KernelOutcome {
    let kind = Step::default_kind_for(&obligation);
    KernelOutcome {
        step: KernelStep {
            after,
            obligation,
            args,
            kind,
            rule: None,
            detail: None,
            substeps: Vec::new(),
        },
        answer,
        guards: Vec::new(),
        extra_steps: Vec::new(),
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
    if after == *current || crate::verify::is_no_op(current, &after) {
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
pub(super) fn combine_fractions(
    current: &Expr,
    target: Option<&SymbolId>,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some(var) = target else {
        return Ok(None);
    };
    match super::m2_poly_div::rewrite_outcome(current, target) {
        Ok(Some(outcome)) => return Ok(Some(outcome)),
        Ok(None) | Err(Unsupported::OutOfScope("polynomial_degree_exceeded")) => {}
        Err(err) => return Err(err),
    }
    let rewrite = match poly_extract::rational_rewrite(current, var) {
        Ok(value) => value,
        Err(Unsupported::OutOfScope("polynomial_degree_exceeded")) => None,
        Err(err) => return Err(err),
    };
    let (after, guards) = if let Some(rewrite) = rewrite {
        (rewrite.after, rewrite.guards)
    } else if let Some(pair) = super::multivar_rat::simplify(current)? {
        pair
    } else {
        return Ok(None);
    };
    if after == *current || crate::verify::is_no_op(current, &after) {
        return Ok(None);
    }
    if let Some(factored) = factored_single_fraction(current, var)?
        && factored != *current
        && factored != after
        && !crate::verify::is_no_op(current, &factored)
        && !crate::verify::is_no_op(&factored, &after)
    {
        let ob = super::m2_domain::relation_obligation(current);
        let mut result = outcome(factored, ob.clone(), None, Vec::new());
        result.step.rule = Some("kernel_factor_polynomial");
        result.guards = guards;
        result.extra_steps.push((
            None,
            KernelStep {
                after,
                obligation: ob,
                args: Vec::new(),
                kind: StepKind::Transform,
                rule: Some("kernel_reduce_fractions"),
                detail: None,
                substeps: Vec::new(),
            },
        ));
        return Ok(Some(result));
    }
    let mut result = outcome(
        after,
        super::m2_domain::relation_obligation(current),
        None,
        Vec::new(),
    );
    result.guards = guards;
    Ok(Some(result))
}

fn factored_single_fraction(current: &Expr, var: &SymbolId) -> Result<Option<Expr>, Unsupported> {
    let Expr::Mul(factors) = current else {
        return Ok(None);
    };
    let (mut numer, mut denom) = (Vec::new(), None);
    for factor in factors {
        if let Expr::Pow(base, exp) = factor
            && matches!(exp.as_ref(), Expr::Int(v) if v.to_i64() == Some(-1))
            && denom.is_none()
        {
            denom = Some(base.as_ref().clone());
        } else {
            numer.push(factor.clone());
        }
    }
    let Some(den) = denom else {
        return Ok(None);
    };
    let num = match numer.len() {
        0 => Expr::int(1),
        1 => numer.remove(0),
        _ => Expr::mul(numer),
    };
    let num_f = poly_extract::factored_expression(&num, var)?;
    let den_f = poly_extract::factored_expression(&den, var)?;
    if num_f.is_none() && den_f.is_none() {
        return Ok(None);
    }
    let new_num = num_f.unwrap_or(num);
    let new_den = den_f.unwrap_or(den);
    Ok(Some(Expr::mul(vec![
        new_num,
        Expr::pow(new_den, Expr::int(-1)),
    ])))
}
fn normalize_equation(current: &Expr) -> Result<Expr, Unsupported> {
    match current {
        Expr::Rel(RelOp::Eq, left, right) => Ok(Expr::rel(RelOp::Eq, canon(left)?, canon(right)?)),
        _ => canon(current),
    }
}
fn standard_form(
    current: &Expr,
    method: MethodId,
    target: Option<&SymbolId>,
) -> Result<Option<KernelOutcome>, Unsupported> {
    if method == MethodId::HigherPolyRationalRoots
        || (method == MethodId::ParametricStandard
            && target.is_some_and(|v| super::m2_literal_square::parts(current, v).is_some()))
    {
        return Ok(None);
    }
    let Expr::Rel(RelOp::Eq, left, right) = current else {
        return Ok(None);
    };
    let residual = super::alg_eq::difference(left, right);
    let expanded = canon_expand(&residual)?;
    expression_step(current, Expr::rel(RelOp::Eq, expanded, Expr::int(0)))
}
pub(crate) fn terminal(
    method: MethodId,
    problem: &Expr,
    current: &Expr,
    target: Option<&SymbolId>,
) -> Result<Option<KernelOutcome>, Unsupported> {
    match method {
        MethodId::ArithmeticStandard => steps_m1_m2::arithmetic_final(problem, current),
        MethodId::LinearStandard => super::m1_linear::linear_final(problem, current, target),
        MethodId::QuadraticFactoring | MethodId::QuadraticFormula => {
            m1_kernels::quadratic_final(problem, current, target)
        }
        MethodId::HigherPolyRationalRoots => {
            eq_kernels::higher_poly_final(problem, current, target)
        }
        _ => Ok(None),
    }
}
