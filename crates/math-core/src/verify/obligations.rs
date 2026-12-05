//! The seven M1 obligation decision procedures.

use std::collections::BTreeMap;

use crate::ast::{
    Answer, BaseSet, Confidence, Constraint, Domain, Expr, Obligation, RelOp, Root, Step,
    StepReport, SymbolId, VerifyFailure,
};
use crate::canon::surd::QuadSurd;

use super::solution::{
    check_identity, check_no_solution, coefficient, difference_expr, vieta_totals,
};
use super::{
    calc_verify, comb_verify, complex_verify, conic_verify, diagnostics::dump_failure,
    domain_check, domain_filter, eval, func_verify, ineq_verify, matrix_verify, ode_verify,
    param_verify, rational_eval::univariate, root_check, series_verify, sym_surd, system_verify,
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
}
/// Verifies one step without calling `rules` or `engine`.
#[must_use]
pub fn verify_step(ctx: &VerificationContext<'_>, step: &Step, step_index: usize) -> StepReport {
    match check_step(ctx, step) {
        None => StepReport::new(step_index, step.rule.clone(), Some(step.confidence)),
        Some(failure) => {
            dump_failure(ctx.original_problem, &step.rule, &step.before, &failure);
            StepReport {
                step_index,
                rule: step.rule.clone(),
                confidence: None,
                failure: Some(failure),
            }
        }
    }
}
#[rustfmt::skip]
fn self_guarding(obligation: &Obligation) -> bool {
    matches!(obligation, Obligation::ImplicationStep | Obligation::ApplyInjective { .. } | Obligation::DomainFilter { .. } | Obligation::IntervalSignProof | Obligation::NoSolutionProof | Obligation::DerivativeCheck | Obligation::AntiderivativeCheck | Obligation::LimitCheck | Obligation::DefiniteIntegralCheck | Obligation::AreaCheck | Obligation::SeriesCheck { .. } | Obligation::ConicCheck | Obligation::FunctionAnalysisCheck | Obligation::OdeCheck { .. })
}
fn check_step(ctx: &VerificationContext<'_>, step: &Step) -> Option<VerifyFailure> {
    if step.before.contains_opaque() || step.after.contains_opaque() {
        return Some(VerifyFailure::OpaqueNotVerifiable);
    }
    if !self_guarding(&step.obligation)
        && let Err(failure) =
            domain_check::check_domain(ctx.active_domain, &step.before, &step.after)
    {
        return Some(failure);
    }
    match &step.obligation {
        Obligation::ExprIdentity => check_expr_identity(step),
        Obligation::EqAddSub => check_eq_add_sub(step),
        Obligation::EqScale { factor } => check_eq_scale(ctx, step, factor),
        Obligation::Substitution => check_substitution(ctx, step),
        Obligation::RootIsolation { degree } => check_root_isolation(ctx, *degree),
        Obligation::NoSolutionProof => check_no_solution(ctx),
        Obligation::IdentityProof => check_identity(ctx),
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
        Obligation::SeriesCheck { kind } => {
            calc_gate(step, series_verify::check_series(ctx, step, *kind))
        }
        Obligation::ConicCheck => calc_gate(step, conic_verify::check_conic(ctx, step)),
        Obligation::FunctionAnalysisCheck => {
            calc_gate(step, func_verify::check_func_analysis(ctx, step))
        }
        Obligation::OdeCheck { form } => calc_gate(step, ode_verify::check_ode(ctx, step, *form)),
    }
}
fn calc_gate(step: &Step, result: Result<Confidence, VerifyFailure>) -> Option<VerifyFailure> {
    match result {
        Err(failure) => Some(failure),
        Ok(Confidence::Numeric) if step.confidence == Confidence::Proved => {
            Some(VerifyFailure::FalseProvedDowngrade)
        }
        Ok(_) => None,
    }
}
fn check_expr_identity(step: &Step) -> Option<VerifyFailure> {
    let relational =
        matches!(step.before, Expr::Rel(_, _, _)) || matches!(step.after, Expr::Rel(_, _, _));
    if relational || !eval::eval_diff_is_zero(&step.before, &step.after) {
        Some(VerifyFailure::NonZeroResidual)
    } else {
        None
    }
}
fn check_eq_add_sub(step: &Step) -> Option<VerifyFailure> {
    match (&step.before, &step.after) {
        (Expr::Rel(RelOp::Eq, l1, r1), Expr::Rel(RelOp::Eq, l2, r2)) => {
            let left = difference_expr(l1, r1);
            let right = difference_expr(l2, r2);
            if eval::eval_diff_is_zero(&left, &right) {
                None
            } else {
                Some(VerifyFailure::NonZeroResidual)
            }
        }
        _ => Some(VerifyFailure::NonZeroResidual),
    }
}
fn check_eq_scale(
    ctx: &VerificationContext<'_>,
    step: &Step,
    factor: &Expr,
) -> Option<VerifyFailure> {
    if !factor_is_nonzero(ctx, factor) {
        return Some(VerifyFailure::FactorNotProvablyNonZero(factor.clone()));
    }
    match (&step.before, &step.after) {
        (Expr::Rel(RelOp::Eq, l1, r1), Expr::Rel(RelOp::Eq, l2, r2)) => {
            let left = difference_expr(l1, r1);
            let right = difference_expr(l2, r2);
            let scaled_right = Expr::mul(vec![factor.clone(), right.clone()]);
            let scaled_left = Expr::mul(vec![factor.clone(), left.clone()]);
            if eval::eval_diff_is_zero(&left, &scaled_right)
                || eval::eval_diff_is_zero(&scaled_left, &right)
            {
                None
            } else {
                Some(VerifyFailure::NonZeroResidual)
            }
        }
        _ => Some(VerifyFailure::NonZeroResidual),
    }
}
fn factor_is_nonzero(ctx: &VerificationContext<'_>, factor: &Expr) -> bool {
    if let Some(value) = eval::constant_value(factor) {
        return !value.is_zero();
    }
    for constraint in &ctx.active_domain.constraints {
        match constraint {
            Constraint::NonZero(expr) | Constraint::Positive(expr) | Constraint::Negative(expr)
                if eval::equivalent(expr, factor) =>
            {
                return true;
            }
            _ => {}
        }
    }
    false
}
fn check_substitution(ctx: &VerificationContext<'_>, step: &Step) -> Option<VerifyFailure> {
    let Some(var) = target_symbol(ctx, ctx.original_problem) else {
        return Some(VerifyFailure::InvalidRoot(step.after.clone()));
    };
    let roots = roots_for(ctx, step, &var);
    if roots.is_empty() {
        return Some(VerifyFailure::InvalidRoot(step.after.clone()));
    }
    root_check::check_roots(ctx, &var, &roots)
}
fn check_root_isolation(ctx: &VerificationContext<'_>, degree: u8) -> Option<VerifyFailure> {
    let Some(var) = target_symbol(ctx, ctx.original_problem) else {
        return Some(VerifyFailure::VietaMismatch);
    };
    let Some(Answer::RootSet { roots, .. }) = ctx.answer else {
        return Some(VerifyFailure::VietaMismatch);
    };
    if ctx.active_domain.base_set == BaseSet::Complex {
        return root_check::complex_root_isolation(ctx, &var, roots, degree);
    }
    let coefficients = eval::equation_residual(ctx.original_problem)
        .ok()
        .flatten()
        .and_then(|poly| univariate(&poly, &var));
    let Some(coefficients) = coefficients else {
        return symbolic_root_isolation(ctx, &var, roots, degree);
    };
    if let Some(failure) = root_check::check_roots(ctx, &var, roots) {
        return Some(failure);
    }
    match degree {
        1 => check_linear_vieta(&coefficients, roots),
        2 => check_quadratic_vieta(&coefficients, roots),
        _ => Some(VerifyFailure::VietaMismatch),
    }
}
fn symbolic_root_isolation(
    ctx: &VerificationContext<'_>,
    var: &SymbolId,
    roots: &[Root],
    degree: u8,
) -> Option<VerifyFailure> {
    let Some(coefficients) = sym_surd::equation_coeffs(ctx.original_problem, var) else {
        return Some(VerifyFailure::VietaMismatch);
    };
    let actual = *coefficients.keys().next_back().unwrap_or(&0);
    if actual != u32::from(degree) {
        return Some(VerifyFailure::VietaMismatch);
    }
    sym_surd::check_roots(ctx.original_problem, ctx.active_domain, var, roots)
}

fn check_linear_vieta(
    coefficients: &BTreeMap<u32, QuadSurd>,
    roots: &[Root],
) -> Option<VerifyFailure> {
    if coefficients.keys().any(|degree| *degree > 1) {
        return Some(VerifyFailure::VietaMismatch);
    }
    let a = coefficient(coefficients, 1);
    if a.is_zero() || roots.len() != 1 || roots[0].multiplicity != 1 {
        return Some(VerifyFailure::VietaMismatch);
    }
    let expected = match eval::zero_surd()
        .checked_sub(&coefficient(coefficients, 0))
        .and_then(|value| value.checked_div(&a))
    {
        Ok(value) => value,
        Err(_) => return Some(VerifyFailure::VietaMismatch),
    };
    match eval::constant_value(&roots[0].expr) {
        Some(value) if value == expected => None,
        _ => Some(VerifyFailure::VietaMismatch),
    }
}

fn check_quadratic_vieta(
    coefficients: &BTreeMap<u32, QuadSurd>,
    roots: &[Root],
) -> Option<VerifyFailure> {
    if coefficients.keys().any(|degree| *degree > 2) {
        return Some(VerifyFailure::VietaMismatch);
    }
    let a = coefficient(coefficients, 2);
    if a.is_zero() {
        return Some(VerifyFailure::VietaMismatch);
    }
    let b = coefficient(coefficients, 1);
    let c = coefficient(coefficients, 0);
    if roots
        .iter()
        .map(|root| u32::from(root.multiplicity))
        .sum::<u32>()
        != 2
    {
        return Some(VerifyFailure::VietaMismatch);
    }
    let expected_sum = match eval::zero_surd()
        .checked_sub(&b)
        .and_then(|value| value.checked_div(&a))
    {
        Ok(value) => value,
        Err(_) => return Some(VerifyFailure::VietaMismatch),
    };
    let expected_product = match c.checked_div(&a) {
        Ok(value) => value,
        Err(_) => return Some(VerifyFailure::VietaMismatch),
    };
    let Some((sum, product)) = vieta_totals(roots) else {
        return Some(VerifyFailure::VietaMismatch);
    };
    if sum == expected_sum && product == expected_product {
        None
    } else {
        Some(VerifyFailure::VietaMismatch)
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

#[rustfmt::skip]
fn roots_for(ctx: &VerificationContext<'_>, step: &Step, var: &SymbolId) -> Vec<Root> {
    match ctx.answer {
        Some(Answer::RootSet { roots, .. }) => roots.clone(),
        Some(Answer::Expr(expr)) => vec![Root {
            expr: expr.clone(),
            multiplicity: 1,
        }],
        Some(Answer::NoSolution { .. } | Answer::Identity(_) | Answer::IntervalSet { .. }
            | Answer::SystemSolution { .. } | Answer::Conditional { .. }
            | Answer::Antiderivative { .. } | Answer::Diverges { .. }
            | Answer::Complex(_) | Answer::Series(_) | Answer::Eigen(_)
            | Answer::Conic(_) | Answer::FunctionAnalysis(_) | Answer::Ode(_)) => Vec::new(),
        None => super::solution::root_from_after(step, var),
    }
}
