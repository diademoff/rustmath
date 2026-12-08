//! Named YAML kernel dispatch for M1-M4 methods.

use super::combinatorics::expand_kernel;
use super::kernels::{KernelOutcome, combine_fractions, expression_step, factor_polynomial};
use super::{
    area, definite, deriv, eq_kernels, ineq_extra, ineq_param, ineq_trans, inequality,
    integrate_kernel, limits, m1_kernels, m2_ineq_system, m2_poly_div, matrix, parametric, systems,
    systems_param,
};
use crate::ast::{Expr, MethodId, SymbolId, Unsupported};
use crate::canon::{canon, canon_expand};

/// Kernels whose work already happened in the arithmetic/radical chains.
fn is_passive_kernel(name: &str) -> bool {
    matches!(
        name,
        "compute_discriminant"
            | "zero_product_split"
            | "apply_vieta"
            | "complete_square_step"
            | "complete_square_solve"
            | "complete_square_no_real"
            | "arith_mixed_to_improper"
            | "arith_percent_to_frac"
            | "arith_gcd_euclid"
            | "arith_lcm_from_gcd"
            | "arith_mod_eval"
            | "arith_prime_factor"
            | "radical_denest"
    )
}

/// Dispatches one named YAML kernel.
#[allow(clippy::too_many_arguments, clippy::too_many_lines)]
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
    if is_passive_kernel(name) {
        return Ok(None);
    }
    match name {
        "ineq_linear_solve" => inequality::linear_scaling(rule_id, current, problem, target),
        "ineq_poly_sign_chart" => inequality::polynomial_final(current, problem, target),
        "ineq_rational_sign_chart" => inequality::rational_final(current, problem, target),
        "ineq_abs_solve" => ineq_extra::abs_solve(current, problem, target),
        "ineq_transcendental_solve" => ineq_trans::transcendental_solve(current, problem, target),
        "ineq_param_solve" => ineq_param::solve(current, problem, target),
        "ineq_system_intersect" => m2_ineq_system::intersect_only(current, problem, target),
        "ineq_system_empty" => m2_ineq_system::empty_only(current, problem, target),
        "poly_long_division" => m2_poly_div::rewrite_outcome(current, target),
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
        "literal_solve" => super::m2_literal::rule_solve(current, problem, target),
        "system_gaussian_rref"
        | "system_substitution"
        | "system_elimination"
        | "system_cramer"
        | "system_matrix_inverse" => systems::named(name, current, problem, vars),
        "system_parametric_solve" => systems_param::solve(current, problem, vars),
        "trig_evaluate" => deriv::trig_evaluate(current, problem),
        "trig_eq_solve" => super::m3_trig_eq::solve_equation(rule_id, current, problem, target),
        "trig_ineq_solve" => super::m3_trig_eq::solve_inequality(rule_id, current, problem, target),
        "deriv_solve" | "deriv_higher_order" => deriv::differentiate(rule_id, current),
        "deriv_implicit" => super::m3_deriv_implicit::build(current).map(Some),
        "deriv_grad" => super::m3_deriv_ext::build(current),
        "taylor_expand" => super::m3_taylor_cmd::build(current).map(Some),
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
    if matches!(name, "laplace_direct" | "laplace_inverse") {
        return Some(super::m4_laplace::solve(problem, name == "laplace_direct"));
    }
    Some(match name {
        "complex_arith_eval" => super::complex::arith_kernel(problem, current),
        "complex_polar_form" => super::complex_polar::polar_kernel(problem, current),
        "complex_poly_roots" => super::complex_roots::poly_roots_kernel(problem, current, target),
        "comb_factorial_eval" => super::combinatorics::factorial_kernel(problem, current),
        "comb_choose_perm_eval" => super::combinatorics::choose_perm_kernel(problem, current),
        "comb_binomial_expand" => expand_kernel(problem, current),
        "sum_finite_eval" => super::series::finite_kernel(problem, current),
        "series_convergence_test" => super::series_conv::kernel(problem, current),
        "series_power_radius" => super::series_power::kernel(problem, current),
        _ => return None,
    })
}
