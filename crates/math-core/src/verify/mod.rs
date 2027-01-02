//! Independent verification engine using only exact arithmetic.
mod abs_branch_verify;
mod alg_eq_v43_verify;
mod alg_systems_v43_verify;
mod algebraic_limits;
mod angle_ratios;
mod answer_domain;
mod area_v43_region_verify;
mod branch_ineq;
mod branch_ineq_abs;
mod branch_ineq_helpers;
mod calc_deriv_equiv;
mod calc_deriv_equiv_rad;
mod calc_deriv_terms;
mod calc_improper_asym;
mod calc_improper_ext;
mod calc_improper_verify;
mod calc_step;
mod calc_step_limit;
mod calc_step_support;
mod calc_verify;
mod calc_verify_ext;
mod calc_verify_iterated;
mod chain_equiv;
mod comb_eq_verify;
mod comb_verify;
pub(crate) mod compare_verify;
mod complex_eq_verify;
mod complex_mod_verify;
mod complex_multisurd;
mod complex_poly_equiv;
mod complex_verify;
mod complex_verify_core;
mod complex_verify_polar;
mod complex_verify_roots;
mod conic_classify;
mod conic_classify_helpers;
mod conic_verify;
mod conic_verify_geom;
mod decomp_verify;
mod definite_forms;
mod deriv_rel_verify;
mod detail;
mod diagnostics;
mod diff;
mod diff_leibniz;
mod diff_leibniz_order;
mod diff_outer;
mod diophantine_v43_verify;
mod domain_check;
pub(crate) mod domain_check_const;
mod domain_check_imply;
mod domain_check_m3;
mod domain_filter;
mod domain_filter_log;
mod domain_filter_log_ext;
mod domain_filter_log_quad;
mod domain_filter_sym;
mod equation_coordinates;
mod eval;
mod eval_point_verify;
mod eval_where_v43_verify;
mod exact_eval;
mod exact_eval_int;
mod exact_eval_power;
mod exact_eval_reduce;
mod exact_eval_root;
mod exact_eval_trig;
mod exp_eq_v43_verify;
mod exp_eq_verify;
mod exp_log_ext_verify;
mod exp_subst_common;
mod exp_subst_eval;
mod exp_subst_verify;
mod fiber_extrema;
mod filter_cert;
mod filter_cert_ext;
mod formula_sys_verify;
mod func_radical;
mod func_verify;
mod func_verify_cusp;
mod func_verify_extrema;
mod func_verify_poles;
mod func_verify_samples;
mod harmonic;
mod harmonic_affine;
mod ineq_chart;
mod ineq_diff_base_verify;
mod ineq_exp_subst_parse;
mod ineq_exp_v43_verify;
mod ineq_factored_verify;
mod ineq_interval_util;
mod ineq_log_atom_verify;
mod ineq_log_atom_verify_parse;
mod ineq_log_sum_parse;
mod ineq_log_sum_verify;
mod ineq_outer_log_verify;
mod ineq_poly_log_x_verify;
mod ineq_power_verify;
mod ineq_real;
mod ineq_shapes;
mod ineq_shapes_abs;
mod ineq_shapes_abs_rat;
mod ineq_shapes_exp;
mod ineq_shapes_rad;
mod ineq_surd_verify;
mod ineq_sys_verify;
mod ineq_trans_verify;
pub(crate) mod ineq_union_verify;
mod ineq_verify;
mod interval_roots;
mod interval_scan;
mod laplace_table;
mod laplace_table_ext;
mod laplace_verify;
mod limit_asym_dom;
mod limit_asym_dom_conj;
mod limit_fractional;
mod limit_infinity;
mod limit_infinity_class;
mod limit_infinity_radical;
mod limit_laurent_ext;
mod limit_log_pow;
mod limit_log_pow_inf;
mod limit_param;
mod limit_param_dom;
mod limit_radical_domain;
mod limit_squeeze;
mod limit_taylor;
pub(crate) mod lin_elim_ineq_verify;
mod log_atom_subst_verify;
mod log_atom_verify;
mod log_cut;
mod log_eq_reduce_ext;
mod log_eq_reduce_verify;
mod log_normal;
mod matrix_step;
mod matrix_verify;
mod matrix_verify_core;
mod matrix_verify_eigen;
mod matrix_verify_eq;
mod matrix_verify_rank;
mod matrix_verify_vector;
mod matrix_verify_vector_compound;
mod monotone_factors;
mod multisurd;
mod nonlinear_sys_verify;
mod number_theory;
mod numeric_eval;
mod numeric_interval;
mod numeric_scan;
mod obligations;
mod obligations_check;
mod odd_substitution;
mod ode_completeness;
mod ode_step;
mod ode_step_exp;
mod ode_step_linear;
mod ode_step_support;
mod ode_system_verify;
mod ode_verify;
mod opt_v43_verify;
mod param_claim;
mod param_partition;
mod param_partition_1d;
mod param_projection;
mod param_proof;
mod param_v43_quad_verify;
mod param_v43_rad_abs_verify;
mod param_v43_sys_deriv_verify;
mod param_v43_trans_verify;
mod param_verify;
mod planar_extrema;
mod poly_gcd_verify;
mod poly_ops_verify;
mod poly_sqrt_equiv;
mod power_product;
mod radical_empty;
mod radical_imply;
mod radical_imply_ext;
mod radical_sign;
mod rat_interval;
mod rational_eval;
mod root_check;
mod root_poles;
mod series_analytic;
mod series_classical_sums;
mod series_comparison;
mod series_conv_tests;
mod series_convergence;
mod series_growth;
mod series_induct;
mod series_power_end;
mod series_power_ext;
mod series_scaled;
mod series_sums;
mod series_telescope_sums;
mod series_verify;
mod solution;
mod solution_alt;
mod solution_area;
mod solution_sym;
pub(crate) mod sos_quad_eq_verify;
use crate::poly::sturm;
mod sum_step;
mod sym_exp_verify;
mod sym_surd;
mod sym_surd_check;
mod sym_surd_higher;
mod sym_surd_interval;
mod sym_surd_poly;
mod sys_v43_trans_verify;
mod system_assumptions_bounds;
pub(crate) mod system_assumptions_verify;
mod system_minors;
mod system_recip;
mod system_verify;
mod system_verify_complex;
mod system_verify_param;
mod system_verify_trig;
mod taylor_exact;
mod tcb_gates;
mod tcb_gates_v3;
mod trig_eq_verify;
mod trig_eq_verify_poles;
mod trig_equiv;
mod trig_equiv_angles;
mod trig_equiv_exp;
mod trig_equiv_ext;
mod trig_equiv_identities;
mod trig_equiv_inv;
mod trig_equiv_inv_ext;
mod trig_equiv_norm;
mod trig_equiv_radicals;
mod trig_hom_proj;
mod trig_homogeneous;
mod trig_sc_poly;
mod trig_sc_poly_helpers;
mod trig_v43_dispatch;
mod trig_v43_eq_ext_verify;
mod trig_v43_guarded_verify;
mod trig_v43_ineq_verify;
pub(crate) mod trig_v43_interval_verify;
mod trig_v43_systems_verify;
mod v43_lograd_verify;
mod v43_param_ext_verify;
mod v43_sysopt_verify;
mod v43_trig_ext_verify;
mod zero_simplify;
pub(crate) use chain_equiv::is_no_op;
pub(crate) use detail::calc_chain_equiv;
pub use diagnostics::dump_failure;
pub(crate) use diff_leibniz::leibniz_supported;
#[cfg(kani)]
pub(crate) use domain_check::constraint_kind_implies;
pub(crate) use domain_check::substitute_expr as domain_check_substitute;
pub(crate) use domain_check::violated_constraint;
pub(crate) use exact_eval::eval_at_point;
pub(crate) fn exact_log_sum_sign(expr: &crate::ast::Expr) -> Option<core::cmp::Ordering> {
    use crate::ast::{Expr, FuncKind};
    if let Some(r) = exact_eval::constant_rational(expr) {
        return Some(r.cmp(&crate::num::Rat::zero()));
    }
    if let Some(s) = log_eq_reduce_verify::exact_log_sum_sign(expr) {
        return Some(s);
    }
    let (arg, base_gt_one) = match expr {
        Expr::Func(FuncKind::Ln | FuncKind::Log10, args) if args.len() == 1 => (&args[0], true),
        Expr::Func(FuncKind::Log, args) if args.len() == 2 => {
            let b = exact_eval::constant_rational(&args[1])?;
            if !b.is_positive() || b.is_one() {
                return None;
            }
            (&args[0], b > crate::num::Rat::one())
        }
        _ => return None,
    };
    if exact_log_sum_sign(arg) != Some(core::cmp::Ordering::Greater) {
        return None;
    }
    let ord_vs_1 = exact_log_sum_sign(&Expr::add(vec![arg.clone(), Expr::int(-1)]))?;
    Some(if base_gt_one {
        ord_vs_1
    } else {
        ord_vs_1.reverse()
    })
}
pub use obligations::{VerificationContext, verify_step};
pub use solution::verify;
#[cfg(kani)]
pub(crate) use tcb_gates::{
    calc_gate, conclusion_kind_allowed, conclusion_obligation_allowed,
    detail_substeps_combo_allowed, eq_scale_factor_allowed, no_solution_base_set_allowed,
    no_solution_constant_verdict, opaque_guard_verdict, quadratic_discriminant_negative_i64,
    root_isolation_shape_ok, substep_depth_allowed,
};
#[cfg(kani)]
pub(crate) use tcb_gates_v3::{
    decomp_shape_gate_ok, implicit_deriv_hy_nonzero_ok, laplace_func_kind_allowed,
    laplace_power_shift_ok, mixed_fraction_improper_i128, nonlinear_tuple_gate_ok,
    number_theory_gcd_args_ok, number_theory_mod_divisor_ok, periodic_family_gate_ok,
    taylor_degree_gate_ok,
};
pub mod fixtures;
/// Small shared helpers for the independent M4 obligation checkers.
pub(crate) mod m4_support;

/// Shared context extraction for the M3 calculus obligation checkers.
pub(crate) mod calc_support;

pub(crate) fn prime_power_rat(expr: &crate::ast::Expr) -> Option<crate::num::Rat> {
    let p = multisurd::eval_prime_power(expr, 0)?;
    p.frac_exps.is_empty().then_some(p.coeff)
}

pub(crate) fn constant_expr_surd(expr: &crate::ast::Expr) -> Option<crate::canon::surd::QuadSurd> {
    exact_eval::constant_expr_value(expr)
}

/// Obtain a floor bound on each magnitude and independently recompose
/// the reduced fraction. No power exceeds the original operand.
fn exact_nth_root_rat(value: &crate::num::Rat, degree: u32) -> Option<crate::num::Rat> {
    use crate::num::{Int, Rat};
    fn part(q: &Int, degree: u32) -> Option<Int> {
        let floor = q.floor_nth_root(degree)?;
        (floor.checked_pow(degree).ok()? == *q).then_some(floor)
    }
    if degree == 0 || value.is_negative() && degree.is_multiple_of(2) {
        return None;
    }
    let n = part(&value.numer().abs(), degree)?;
    let d = part(&value.denom(), degree)?;
    Rat::new(if value.is_negative() { n.neg_val() } else { n }, d).ok()
}

pub(crate) fn trans_const_eq_holds(left: &crate::ast::Expr, right: &crate::ast::Expr) -> bool {
    let mut diff_terms = Vec::new();
    push_signed_terms(left, 1, &mut diff_terms);
    push_signed_terms(right, -1, &mut diff_terms);
    let diff = crate::ast::Expr::add(diff_terms);
    eval::eval_diff_is_zero(left, right)
        || calc_deriv_equiv::equivalent_in_domain(left, right, &crate::ast::Domain::real())
        || exact_eval::constant_expr_value(left)
            .zip(exact_eval::constant_expr_value(right))
            .is_some_and(|(a, b)| a == b)
        || exp_subst_eval::substituted_exp_sum_zero(left, right)
        || exact_log_sum_sign(&diff) == Some(core::cmp::Ordering::Equal)
}

fn push_signed_terms(e: &crate::ast::Expr, sign: i64, out: &mut Vec<crate::ast::Expr>) {
    match e {
        crate::ast::Expr::Add(xs) => xs.iter().for_each(|x| push_signed_terms(x, sign, out)),
        other => out.push(if sign == 1 {
            other.clone()
        } else {
            crate::ast::Expr::mul(vec![crate::ast::Expr::int(-1), other.clone()])
        }),
    }
}
