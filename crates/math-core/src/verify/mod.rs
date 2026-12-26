//! Independent verification engine using only exact arithmetic.
mod abs_branch_verify;
mod alg_eq_v43_verify;
mod alg_systems_v43_verify;
mod algebraic_limits;
mod angle_ratios;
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
mod exact_eval;
mod exact_eval_int;
mod exact_eval_power;
mod exact_eval_reduce;
mod exact_eval_root;
mod exact_eval_trig;
mod exp_common_verify;
mod exp_eq_v43_verify;
mod exp_eq_verify;
mod exp_log_ext_verify;
mod exp_subst_common;
mod exp_subst_eval;
mod exp_subst_verify;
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
mod ineq_exp_log_ext_verify;
mod ineq_exp_subst_parse;
mod ineq_exp_subst_verify;
mod ineq_exp_v43_verify;
mod ineq_factored_verify;
mod ineq_log_atom_verify;
mod ineq_log_atom_verify_parse;
mod ineq_log_sum_parse;
mod ineq_log_sum_verify;
mod ineq_outer_log_verify;
mod ineq_poly_log_x_verify;
mod ineq_power_verify;
mod ineq_quad_exp_verify;
mod ineq_rad_ext_verify;
mod ineq_rad_pair_verify;
mod ineq_rad_val_verify;
mod ineq_shapes;
mod ineq_shapes_abs;
mod ineq_shapes_abs_rat;
mod ineq_shapes_exp;
mod ineq_shapes_rad;
mod ineq_surd_verify;
mod ineq_sys_verify;
mod ineq_trans_verify;
pub(crate) mod ineq_union_verify;
mod ineq_varbase_verify;
mod ineq_varbase_verify_ext;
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
mod log_eq_reduce_ext;
mod log_eq_reduce_verify;
mod log_normal;
mod log_power_verify;
mod matrix_step;
mod matrix_verify;
mod matrix_verify_core;
mod matrix_verify_eigen;
mod matrix_verify_eq;
mod matrix_verify_rank;
mod matrix_verify_vector;
mod matrix_verify_vector_compound;
pub(crate) mod monotone_eq_verify;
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
mod param_partition;
mod param_partition_1d;
mod param_verify;
mod poly_gcd_verify;
mod poly_ops_verify;
mod poly_sqrt_equiv;
mod power_product;
mod rad_eq_v43_verify;
mod radical_empty;
mod radical_imply;
mod radical_imply_ext;
mod radical_power_subst_verify;
mod rat_interval;
mod rational_eval;
mod root_check;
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
mod single_sqrt_rat_verify;
mod solution;
mod solution_alt;
mod solution_area;
mod solution_sym;
pub(crate) mod sos_quad_eq_verify;
mod sturm;
mod sum_step;
mod sym_exp_verify;
mod sym_surd;
mod sym_surd_check;
mod sym_surd_higher;
mod sym_surd_interval;
mod sym_surd_poly;
mod system_assumptions_bounds;
pub(crate) mod system_assumptions_verify;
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
pub(crate) use sturm::real_root_count as sturm_real_root_count;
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
pub(crate) mod calc_support {
    use super::obligations::VerificationContext;
    use crate::ast::{Answer, DivergenceKind, Expr, LimitDir, Step, SymbolId};
    pub(crate) type Ctx<'a> = VerificationContext<'a>;
    pub(crate) fn derivative_parts(ctx: &Ctx<'_>, step: &Step) -> Option<(Expr, SymbolId, u8)> {
        let node = if matches!(ctx.original_problem, Expr::Deriv { .. }) {
            ctx.original_problem
        } else {
            &step.before
        };
        match node {
            Expr::Deriv { body, var, order } => Some((
                body.as_ref().clone(),
                resolve_var(var.as_ref(), body, ctx)?,
                *order,
            )),
            other => Some((other.clone(), resolve_var(None, other, ctx)?, 1)),
        }
    }
    pub(crate) fn resolve_var(
        explicit: Option<&SymbolId>,
        body: &Expr,
        ctx: &Ctx<'_>,
    ) -> Option<SymbolId> {
        explicit
            .cloned()
            .or_else(|| ctx.target_var.cloned())
            .or_else(|| {
                let mut symbols = body.free_symbols();
                (symbols.len() == 1).then(|| symbols.pop_first()).flatten()
            })
    }
    pub(crate) fn integrand_parts(ctx: &Ctx<'_>, step: &Step) -> Option<(Expr, SymbolId)> {
        let expr = match ctx.original_problem {
            Expr::Integral { bounds: None, .. } => ctx.original_problem,
            _ => match &step.before {
                Expr::Integral { bounds: None, .. } => &step.before,
                other => other,
            },
        };
        match expr {
            Expr::Integral { body, var, .. } => {
                Some((body.as_ref().clone(), resolve_var(var.as_ref(), body, ctx)?))
            }
            other => Some((other.clone(), resolve_var(None, other, ctx)?)),
        }
    }
    pub(crate) fn witness_antiderivative(step: &Step) -> Option<Expr> {
        step.args.first().cloned()
    }
    /// True when the integrand is singular at `point`.
    pub(crate) fn endpoint_singular(body: &Expr, var: &crate::ast::SymbolId, point: &Expr) -> bool {
        super::numeric_eval::numeric_value(point).is_none_or(|value| {
            if matches!(super::numeric_eval::eval_at(body, var, value), Some(result) if result.abs() <= 1e7)
            {
                return false;
            }
            let sub = super::domain_check::substitute_expr(body, var, point);
            let norm = super::calc_deriv_equiv::normalize_real(&sub);
            !matches!(super::numeric_eval::numeric_value(&norm), Some(result) if result.abs() <= 1e7)
        })
    }
    /// Reads the primitive out of an `EvalBar` side when no witness is given.
    pub(crate) fn eval_bar_primitive(step: &Step) -> Option<Expr> {
        match (&step.before, &step.after) {
            (Expr::EvalBar { body, .. }, _) | (_, Expr::EvalBar { body, .. }) => {
                Some(body.as_ref().clone())
            }
            _ => None,
        }
    }
    pub(crate) struct LimitParts {
        pub(crate) body: Expr,
        pub(crate) var: SymbolId,
        pub(crate) point: Expr,
        pub(crate) dir: LimitDir,
    }
    pub(crate) fn limit_parts(ctx: &Ctx<'_>, step: &Step) -> Option<LimitParts> {
        let has_sum = |e: &Expr| -> bool {
            fn walk(n: &Expr) -> bool {
                matches!(n, Expr::Sum { .. }) || n.any_child(walk)
            }
            walk(e)
        };
        let expr = if matches!(ctx.original_problem, Expr::Limit { .. })
            && !(has_sum(ctx.original_problem)
                && matches!(step.before, Expr::Limit { .. })
                && !has_sum(&step.before))
        {
            ctx.original_problem
        } else if matches!(step.before, Expr::Limit { .. }) {
            &step.before
        } else {
            return None;
        };
        let Expr::Limit {
            body,
            var,
            point,
            dir,
        } = expr
        else {
            return None;
        };
        Some(LimitParts {
            body: body.as_ref().clone(),
            var: resolve_var(var.as_ref(), body, ctx)?,
            point: point.as_ref().clone(),
            dir: *dir,
        })
    }
    pub(crate) struct IntegralParts {
        pub(crate) body: Expr,
        pub(crate) var: SymbolId,
        pub(crate) lower: Expr,
        pub(crate) upper: Expr,
    }
    pub(crate) fn integral_parts(ctx: &Ctx<'_>, step: &Step) -> Option<IntegralParts> {
        let expr = match ctx.original_problem {
            Expr::Integral {
                bounds: Some(_), ..
            } => ctx.original_problem,
            _ => match &step.before {
                Expr::Integral {
                    bounds: Some(_), ..
                } => &step.before,
                _ => return None,
            },
        };
        let Expr::Integral {
            body,
            var,
            bounds: Some((lower, upper)),
        } = expr
        else {
            return None;
        };
        Some(IntegralParts {
            body: body.as_ref().clone(),
            var: resolve_var(var.as_ref(), body, ctx)?,
            lower: lower.as_ref().clone(),
            upper: upper.as_ref().clone(),
        })
    }
    pub(crate) enum IntegralClaim {
        Value(Expr),
        Diverges(DivergenceKind),
    }
    pub(crate) fn integral_claim(ctx: &Ctx<'_>, step: &Step) -> Option<IntegralClaim> {
        match ctx.answer {
            Some(Answer::Diverges { kind }) => Some(IntegralClaim::Diverges(*kind)),
            _ => Some(IntegralClaim::Value(step.after.clone())),
        }
    }
}

pub(crate) fn prime_power_rat(expr: &crate::ast::Expr) -> Option<crate::num::Rat> {
    let p = multisurd::eval_prime_power(expr, 0)?;
    p.frac_exps.is_empty().then_some(p.coeff)
}

pub(crate) fn constant_expr_surd(expr: &crate::ast::Expr) -> Option<crate::canon::surd::QuadSurd> {
    exact_eval::constant_expr_value(expr)
}

pub(crate) fn exact_nth_root_rat(value: &crate::num::Rat, degree: u32) -> Option<crate::num::Rat> {
    exact_eval_root::exact_rat_root(value, degree)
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
        || log_power_verify::substituted_log_power_zero(left, right)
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
