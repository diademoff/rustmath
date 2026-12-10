//! Independent verification engine using only exact arithmetic.
mod branch_ineq;
mod branch_ineq_helpers;
mod calc_step;
mod calc_step_limit;
mod calc_step_support;
mod calc_verify;
mod calc_verify_ext;
mod chain_equiv;
mod comb_verify;
mod complex_verify;
mod complex_verify_core;
mod complex_verify_polar;
mod conic_classify;
mod conic_classify_helpers;
mod conic_verify;
mod conic_verify_geom;
mod decomp_verify;
mod detail;
mod diagnostics;
mod diff;
mod diff_outer;
mod domain_check;
mod domain_check_const;
mod domain_check_imply;
mod domain_check_m3;
mod domain_filter;
mod domain_filter_log;
mod domain_filter_log_ext;
mod domain_filter_log_quad;
mod domain_filter_sym;
mod eval;
mod exact_eval;
mod exact_eval_power;
mod exact_eval_reduce;
mod exact_eval_root;
mod filter_cert;
mod func_verify;
mod func_verify_samples;
mod ineq_quad_exp_verify;
mod ineq_shapes;
mod ineq_shapes_abs;
mod ineq_sys_verify;
mod ineq_trans_verify;
mod ineq_verify;
mod interval_roots;
mod interval_scan;
mod laplace_table;
mod laplace_verify;
mod limit_infinity;
mod limit_infinity_class;
mod limit_infinity_radical;
mod limit_taylor;
mod matrix_step;
mod matrix_verify;
mod matrix_verify_core;
mod matrix_verify_eigen;
mod matrix_verify_vector;
mod nonlinear_sys_verify;
mod number_theory;
mod numeric_eval;
mod numeric_interval;
mod numeric_scan;
mod obligations;
mod obligations_check;
mod ode_completeness;
mod ode_step;
mod ode_step_exp;
mod ode_step_linear;
mod ode_step_support;
mod ode_system_verify;
mod ode_verify;
mod param_partition;
mod param_verify;
mod rat_interval;
mod rational_eval;
mod root_check;
mod series_conv_tests;
mod series_convergence;
mod series_sums;
mod series_verify;
mod solution;
mod solution_alt;
mod solution_area;
mod solution_sym;
mod sturm;
mod sum_step;
mod sym_surd;
mod sym_surd_check;
mod system_verify;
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
mod trig_equiv_norm;
mod trig_equiv_radicals;
pub(crate) use chain_equiv::is_no_op;
pub use diagnostics::dump_failure;
#[cfg(kani)]
pub(crate) use domain_check::constraint_kind_implies;
pub(crate) use domain_check::violated_constraint;
pub(crate) use exact_eval::eval_at_point;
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
            !matches!(super::numeric_eval::eval_at(body, var, value), Some(result) if result.abs() <= 1e7)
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
        let expr = if matches!(ctx.original_problem, Expr::Limit { .. }) {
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
