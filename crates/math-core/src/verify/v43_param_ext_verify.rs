//! Independent verifier for `v43_param_ext` (Families D1-D4).
//!
//! Strict trusted-kernel isolation: verifies all parametric splits, branches,
//! optimization thresholds, and quantifier queries independently.
#![forbid(unsafe_code)]

#[path = "v43_param_ext_verify_match.rs"]
mod v43_param_ext_verify_match;
#[path = "v43_param_ext_verify_opt.rs"]
mod v43_param_ext_verify_opt;
#[path = "v43_param_ext_verify_opt_abs.rs"]
mod v43_param_ext_verify_opt_abs;
#[path = "v43_param_ext_verify_opt_exp.rs"]
mod v43_param_ext_verify_opt_exp;
#[path = "v43_param_ext_verify_opt_expr.rs"]
mod v43_param_ext_verify_opt_expr;
#[path = "v43_param_ext_verify_opt_vieta.rs"]
mod v43_param_ext_verify_opt_vieta;
#[path = "v43_param_ext_verify_parta.rs"]
mod v43_param_ext_verify_parta;
#[path = "v43_param_ext_verify_parta_exp.rs"]
mod v43_param_ext_verify_parta_exp;
#[path = "v43_param_ext_verify_parta_log.rs"]
mod v43_param_ext_verify_parta_log;
#[path = "v43_param_ext_verify_parta_misc.rs"]
mod v43_param_ext_verify_parta_misc;
#[path = "v43_param_ext_verify_parta_trig.rs"]
mod v43_param_ext_verify_parta_trig;
#[path = "v43_param_ext_verify_quant.rs"]
mod v43_param_ext_verify_quant;
#[path = "v43_param_ext_verify_quant_exp.rs"]
mod v43_param_ext_verify_quant_exp;
#[path = "v43_param_ext_verify_quant_exp_sym.rs"]
mod v43_param_ext_verify_quant_exp_sym;
#[path = "v43_param_ext_verify_quant_ext.rs"]
mod v43_param_ext_verify_quant_ext;
#[path = "v43_param_ext_verify_quant_inter.rs"]
mod v43_param_ext_verify_quant_inter;
#[path = "v43_param_ext_verify_quant_range.rs"]
mod v43_param_ext_verify_quant_range;
#[path = "v43_param_ext_verify_quant_ray.rs"]
mod v43_param_ext_verify_quant_ray;
#[path = "v43_param_ext_verify_quant_set.rs"]
mod v43_param_ext_verify_quant_set;
#[path = "v43_param_ext_verify_quant_trig.rs"]
mod v43_param_ext_verify_quant_trig;
#[path = "v43_param_ext_verify_quant_trig_bnd.rs"]
mod v43_param_ext_verify_quant_trig_bnd;
#[path = "v43_param_ext_verify_quant_trig_card.rs"]
mod v43_param_ext_verify_quant_trig_card;
#[path = "v43_param_ext_verify_quant_trig_lin.rs"]
mod v43_param_ext_verify_quant_trig_lin;
#[path = "v43_param_ext_verify_sys.rs"]
mod v43_param_ext_verify_sys;
#[path = "v43_param_ext_verify_sys_quad.rs"]
mod v43_param_ext_verify_sys_quad;
#[path = "v43_param_ext_verify_util.rs"]
mod v43_param_ext_verify_util;

use crate::ast::{ConditionalBranch, Confidence, Step, VerifyFailure};

use super::obligations::VerificationContext;

const EXT_RULES: &[&str] = &[
    "param_v43_quad_split",
    "param_v43_quad_case",
    "param_v43_trans_uniform",
    "param_v43_sys_deriv_solve",
    "param_v43_sys_deriv_expr",
];

/// Independent step verifier for `v43_param_ext` solutions (D1-D4).
pub(crate) fn check(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Option<Result<Confidence, VerifyFailure>> {
    if !EXT_RULES.contains(&step.rule.as_str()) {
        return None;
    }
    v43_param_ext_verify_sys::check_step(ctx, step)
        .or_else(|| v43_param_ext_verify_opt::check_step(ctx, step))
        .or_else(|| v43_param_ext_verify_quant::check_step(ctx, step))
        .or_else(|| v43_param_ext_verify_parta::check_step(ctx, step))
}

/// Independent branch-answer verifier for `v43_param_ext` conditional branches.
pub(crate) fn check_branch_answer(
    ctx: &VerificationContext<'_>,
    branch: &ConditionalBranch,
) -> Option<Option<VerifyFailure>> {
    v43_param_ext_verify_sys::check_branch_answer(ctx, branch)
        .or_else(|| v43_param_ext_verify_opt::check_branch_answer(ctx, branch))
        .or_else(|| v43_param_ext_verify_parta::check_branch_answer(ctx, branch))
}

pub(super) fn is_trig_split(problem: &crate::ast::Expr, var: &crate::ast::SymbolId) -> bool {
    v43_param_ext_verify_parta::detect_param(problem, var).is_some_and(|param| {
        v43_param_ext_verify_parta_trig::is_parta_trig_problem(problem, var, &param)
    })
}
