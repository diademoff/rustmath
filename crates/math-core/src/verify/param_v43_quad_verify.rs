//! Independent TCB verifier for `v4.3.0` parametric quadratic, polynomial,
//! rational, and 1D quantifier / cardinality / inclusion queries.
//!
//! Strict TCB boundary: zero `crate::engine`, `crate::canon::canon`, or
//! `crate::poly::factor` imports across this module and all its submodules.
#![forbid(unsafe_code)]

#[path = "param_v43_quad_verify_alg.rs"]
mod alg;
#[path = "param_v43_quad_verify_chart.rs"]
mod chart;
#[path = "param_v43_quad_verify_eval.rs"]
mod eval;
#[path = "param_v43_quad_verify_eval_crit.rs"]
mod eval_crit;
#[path = "param_v43_quad_verify_eval_extra.rs"]
mod eval_extra;
#[path = "param_v43_quad_verify_eval_node.rs"]
mod eval_node;
#[path = "param_v43_quad_verify_eval_range.rs"]
mod eval_range;
#[path = "param_v43_quad_verify_ir.rs"]
mod ir;
#[path = "param_v43_quad_verify_parse.rs"]
mod parse;
#[path = "param_v43_quad_verify_parse_2var.rs"]
mod parse_2var;
#[path = "param_v43_quad_verify_parse_body.rs"]
mod parse_body;
#[path = "param_v43_quad_verify_parse_dom.rs"]
mod parse_dom;
#[path = "param_v43_quad_verify_parse_sets.rs"]
mod parse_sets;
#[path = "param_v43_quad_verify_part_b.rs"]
mod part_b;
#[path = "param_v43_quad_verify_part_b_check.rs"]
mod part_b_check;
#[path = "param_v43_quad_verify_part_b_multi.rs"]
mod part_b_multi;
#[path = "param_v43_quad_verify_part_b_region.rs"]
mod part_b_region;
#[path = "param_v43_quad_verify_set.rs"]
mod set;
#[path = "param_v43_quad_verify_subst.rs"]
mod subst;
#[path = "param_v43_quad_verify_subst_qe.rs"]
mod subst_qe;
#[path = "param_v43_quad_verify_subst_trans.rs"]
mod subst_trans;
#[path = "param_v43_quad_verify_subst_trig.rs"]
mod subst_trig;

use crate::ast::{Confidence, Step, VerifyFailure};

use super::obligations::VerificationContext;

pub(crate) use part_b::{check_branch_interval, proves_branch_empty};

/// Independently verifies a Part A parametric quantifier/cardinality/inclusion
/// step or a Part B factored polynomial/rational parametric branch step.
pub(crate) fn check(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Option<Result<Confidence, VerifyFailure>> {
    if parse::is_part_a_problem(ctx.original_problem) {
        return Some(eval::verify_part_a(ctx, step));
    }
    part_b::verify_branch_step(ctx, step)
}
