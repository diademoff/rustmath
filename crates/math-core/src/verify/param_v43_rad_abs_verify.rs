//! Independent TCB verifier for v4.3.0 parametric radical and absolute-value
//! queries (Part B) and case-split problems (Part A).
//!
//! Strictly TCB-isolated: relies exclusively on exact arithmetic, polynomials,
//! Sturm root counting, and verification primitives inside this module tree.
#![forbid(unsafe_code)]

#[path = "param_v43_rad_abs_verify_bipoly.rs"]
mod bipoly;
#[path = "param_v43_rad_abs_verify_crit.rs"]
mod crit;
#[path = "param_v43_rad_abs_verify_crit_rad.rs"]
mod crit_rad;
#[path = "param_v43_rad_abs_verify_eval_poly.rs"]
mod eval_poly;
#[path = "param_v43_rad_abs_verify_eval_rad.rs"]
mod eval_rad;
#[path = "param_v43_rad_abs_verify_eval_x.rs"]
mod eval_x;
#[path = "param_v43_rad_abs_verify_ir.rs"]
mod ir;
#[path = "param_v43_rad_abs_verify_num.rs"]
mod num;
#[path = "param_v43_rad_abs_verify_parse.rs"]
mod parse;
#[path = "param_v43_rad_abs_verify_parse_2d.rs"]
mod parse_2d;
#[path = "param_v43_rad_abs_verify_parse_2d_ext.rs"]
mod parse_2d_ext;
#[path = "param_v43_rad_abs_verify_parse_expr.rs"]
mod parse_expr;
#[path = "param_v43_rad_abs_verify_parse_set.rs"]
mod parse_set;
#[path = "param_v43_rad_abs_verify_query.rs"]
mod query;
#[path = "param_v43_rad_abs_verify_split.rs"]
mod split;
#[path = "param_v43_rad_abs_verify_split_eval.rs"]
mod split_eval;

use crate::ast::{ConditionalBranch, Confidence, Step, VerifyFailure};

use super::obligations::VerificationContext;

/// Independently verifies a step emitted by the parametric radical/abs solver.
/// Returns `None` for steps outside this verifier's rule family.
pub(crate) fn check_step(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Option<Result<Confidence, VerifyFailure>> {
    match step.rule.as_str() {
        "param_rad_abs_query" => Some(query::verify_part_b_query(ctx, step)),
        "param_rad_abs_case_split" => Some(split::verify_part_a_case_split(ctx, step)),
        "param_rad_abs_branch" => Some(split::verify_part_a_branch_step(ctx, step)),
        "param_rad_abs_odd_root" => Some(split::verify_odd_root(ctx, step)),
        _ => None,
    }
}

/// Independently verifies a `ConditionalBranch` answer for parametric radical/abs branches.
/// Returns `None` when the branch does not belong to this rule family.
#[allow(dead_code)]
pub(crate) fn check_branch_answer(
    ctx: &VerificationContext<'_>,
    branch: &ConditionalBranch,
) -> Option<Option<VerifyFailure>> {
    let is_ours = branch
        .steps
        .last()
        .is_some_and(|s| s.rule.as_str() == "param_rad_abs_branch");
    if !is_ours {
        return None;
    }
    Some(split::verify_part_a_branch_answer(ctx).err())
}

/// Recover the operator of the actual radical relation inside a guarded system.
pub(super) fn split_operator(
    problem: &crate::ast::Expr,
    var: &crate::ast::SymbolId,
) -> Option<crate::ast::RelOp> {
    Some(split_eval::parse_split_task(problem, var)?.rel.op)
}
