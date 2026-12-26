//! Independent TCB Part A critical-point cell scan and exact claimed-answer
//! point-set equality verifier.
//!
//! Strict TCB boundary: zero `engine`, `canon::canon`, or `poly::factor` imports.
#![forbid(unsafe_code)]

use super::super::obligations::VerificationContext;
use super::super::param_claim::Grid;
use super::super::{interval_roots, interval_scan};
use super::alg::certified_tcb_roots;
use super::eval_crit::collect_vnode_crit;
use super::eval_node::eval_vtask_at;
use super::parse::parse_vtask_tcb;
use crate::ast::{Confidence, Step, VerifyFailure};

/// Independently verifies a Part A parametric quantifier/cardinality/inclusion conclusion step.
pub(super) fn verify_part_a(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Result<Confidence, VerifyFailure> {
    let fail = VerifyFailure::IntervalSignMismatch;
    let task = parse_vtask_tcb(ctx.original_problem).ok_or_else(|| fail.clone())?;
    let mut crit_polys = Vec::new();
    task.param_dom
        .parameter_cuts(&mut crit_polys)
        .ok_or_else(|| fail.clone())?;
    collect_vnode_crit(&task.node, &mut crit_polys).ok_or_else(|| fail.clone())?;
    let mut crit = Vec::new();
    for poly in &crit_polys {
        crit.extend(certified_tcb_roots(poly).ok_or_else(|| fail.clone())?);
    }
    let crit = interval_roots::sorted_critical(crit).ok_or_else(|| fail.clone())?;
    if crit.len() > 128 {
        return Err(fail);
    }
    let probes = interval_scan::cell_samples(&crit).ok_or_else(|| fail.clone())?;
    Grid {
        cuts: &crit,
        samples: &probes,
        integer: false,
    }
    .verify(ctx, step, &task.param, "param_v43_quad_solve", |p| {
        eval_vtask_at(&task, p)
    })
}
