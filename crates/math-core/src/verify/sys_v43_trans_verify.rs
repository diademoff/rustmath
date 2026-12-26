//! Independent TCB verifier for v4.3.0 transcendental, radical, symmetric,
//! constrained, integer-domain, and progression system routes.
//!
//! Zero solver, canonicalizer, or polynomial-factorizer imports: independently
//! verifies equation/inequality residuals, intrinsic domain guards, integer
//! membership, and proof-carrying subproof/box/Sturm completeness.
#![forbid(unsafe_code)]

use crate::ast::{BaseSet, Confidence, Expr, Step, StepKind, VerifyFailure};

use super::obligations::VerificationContext;

#[path = "sys_v43_constrained_verify.rs"]
mod constrained_v;
#[path = "sys_v43_eval_verify.rs"]
mod eval_v;
#[path = "sys_v43_gp_chain_verify.rs"]
mod gp_chain_v;
#[path = "sys_v43_gp_verify.rs"]
mod gp_v;
#[path = "sys_v43_int_box_verify.rs"]
mod int_box_v;
#[path = "sys_v43_int_div_verify.rs"]
mod int_div_v;
#[path = "sys_v43_int_spec_verify.rs"]
mod int_spec_v;
#[path = "sys_v43_log_exp_verify_comp.rs"]
mod log_exp_comp_v;
#[path = "sys_v43_log_exp_verify_ext.rs"]
mod log_exp_ext_v;
#[path = "sys_v43_log_exp_verify.rs"]
mod log_exp_v;
#[path = "sys_v43_match_verify.rs"]
mod match_v;
#[path = "sys_v43_rad_atoms_verify.rs"]
mod rad_atoms_v;
#[path = "sys_v43_rad_sym_verify.rs"]
mod rad_sym_v;
#[path = "sys_v43_sos_verify.rs"]
mod sos_v;
#[path = "sys_v43_sym_verify.rs"]
mod sym_v;

/// Independently checks a `sys_v43_*` conclusion step for `NonlinearSystemProof`,
/// `RootIsolation`, or `NoSolutionProof`.
pub(super) fn check(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Option<Result<Confidence, VerifyFailure>> {
    let rule = step.rule.as_str();
    if !rule.starts_with("sys_v43_") {
        return None;
    }
    let Expr::System(items) = ctx.original_problem else {
        return Some(Err(VerifyFailure::NonlinearTupleMismatch));
    };
    if ctx.active_domain.base_set != BaseSet::Real || step.kind != StepKind::Conclusion {
        return Some(Err(VerifyFailure::NonlinearTupleMismatch));
    }
    let ok = match rule {
        "sys_v43_log_exp_atoms" => log_exp_v::verify_atoms(ctx, step, items),
        "sys_v43_log_exp_elim" => log_exp_ext_v::verify_elim(ctx, step, items),
        "sys_v43_log_exp_varbase" => log_exp_ext_v::verify_varbase(ctx, step, items),
        "sys_v43_log_exp_powlog" => log_exp_comp_v::verify_powlog(ctx, step, items),
        "sys_v43_log_exp_composite" => log_exp_comp_v::verify_composite(ctx, step, items),
        "sys_v43_rad_univar" => rad_sym_v::verify_rad_univar(ctx, step, items),
        "sys_v43_rad_iso" => rad_sym_v::verify_rad_iso(ctx, step, items),
        "sys_v43_rad_two_atom" => rad_atoms_v::verify_rad_two_atom(ctx, step, items),
        "sys_v43_rad_product" => rad_sym_v::verify_rad_product(ctx, step, items),
        "sys_v43_sym_diff" => sym_v::verify_sym_diff(ctx, step, items),
        "sys_v43_sym_cyclic_cubic" => sym_v::verify_cyclic_cubic(ctx, step, items),
        "sys_v43_sym_sos" => sos_v::verify_sym_sos(ctx, step, items),
        "sys_v43_sos_ineq" => sos_v::verify_sos_ineq(ctx, step, items),
        "sys_v43_side_ineq" => constrained_v::verify_side_ineq(ctx, step, items),
        "sys_v43_int_interval" => constrained_v::verify_int_interval(ctx, step, items),
        "sys_v43_int_box" => constrained_v::verify_int_box(ctx, step, items),
        "sys_v43_gp_monomial" => gp_v::verify_gp_monomial(ctx, items),
        "sys_v43_ap_sum" => gp_v::verify_ap_sum(ctx, items),
        "sys_v43_gp_chain" => gp_chain_v::verify_gp_chain(ctx, items),
        _ => return None,
    };
    Some(if ok {
        Ok(Confidence::Proved)
    } else {
        Err(VerifyFailure::NonlinearTupleMismatch)
    })
}
