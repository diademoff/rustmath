//! Independent TCB verification dispatch for extended trigonometric solving
//! (`v43_trig_ext`). Zero solver or canonicalizer imports.

#![forbid(unsafe_code)]

#[path = "v43_trig_ext_verify_box.rs"]
mod box_range;
#[path = "v43_trig_ext_verify_eq.rs"]
mod eq;
#[path = "v43_trig_ext_verify_ineq.rs"]
mod ineq;
#[path = "v43_trig_ext_verify_roots.rs"]
mod roots;
#[path = "v43_trig_ext_verify_scan.rs"]
mod scan;
#[path = "v43_trig_ext_verify_sys.rs"]
mod sys;
#[path = "v43_trig_ext_verify_util.rs"]
mod util;

use crate::ast::{Confidence, Step, VerifyFailure};

use super::obligations::VerificationContext;

/// Verifies periodic trigonometric equations (`Obligation::TrigEquationProof`).
pub(crate) fn check_trig_eq(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Option<Result<Confidence, VerifyFailure>> {
    eq::check_trig_eq(ctx, step)
}

/// Verifies periodic trigonometric inequalities (`Obligation::TrigInequalityProof`).
pub(crate) fn check_trig_ineq(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Option<Result<Confidence, VerifyFailure>> {
    ineq::check_trig_ineq(ctx, step)
}

/// Verifies trigonometric systems (`Obligation::NonlinearSystemProof`).
pub(crate) fn check_system(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Option<Result<Confidence, VerifyFailure>> {
    sys::check_system(ctx, step)
}

/// Verifies bounded/const-folded trigonometric `IntervalSet` conclusions (`Obligation::IntervalSignProof`).
pub(crate) fn check_interval(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Option<Result<Confidence, VerifyFailure>> {
    ineq::check_interval(ctx, step)
}

/// Verifies finite trigonometric `RootSet` conclusions (`Obligation::RootIsolation`).
pub(crate) fn check_roots(ctx: &VerificationContext<'_>, step: &Step) -> bool {
    roots::check_roots(ctx, step)
}

/// Verifies empty-set trigonometric conclusions (`Obligation::NoSolutionProof`).
pub(crate) fn check_no_solution(ctx: &VerificationContext<'_>, step: &Step) -> bool {
    roots::check_no_solution(ctx, step)
}
