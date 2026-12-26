//! Independent TCB claimed-answer extraction and critical-point cell-scan
//! verification for `param_v43_sys_deriv_verify`.
//!
//! Strict TCB boundary: independent polynomial, surd, and exact-eval verification only.
#![forbid(unsafe_code)]

use super::super::param_claim::Grid;
use super::super::{interval_roots, interval_scan, obligations::VerificationContext};
use super::num::certified_tcb_roots;
use crate::ast::{
    Answer, Confidence, Endpoint, Expr, MathConst, Obligation, Step, SymbolId, VerifyFailure,
};
use crate::canon::surd::QuadSurd;
use crate::poly::unipoly::UniPoly;

pub(super) fn mismatch_failure(obligation: &Obligation) -> VerifyFailure {
    match obligation {
        Obligation::NoSolutionProof => VerifyFailure::NoSolutionUnproved,
        Obligation::DomainFilter { .. } => VerifyFailure::InvalidConclusion,
        Obligation::ExprIdentity => VerifyFailure::NonZeroResidual,
        _ => VerifyFailure::IntervalSignMismatch,
    }
}

/// Checks if the claimed answer is strictly the single ray `(-inf, pi^2 / 2)`.
pub(super) fn is_claimed_neg_ray_pi_sq_half(
    answer: Option<&Answer>,
    obligation: &Obligation,
    param: &SymbolId,
) -> bool {
    let Some(Answer::IntervalSet { var, intervals }) = answer else {
        return false;
    };
    if var != param || !matches!(obligation, Obligation::IntervalSignProof) || intervals.len() != 1
    {
        return false;
    }
    let iv = &intervals[0];
    if !matches!(iv.lower().endpoint(), Endpoint::NegInf) || iv.upper().is_inclusive() {
        return false;
    }
    let Endpoint::Finite(hi_e) = iv.upper().endpoint() else {
        return false;
    };
    let expected = Expr::mul(vec![
        Expr::rat(1, 2),
        Expr::pow(Expr::Const(MathConst::Pi), Expr::int(2)),
    ]);
    super::super::eval::equivalent(hi_e, &expected)
}

pub(super) fn verify_oracle_against_claimed<F>(
    ctx: &VerificationContext<'_>,
    step: &Step,
    param: &SymbolId,
    param_is_int: bool,
    crit_polys: &[UniPoly],
    oracle: F,
) -> Result<Confidence, VerifyFailure>
where
    F: FnMut(&QuadSurd) -> Option<bool>,
{
    let fail = mismatch_failure(&step.obligation);
    let mut cuts = Vec::new();
    for poly in crit_polys {
        cuts.extend(certified_tcb_roots(poly).ok_or_else(|| fail.clone())?);
    }
    let cuts = interval_roots::sorted_critical(cuts).ok_or_else(|| fail.clone())?;
    if cuts.len() > 144 {
        return Err(fail);
    }
    let samples = interval_scan::cell_samples(&cuts).ok_or_else(|| fail.clone())?;
    Grid {
        cuts: &cuts,
        samples: &samples,
        integer: param_is_int,
    }
    .verify(ctx, step, param, "param_v43_sys_deriv_solve", oracle)
}
