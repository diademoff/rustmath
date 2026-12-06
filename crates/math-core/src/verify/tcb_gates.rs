//! Compact Trusted Computing Base (TCB) decision gates for core `verify` obligations.
//!
//! Kept deliberately small and dependency-free so every gate can be exhaustively
//! verified under bounded model checking (Kani) as well as invoked directly on
//! every step audited by `obligations` and `solution_sym`.

use crate::ast::{BaseSet, Confidence, Step, VerifyFailure};

/// Rejects any step when either side contains an unverifiable `Opaque` node.
pub(crate) fn opaque_guard_verdict(
    before_opaque: bool,
    after_opaque: bool,
) -> Option<VerifyFailure> {
    if before_opaque || after_opaque {
        Some(VerifyFailure::OpaqueNotVerifiable)
    } else {
        None
    }
}

/// Rejects any step whose `before` or `after` contains an unverifiable `Opaque` node.
pub(crate) fn check_opaque_guard(step: &Step) -> Option<VerifyFailure> {
    opaque_guard_verdict(step.before.contains_opaque(), step.after.contains_opaque())
}

/// Prevents a step tagged `Confidence::Proved` from passing when the obligation
/// checker only established `Confidence::Numeric`.
pub(crate) fn calc_gate(
    step: &Step,
    result: Result<Confidence, VerifyFailure>,
) -> Option<VerifyFailure> {
    match result {
        Err(failure) => Some(failure),
        Ok(Confidence::Numeric) if step.confidence == Confidence::Proved => {
            Some(VerifyFailure::FalseProvedDowngrade)
        }
        Ok(_) => None,
    }
}

/// Core soundness predicate for `EqScale`: a constant zero factor can never
/// be rescued by a forged domain constraint; a symbolic factor requires a guard.
pub(crate) fn eq_scale_factor_allowed(
    const_is_nonzero: Option<bool>,
    domain_covers_nonzero: bool,
) -> bool {
    match const_is_nonzero {
        Some(nonzero) => nonzero,
        None => domain_covers_nonzero,
    }
}

/// Structural degree, non-zero leading coefficient, and positive-multiplicity
/// gate for linear and quadratic `RootIsolation` checks.
pub(crate) fn root_isolation_shape_ok(
    degree: u8,
    max_coeff_degree: u32,
    lead_is_zero: bool,
    multiplicities: &[u8],
) -> bool {
    if lead_is_zero || max_coeff_degree > u32::from(degree) {
        return false;
    }
    if multiplicities.contains(&0) {
        return false;
    }
    let total: u32 = multiplicities.iter().map(|&m| u32::from(m)).sum();
    match degree {
        1 => multiplicities.len() == 1 && total == 1,
        2 => total == 2,
        _ => false,
    }
}

/// Constant-residual soundness gate for `NoSolutionProof`: `0 = 0` must never pass.
pub(crate) fn no_solution_constant_verdict(residual_is_zero: bool) -> Option<VerifyFailure> {
    if residual_is_zero {
        Some(VerifyFailure::NoSolutionUnproved)
    } else {
        None
    }
}

/// Real base-set consistency gate for `NoSolutionProof` (complex quadratics
/// always have roots by the fundamental theorem of algebra).
pub(crate) fn no_solution_base_set_allowed(active: BaseSet, claimed: Option<BaseSet>) -> bool {
    active == BaseSet::Real && claimed.is_none_or(|b| b == active)
}

/// Exact integer quadratic discriminant negativity check (`a != 0 && b^2 - 4ac < 0`).
pub(crate) fn quadratic_discriminant_negative_i64(a: i64, b: i64, c: i64) -> bool {
    if a == 0 {
        return false;
    }
    let a = i128::from(a);
    let b = i128::from(b);
    let c = i128::from(c);
    b.checked_mul(b)
        .and_then(|b2| {
            a.checked_mul(c)
                .and_then(|ac| ac.checked_mul(4))
                .and_then(|four_ac| b2.checked_sub(four_ac))
        })
        .is_some_and(|disc| disc < 0)
}
