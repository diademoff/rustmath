//! Route dispatchers for `v4.3.0` proof-carrying algebra certificates.

use crate::poly_gcd_q::check_poly_gcd_lcm_q;
use crate::schema::{BaseSet, CertExpr, Claim, Conclusion, Witness};
use crate::sym_exp_q::check_sym_exp_identity_q;
use crate::{Budget, CertError, Verdict};

pub(crate) fn dispatch_v43_route(
    claim: &Claim,
    witness: &Witness,
    budget: &Budget,
) -> Option<Result<Verdict, CertError>> {
    match (&claim.conclusion, witness) {
        (Conclusion::PolyGcdLcmValue { .. }, Witness::PolyGcdLcmQ { .. }) => {
            Some(verify_poly_gcd_lcm_route(claim, witness, budget))
        }
        (Conclusion::SymExpIdentity { .. }, Witness::SymExpIdentityQ { .. }) => {
            Some(verify_sym_exp_route(claim, witness, budget))
        }
        _ => None,
    }
}

fn verify_sym_exp_route(
    claim: &Claim,
    witness: &Witness,
    budget: &Budget,
) -> Result<Verdict, CertError> {
    let (Conclusion::SymExpIdentity { lhs, rhs }, Witness::SymExpIdentityQ { terms }) =
        (&claim.conclusion, witness)
    else {
        return Err(CertError::RouteMismatch);
    };
    if !matches!(claim.base_set, BaseSet::Reals) {
        return Err(CertError::UnsupportedBaseSet);
    }
    crate::guards::require_closed_constant_claim(claim)?;
    let CertExpr::SymExpIdentityProblem {
        lhs: prob_lhs,
        rhs: prob_rhs,
    } = &claim.problem
    else {
        return Err(CertError::ProblemConclusionMismatch);
    };
    if prob_lhs != lhs || prob_rhs != rhs {
        return Err(CertError::ProblemConclusionMismatch);
    }
    check_sym_exp_identity_q(lhs, rhs, terms, budget)?;
    Ok(Verdict::Accepted)
}

fn verify_poly_gcd_lcm_route(
    claim: &Claim,
    witness: &Witness,
    budget: &Budget,
) -> Result<Verdict, CertError> {
    let (
        Conclusion::PolyGcdLcmValue { coeffs },
        Witness::PolyGcdLcmQ {
            cofactor_a,
            cofactor_b,
            bezout_u,
            bezout_v,
        },
    ) = (&claim.conclusion, witness)
    else {
        return Err(CertError::RouteMismatch);
    };
    if !matches!(claim.base_set, BaseSet::Rationals | BaseSet::Reals) {
        return Err(CertError::UnsupportedBaseSet);
    }
    crate::guards::require_closed_constant_claim(claim)?;
    let CertExpr::PolyGcdLcm {
        is_gcd,
        left,
        right,
    } = &claim.problem
    else {
        return Err(CertError::ProblemConclusionMismatch);
    };
    check_poly_gcd_lcm_q(
        *is_gcd, left, right, coeffs, cofactor_a, cofactor_b, bezout_u, bezout_v, budget,
    )?;
    Ok(Verdict::Accepted)
}
