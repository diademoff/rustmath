//! Route dispatchers for `v4.3.0` proof-carrying algebra certificates.

use crate::poly_gcd_q::check_poly_gcd_lcm_q;
use crate::schema::{BaseSet, CertExpr, Claim, Conclusion, Witness};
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
        _ => None,
    }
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
