//! Top-level certificate replay and fail-closed contract validation.

use crate::calc_q::{check_poly_antideriv_q, check_poly_definite_q, check_poly_deriv_q};
use crate::guards::{check_claim_structure, check_domain_exclusions};
use crate::ineq_q::check_poly_ineq_q;
use crate::json_guard::reject_duplicate_json_keys;
use crate::linear_q::check_linear_system_q;
use crate::param_q::check_parametric_linear_q;
use crate::poly_q::{
    check_poly_div_q, check_poly_identity_q, check_poly_root_set_q, check_rational_cancel_q,
};
use crate::routes_ext::dispatch_ext_route;
use crate::schema::{
    BaseSet, CertExpr, CertInterval, CertificateEnvelope, Claim, Completeness, Conclusion,
    RootFactor, Witness,
};
use crate::{Budget, CertError, Verdict};

/// Supported envelope format version.
pub const CERT_VERSION: u32 = 1;

/// Parses and verifies a JSON certificate against an independently supplied `expected_claim`.
pub fn verify_certificate_json(
    json: &str,
    expected_claim: &Claim,
    budget: &Budget,
) -> Result<Verdict, CertError> {
    reject_duplicate_json_keys(json)?;
    if !json.trim_start().starts_with('{') {
        return Err(CertError::MalformedEnvelope("expected_object"));
    }
    let envelope: CertificateEnvelope = serde_json::from_str(json)
        .map_err(|_| CertError::MalformedEnvelope("invalid_certificate_schema"))?;
    verify_certificate(&envelope, expected_claim, budget)
}

/// Verifies a parsed [`CertificateEnvelope`] against an independently supplied `expected_claim`.
pub fn verify_certificate(
    envelope: &CertificateEnvelope,
    expected_claim: &Claim,
    budget: &Budget,
) -> Result<Verdict, CertError> {
    if envelope.version != CERT_VERSION {
        return Err(CertError::UnsupportedVersion(envelope.version));
    }
    check_claim_structure(&envelope.claim, expected_claim, budget)?;
    check_domain_exclusions(&envelope.claim)?;
    dispatch_route(&envelope.claim, &envelope.witness, budget)
}

fn dispatch_route(claim: &Claim, witness: &Witness, budget: &Budget) -> Result<Verdict, CertError> {
    if let CertExpr::SchoolAlgebra { equation } = &claim.problem {
        return crate::school_algebra::verify(*equation, claim, witness, budget);
    }
    match (&claim.conclusion, witness) {
        (Conclusion::Identity { lhs, rhs }, Witness::PolyIdentityQ { coeffs }) => {
            verify_poly_identity_route(claim, lhs, rhs, coeffs, budget)
        }
        (
            Conclusion::Identity { lhs, rhs },
            Witness::RationalCancelQ {
                denom_coeffs,
                quotient_coeffs,
            },
        ) => verify_rational_cancel_route(claim, lhs, rhs, denom_coeffs, quotient_coeffs, budget),
        (Conclusion::RootSet { roots }, Witness::PolyRootSetQ { leading, factors }) => {
            verify_poly_root_set_route(claim, roots, leading, factors, budget)
        }
        (Conclusion::LinearSolution { values }, Witness::LinearSystemQ { inverse }) => {
            verify_linear_system_route(claim, values, inverse, budget)
        }
        (
            Conclusion::IntervalSet { intervals },
            Witness::PolySignIntervalQ { leading, factors },
        ) => verify_poly_ineq_route(claim, intervals, leading, factors, budget),
        (Conclusion::ParametricLinear { .. }, Witness::ParametricLinearQ { .. }) => {
            verify_parametric_linear_route(claim, witness, budget)
        }
        (Conclusion::PolyDivision { .. }, Witness::PolyDivQ { .. }) => {
            verify_poly_div_route(claim, witness, budget)
        }
        (Conclusion::PolyDerivative { .. }, Witness::PolyDerivQ { .. }) => {
            verify_poly_deriv_route(claim, witness, budget)
        }
        (
            Conclusion::PolyAntiderivative { .. } | Conclusion::PolyDefiniteIntegral { .. },
            Witness::PolyIntegralQ { .. },
        ) => verify_poly_integral_route(claim, witness, budget),
        (Conclusion::RootSet { .. }, Witness::SubstitutionOnly { .. }) => {
            if claim.completeness == Completeness::Complete {
                return Err(CertError::CompletenessUnproved);
            }
            Err(CertError::UnsupportedRoute)
        }
        (Conclusion::CaseSplit { branches }, Witness::CasePartition { covered_params }) => {
            check_case_partition(branches, covered_params)
        }
        _ => dispatch_ext_route(claim, witness, budget).unwrap_or(Err(CertError::RouteMismatch)),
    }
}

fn verify_poly_identity_route(
    claim: &Claim,
    lhs: &CertExpr,
    rhs: &CertExpr,
    coeffs: &[crate::rat::CertRat],
    budget: &Budget,
) -> Result<Verdict, CertError> {
    if claim.base_set != BaseSet::Rationals {
        return Err(CertError::UnsupportedBaseSet);
    }
    if !claim.assumptions.is_empty() || !claim.domain_restrictions.is_empty() {
        return Err(CertError::UnexpectedSideConditions);
    }
    let [var] = claim.targets.as_slice() else {
        return Err(CertError::InvalidTargetArity);
    };
    let CertExpr::Eq {
        lhs: prob_lhs,
        rhs: prob_rhs,
    } = &claim.problem
    else {
        return Err(CertError::ProblemConclusionMismatch);
    };
    if prob_lhs.as_ref() != lhs || prob_rhs.as_ref() != rhs {
        return Err(CertError::ProblemConclusionMismatch);
    }
    check_poly_identity_q(lhs, rhs, var, coeffs, budget)?;
    Ok(Verdict::Accepted)
}

fn verify_rational_cancel_route(
    claim: &Claim,
    lhs: &CertExpr,
    rhs: &CertExpr,
    denom_coeffs: &[crate::rat::CertRat],
    quotient_coeffs: &[crate::rat::CertRat],
    budget: &Budget,
) -> Result<Verdict, CertError> {
    if !matches!(
        claim.base_set,
        BaseSet::Rationals | BaseSet::Reals | BaseSet::Complex
    ) {
        return Err(CertError::UnsupportedBaseSet);
    }
    if !claim.assumptions.is_empty() {
        return Err(CertError::UnexpectedSideConditions);
    }
    let [var] = claim.targets.as_slice() else {
        return Err(CertError::InvalidTargetArity);
    };
    let CertExpr::Eq {
        lhs: prob_lhs,
        rhs: prob_rhs,
    } = &claim.problem
    else {
        return Err(CertError::ProblemConclusionMismatch);
    };
    if prob_lhs.as_ref() != lhs || prob_rhs.as_ref() != rhs {
        return Err(CertError::ProblemConclusionMismatch);
    }
    let CertExpr::Div { num, den } = lhs else {
        return Err(CertError::ProblemConclusionMismatch);
    };
    check_rational_cancel_q(num, den, rhs, var, denom_coeffs, quotient_coeffs, budget)?;
    Ok(Verdict::Accepted)
}

fn verify_poly_root_set_route(
    claim: &Claim,
    roots: &[crate::rat::CertRat],
    leading: &crate::rat::CertRat,
    factors: &[RootFactor],
    budget: &Budget,
) -> Result<Verdict, CertError> {
    if !matches!(
        claim.base_set,
        BaseSet::Rationals | BaseSet::Reals | BaseSet::Complex
    ) {
        return Err(CertError::UnsupportedBaseSet);
    }
    if !claim.assumptions.is_empty() || !claim.domain_restrictions.is_empty() {
        return Err(CertError::UnexpectedSideConditions);
    }
    let [var] = claim.targets.as_slice() else {
        return Err(CertError::InvalidTargetArity);
    };
    let CertExpr::Eq { lhs, rhs } = &claim.problem else {
        return Err(CertError::ProblemConclusionMismatch);
    };
    check_poly_root_set_q(lhs, rhs, var, roots, leading, factors, budget)?;
    Ok(Verdict::Accepted)
}

fn verify_linear_system_route(
    claim: &Claim,
    values: &[crate::rat::CertRat],
    inverse: &[Vec<crate::rat::CertRat>],
    budget: &Budget,
) -> Result<Verdict, CertError> {
    if !matches!(
        claim.base_set,
        BaseSet::Rationals | BaseSet::Reals | BaseSet::Complex
    ) {
        return Err(CertError::UnsupportedBaseSet);
    }
    if !claim.assumptions.is_empty() || !claim.domain_restrictions.is_empty() {
        return Err(CertError::UnexpectedSideConditions);
    }
    let CertExpr::System { equations } = &claim.problem else {
        return Err(CertError::ProblemConclusionMismatch);
    };
    check_linear_system_q(equations, &claim.targets, values, inverse, budget)?;
    Ok(Verdict::Accepted)
}

fn verify_poly_ineq_route(
    claim: &Claim,
    intervals: &[CertInterval],
    leading: &crate::rat::CertRat,
    factors: &[RootFactor],
    budget: &Budget,
) -> Result<Verdict, CertError> {
    if !matches!(claim.base_set, BaseSet::Rationals | BaseSet::Reals) {
        return Err(CertError::UnsupportedBaseSet);
    }
    if !claim.assumptions.is_empty() || !claim.domain_restrictions.is_empty() {
        return Err(CertError::UnexpectedSideConditions);
    }
    let [var] = claim.targets.as_slice() else {
        return Err(CertError::InvalidTargetArity);
    };
    let CertExpr::Ineq { rel, lhs, rhs } = &claim.problem else {
        return Err(CertError::ProblemConclusionMismatch);
    };
    check_poly_ineq_q(*rel, lhs, rhs, var, intervals, leading, factors, budget)?;
    Ok(Verdict::Accepted)
}

fn verify_parametric_linear_route(
    claim: &Claim,
    witness: &Witness,
    budget: &Budget,
) -> Result<Verdict, CertError> {
    let (
        Conclusion::ParametricLinear {
            param,
            generic_root,
            exceptional,
        },
        Witness::ParametricLinearQ {
            a_leading,
            a_factors,
            d_cofactor,
        },
    ) = (&claim.conclusion, witness)
    else {
        return Err(CertError::RouteMismatch);
    };
    if !matches!(
        claim.base_set,
        BaseSet::Rationals | BaseSet::Reals | BaseSet::Complex
    ) {
        return Err(CertError::UnsupportedBaseSet);
    }
    if !claim.assumptions.is_empty() || !claim.domain_restrictions.is_empty() {
        return Err(CertError::UnexpectedSideConditions);
    }
    let [var] = claim.targets.as_slice() else {
        return Err(CertError::InvalidTargetArity);
    };
    let CertExpr::Eq { lhs, rhs } = &claim.problem else {
        return Err(CertError::ProblemConclusionMismatch);
    };
    check_parametric_linear_q(
        lhs,
        rhs,
        var,
        param,
        generic_root,
        exceptional,
        a_leading,
        a_factors,
        d_cofactor,
        budget,
    )?;
    Ok(Verdict::Accepted)
}

fn verify_poly_div_route(
    claim: &Claim,
    witness: &Witness,
    budget: &Budget,
) -> Result<Verdict, CertError> {
    let (
        Conclusion::PolyDivision {
            quotient,
            remainder,
        },
        Witness::PolyDivQ {
            divisor_coeffs,
            quotient_coeffs,
            remainder_coeffs,
        },
    ) = (&claim.conclusion, witness)
    else {
        return Err(CertError::RouteMismatch);
    };
    if !matches!(
        claim.base_set,
        BaseSet::Rationals | BaseSet::Reals | BaseSet::Complex
    ) {
        return Err(CertError::UnsupportedBaseSet);
    }
    if !claim.assumptions.is_empty() {
        return Err(CertError::UnexpectedSideConditions);
    }
    let [var] = claim.targets.as_slice() else {
        return Err(CertError::InvalidTargetArity);
    };
    let CertExpr::Div { num, den } = &claim.problem else {
        return Err(CertError::ProblemConclusionMismatch);
    };
    check_poly_div_q(
        num,
        den,
        quotient,
        remainder,
        var,
        divisor_coeffs,
        quotient_coeffs,
        remainder_coeffs,
        budget,
    )?;
    Ok(Verdict::Accepted)
}

fn verify_poly_deriv_route(
    claim: &Claim,
    witness: &Witness,
    budget: &Budget,
) -> Result<Verdict, CertError> {
    let (
        Conclusion::PolyDerivative { order, derivative },
        Witness::PolyDerivQ {
            input_coeffs,
            deriv_coeffs,
        },
    ) = (&claim.conclusion, witness)
    else {
        return Err(CertError::RouteMismatch);
    };
    if !matches!(
        claim.base_set,
        BaseSet::Rationals | BaseSet::Reals | BaseSet::Complex
    ) {
        return Err(CertError::UnsupportedBaseSet);
    }
    if !claim.assumptions.is_empty() || !claim.domain_restrictions.is_empty() {
        return Err(CertError::UnexpectedSideConditions);
    }
    let [var] = claim.targets.as_slice() else {
        return Err(CertError::InvalidTargetArity);
    };
    check_poly_deriv_q(
        *order,
        &claim.problem,
        derivative,
        var,
        input_coeffs,
        deriv_coeffs,
        budget,
    )?;
    Ok(Verdict::Accepted)
}

fn verify_poly_integral_route(
    claim: &Claim,
    witness: &Witness,
    budget: &Budget,
) -> Result<Verdict, CertError> {
    let Witness::PolyIntegralQ {
        integrand_coeffs,
        antideriv_coeffs,
    } = witness
    else {
        return Err(CertError::RouteMismatch);
    };
    if !matches!(claim.base_set, BaseSet::Rationals | BaseSet::Reals) {
        return Err(CertError::UnsupportedBaseSet);
    }
    if !claim.assumptions.is_empty() || !claim.domain_restrictions.is_empty() {
        return Err(CertError::UnexpectedSideConditions);
    }
    let [var] = claim.targets.as_slice() else {
        return Err(CertError::InvalidTargetArity);
    };
    match &claim.conclusion {
        Conclusion::PolyAntiderivative { antiderivative } => check_poly_antideriv_q(
            &claim.problem,
            antiderivative,
            var,
            integrand_coeffs,
            antideriv_coeffs,
            budget,
        )?,
        Conclusion::PolyDefiniteIntegral {
            lower,
            upper,
            value,
        } => check_poly_definite_q(
            &claim.problem,
            lower,
            upper,
            value,
            var,
            integrand_coeffs,
            antideriv_coeffs,
            budget,
        )?,
        _ => return Err(CertError::RouteMismatch),
    }
    Ok(Verdict::Accepted)
}

fn check_case_partition(
    branches: &[crate::schema::BranchSpec],
    covered_params: &[String],
) -> Result<Verdict, CertError> {
    if covered_params.is_empty() {
        return Err(CertError::IncompleteCasePartition);
    }
    for param in covered_params {
        let has_zero = branches.iter().any(|b| b.param == *param && b.equals_zero);
        let has_nonzero = branches.iter().any(|b| b.param == *param && !b.equals_zero);
        if !has_zero || !has_nonzero {
            return Err(CertError::IncompleteCasePartition);
        }
    }
    Err(CertError::UnsupportedRoute)
}
