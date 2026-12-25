//! Conformance and adversarial rejection tests for `v4.3.0` `PolyGcdLcmQ` certificates.

use math_cert::{
    BaseSet, Budget, CERT_VERSION, CertError, CertExpr, CertRat, CertificateEnvelope, Claim,
    Completeness, Conclusion, Verdict, Witness, verify_certificate, verify_certificate_json,
};

fn r(n: i64, d: i64) -> CertRat {
    CertRat::new(n, d)
}

fn poly_claim(
    is_gcd: bool,
    left: Vec<CertRat>,
    right: Vec<CertRat>,
    result: Vec<CertRat>,
) -> Claim {
    Claim {
        problem: CertExpr::PolyGcdLcm {
            is_gcd,
            left,
            right,
        },
        targets: Vec::new(),
        base_set: BaseSet::Rationals,
        domain_restrictions: Vec::new(),
        assumptions: Vec::new(),
        conclusion: Conclusion::PolyGcdLcmValue { coeffs: result },
        completeness: Completeness::Complete,
    }
}

#[test]
fn accepts_valid_poly_gcd_certificate() -> Result<(), serde_json::Error> {
    // gcd(x^2 - 4, x^3 - 8) = x - 2
    // Q_a = x + 2, Q_b = x^2 + 2x + 4
    // (-1/4 * x) * (x + 2) + (1/4) * (x^2 + 2x + 4) = 1
    let claim = poly_claim(
        true,
        vec![r(-4, 1), r(0, 1), r(1, 1)],
        vec![r(-8, 1), r(0, 1), r(0, 1), r(1, 1)],
        vec![r(-2, 1), r(1, 1)],
    );
    let env = CertificateEnvelope {
        version: CERT_VERSION,
        claim: claim.clone(),
        witness: Witness::PolyGcdLcmQ {
            cofactor_a: vec![r(2, 1), r(1, 1)],
            cofactor_b: vec![r(4, 1), r(2, 1), r(1, 1)],
            bezout_u: vec![r(0, 1), r(-1, 4)],
            bezout_v: vec![r(1, 4)],
        },
    };
    let json = serde_json::to_string(&env)?;
    assert_eq!(
        verify_certificate_json(&json, &claim, &Budget::default()),
        Ok(Verdict::Accepted)
    );
    Ok(())
}

#[test]
fn accepts_valid_poly_lcm_certificate() {
    // lcm(x^2 - 1, (x - 1)^2) = (x - 1)^2 * (x + 1) = x^3 - x^2 - x + 1
    // C_a = x - 1, C_b = x + 1
    // (-1/2) * (x - 1) + (1/2) * (x + 1) = 1
    let claim = poly_claim(
        false,
        vec![r(-1, 1), r(0, 1), r(1, 1)],
        vec![r(1, 1), r(-2, 1), r(1, 1)],
        vec![r(1, 1), r(-1, 1), r(-1, 1), r(1, 1)],
    );
    let env = CertificateEnvelope {
        version: CERT_VERSION,
        claim: claim.clone(),
        witness: Witness::PolyGcdLcmQ {
            cofactor_a: vec![r(-1, 1), r(1, 1)],
            cofactor_b: vec![r(1, 1), r(1, 1)],
            bezout_u: vec![r(-1, 2)],
            bezout_v: vec![r(1, 2)],
        },
    };
    assert_eq!(
        verify_certificate(&env, &claim, &Budget::default()),
        Ok(Verdict::Accepted)
    );
}

#[test]
fn rejects_non_maximal_gcd_divisor() {
    // Forged gcd(x^2 - 4, x^3 - 8) = 1: cofactors share (x - 2) so no Bézout witness can sum to 1.
    let claim = poly_claim(
        true,
        vec![r(-4, 1), r(0, 1), r(1, 1)],
        vec![r(-8, 1), r(0, 1), r(0, 1), r(1, 1)],
        vec![r(1, 1)],
    );
    let env = CertificateEnvelope {
        version: CERT_VERSION,
        claim: claim.clone(),
        witness: Witness::PolyGcdLcmQ {
            cofactor_a: vec![r(-4, 1), r(0, 1), r(1, 1)],
            cofactor_b: vec![r(-8, 1), r(0, 1), r(0, 1), r(1, 1)],
            bezout_u: vec![r(0, 1), r(-1, 4)],
            bezout_v: vec![r(1, 4)],
        },
    };
    assert_eq!(
        verify_certificate(&env, &claim, &Budget::default()),
        Err(CertError::ConclusionMismatch)
    );
}

#[test]
fn rejects_negative_leading_coeff_and_non_minimal_lcm() {
    // Negative leading coefficient (2 - x) must be rejected as noncanonical.
    let claim_neg = poly_claim(
        true,
        vec![r(-4, 1), r(0, 1), r(1, 1)],
        vec![r(-8, 1), r(0, 1), r(0, 1), r(1, 1)],
        vec![r(2, 1), r(-1, 1)],
    );
    let env_neg = CertificateEnvelope {
        version: CERT_VERSION,
        claim: claim_neg.clone(),
        witness: Witness::PolyGcdLcmQ {
            cofactor_a: vec![r(-2, 1), r(-1, 1)],
            cofactor_b: vec![r(-4, 1), r(-2, 1), r(-1, 1)],
            bezout_u: vec![r(0, 1), r(1, 4)],
            bezout_v: vec![r(-1, 4)],
        },
    };
    assert_eq!(
        verify_certificate(&env_neg, &claim_neg, &Budget::default()),
        Err(CertError::NonCanonicalWitness)
    );

    // Non-minimal LCM: (x^2 - 1) * (x - 1)^2 has common cofactor (x - 1).
    let claim_nonmin = poly_claim(
        false,
        vec![r(-1, 1), r(0, 1), r(1, 1)],
        vec![r(1, 1), r(-2, 1), r(1, 1)],
        vec![r(-1, 1), r(2, 1), r(0, 1), r(-2, 1), r(1, 1)],
    );
    let env_nonmin = CertificateEnvelope {
        version: CERT_VERSION,
        claim: claim_nonmin.clone(),
        witness: Witness::PolyGcdLcmQ {
            cofactor_a: vec![r(1, 1), r(-2, 1), r(1, 1)],
            cofactor_b: vec![r(-1, 1), r(0, 1), r(1, 1)],
            bezout_u: vec![r(-1, 2)],
            bezout_v: vec![r(1, 2)],
        },
    };
    assert_eq!(
        verify_certificate(&env_nonmin, &claim_nonmin, &Budget::default()),
        Err(CertError::ConclusionMismatch)
    );
}
