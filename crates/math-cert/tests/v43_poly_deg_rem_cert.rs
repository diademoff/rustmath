//! Conformance and adversarial rejection tests for `PolyDegQ` and `PolyRemQ`
//! proof certificates in the isolated Micro-TCB (`math-cert`).

use math_cert::{
    BaseSet, Budget, CERT_VERSION, CertError, CertExpr, CertRat, CertificateEnvelope, Claim,
    Completeness, Conclusion, Verdict, Witness, verify_certificate,
};

fn rat(n: i64) -> CertRat {
    CertRat::from_int(n)
}

fn poly(coeffs: &[i64]) -> Vec<CertRat> {
    coeffs.iter().map(|&c| rat(c)).collect()
}

fn envelope(problem: CertExpr, conclusion: Conclusion, witness: Witness) -> CertificateEnvelope {
    CertificateEnvelope {
        version: CERT_VERSION,
        claim: Claim {
            problem,
            targets: Vec::new(),
            base_set: BaseSet::Rationals,
            domain_restrictions: Vec::new(),
            assumptions: Vec::new(),
            conclusion,
            completeness: Completeness::Complete,
        },
        witness,
    }
}

fn check(env: &CertificateEnvelope) -> Result<Verdict, CertError> {
    verify_certificate(env, &env.claim, &Budget::default())
}

#[test]
fn poly_deg_q_accepts_canonical_degree() -> Result<(), CertError> {
    let env = envelope(
        CertExpr::PolyDegProblem {
            poly: poly(&[1, 2, 0, -3]),
        },
        Conclusion::PolyDegValue { degree: 3 },
        Witness::PolyDegQ {
            leading_coeff: rat(-3),
        },
    );
    assert_eq!(check(&env)?, Verdict::Accepted);
    Ok(())
}

#[test]
fn poly_deg_q_rejects_wrong_degree_and_trailing_zero() {
    let wrong_deg = envelope(
        CertExpr::PolyDegProblem {
            poly: poly(&[1, 2, 0, -3]),
        },
        Conclusion::PolyDegValue { degree: 2 },
        Witness::PolyDegQ {
            leading_coeff: rat(-3),
        },
    );
    assert_eq!(check(&wrong_deg), Err(CertError::ConclusionMismatch));

    let trailing_zero = envelope(
        CertExpr::PolyDegProblem {
            poly: poly(&[1, 2, 0]),
        },
        Conclusion::PolyDegValue { degree: 2 },
        Witness::PolyDegQ {
            leading_coeff: rat(0),
        },
    );
    assert_eq!(check(&trailing_zero), Err(CertError::NonCanonicalWitness));

    let fake_lead = envelope(
        CertExpr::PolyDegProblem {
            poly: poly(&[1, 2, 5]),
        },
        Conclusion::PolyDegValue { degree: 2 },
        Witness::PolyDegQ {
            leading_coeff: rat(4),
        },
    );
    assert_eq!(check(&fake_lead), Err(CertError::ConclusionMismatch));
}

#[test]
fn poly_rem_q_accepts_valid_euclidean_division() -> Result<(), CertError> {
    let env = envelope(
        CertExpr::PolyRemProblem {
            dividend: poly(&[5, -2, 0, 1]),
            divisor: poly(&[-1, 1]),
        },
        Conclusion::PolyRemValue {
            remainder: poly(&[4]),
        },
        Witness::PolyRemQ {
            quotient: poly(&[-1, 1, 1]),
        },
    );
    assert_eq!(check(&env)?, Verdict::Accepted);

    let exact = envelope(
        CertExpr::PolyRemProblem {
            dividend: poly(&[-1, 0, 1]),
            divisor: poly(&[-1, 1]),
        },
        Conclusion::PolyRemValue {
            remainder: Vec::new(),
        },
        Witness::PolyRemQ {
            quotient: poly(&[1, 1]),
        },
    );
    assert_eq!(check(&exact)?, Verdict::Accepted);
    Ok(())
}

#[test]
fn poly_rem_q_rejects_unreduced_or_forged_remainder() {
    let forged = envelope(
        CertExpr::PolyRemProblem {
            dividend: poly(&[5, -2, 0, 1]),
            divisor: poly(&[-1, 1]),
        },
        Conclusion::PolyRemValue {
            remainder: poly(&[5]),
        },
        Witness::PolyRemQ {
            quotient: poly(&[-1, 1, 1]),
        },
    );
    assert_eq!(check(&forged), Err(CertError::ConclusionMismatch));

    let unreduced = envelope(
        CertExpr::PolyRemProblem {
            dividend: poly(&[5, -2, 0, 1]),
            divisor: poly(&[-1, 1]),
        },
        Conclusion::PolyRemValue {
            remainder: poly(&[3, 1]),
        },
        Witness::PolyRemQ {
            quotient: poly(&[-2, 1, 1]),
        },
    );
    assert_eq!(check(&unreduced), Err(CertError::ConclusionMismatch));

    let zero_div = envelope(
        CertExpr::PolyRemProblem {
            dividend: poly(&[1, 1]),
            divisor: Vec::new(),
        },
        Conclusion::PolyRemValue {
            remainder: poly(&[1, 1]),
        },
        Witness::PolyRemQ {
            quotient: Vec::new(),
        },
    );
    assert_eq!(check(&zero_div), Err(CertError::NonCanonicalWitness));
}
