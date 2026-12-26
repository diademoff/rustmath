//! Positive and adversarial mutation conformance suite for `PolyDivQ` (Route #7).
//!
//! Mirrors the Lean 4 cases in `formal/lean/Conformance.lean`.

#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_cert::{
    BaseSet, Budget, CERT_VERSION, CertError, CertExpr, CertRat, CertificateEnvelope, Claim,
    Completeness, Conclusion, Verdict, Witness, verify_certificate, verify_certificate_json,
};

fn rat(n: i64) -> CertExpr {
    CertExpr::Rat {
        value: CertRat::from_int(n),
    }
}

fn var(name: &str) -> CertExpr {
    CertExpr::Var {
        name: name.to_owned(),
    }
}

fn add(l: CertExpr, r: CertExpr) -> CertExpr {
    CertExpr::Add {
        left: Box::new(l),
        right: Box::new(r),
    }
}

fn sub(l: CertExpr, r: CertExpr) -> CertExpr {
    CertExpr::Sub {
        left: Box::new(l),
        right: Box::new(r),
    }
}

fn mul(l: CertExpr, r: CertExpr) -> CertExpr {
    CertExpr::Mul {
        left: Box::new(l),
        right: Box::new(r),
    }
}

fn pow(base: CertExpr, exp: u32) -> CertExpr {
    CertExpr::Pow {
        base: Box::new(base),
        exp,
    }
}

fn div_claim(
    dividend: CertExpr,
    divisor: CertExpr,
    quotient: CertExpr,
    remainder: CertExpr,
    with_exclusion: bool,
) -> Claim {
    let restrictions = if with_exclusion {
        vec![CertExpr::Neq {
            lhs: Box::new(divisor.clone()),
            rhs: Box::new(rat(0)),
        }]
    } else {
        Vec::new()
    };
    Claim {
        problem: CertExpr::Div {
            num: Box::new(dividend),
            den: Box::new(divisor),
        },
        targets: vec!["x".to_owned()],
        base_set: BaseSet::Rationals,
        domain_restrictions: restrictions,
        assumptions: Vec::new(),
        conclusion: Conclusion::PolyDivision {
            quotient,
            remainder,
        },
        completeness: Completeness::Complete,
    }
}

fn sample_dividend() -> CertExpr {
    // x^3 + 2x^2 - 5x + 1
    add(
        sub(
            add(pow(var("x"), 3), mul(rat(2), pow(var("x"), 2))),
            mul(rat(5), var("x")),
        ),
        rat(1),
    )
}

fn sample_divisor() -> CertExpr {
    sub(var("x"), rat(1))
}

fn sample_quotient() -> CertExpr {
    // x^2 + 3x - 2
    sub(add(pow(var("x"), 2), mul(rat(3), var("x"))), rat(2))
}

#[test]
fn division_rejects_restrictions_unrelated_to_the_divisor() {
    let mut claim = div_claim(var("x"), var("x"), rat(1), rat(0), true);
    claim.domain_restrictions.push(CertExpr::Neq {
        lhs: Box::new(CertExpr::Div {
            num: Box::new(rat(1)),
            den: Box::new(rat(0)),
        }),
        rhs: Box::new(rat(0)),
    });
    let env = CertificateEnvelope {
        version: CERT_VERSION,
        claim,
        witness: Witness::PolyDivQ {
            divisor_coeffs: vec![CertRat::from_int(0), CertRat::from_int(1)],
            quotient_coeffs: vec![CertRat::from_int(1)],
            remainder_coeffs: vec![],
        },
    };
    assert_eq!(
        verify_certificate(&env, &env.claim, &Budget::default()),
        Err(CertError::UnexpectedSideConditions)
    );
}

#[test]
fn accepts_valid_division_with_remainder_and_exact_division() {
    let claim = div_claim(
        sample_dividend(),
        sample_divisor(),
        sample_quotient(),
        rat(-1),
        true,
    );
    let env = CertificateEnvelope {
        version: CERT_VERSION,
        claim: claim.clone(),
        witness: Witness::PolyDivQ {
            divisor_coeffs: vec![CertRat::from_int(-1), CertRat::from_int(1)],
            quotient_coeffs: vec![
                CertRat::from_int(-2),
                CertRat::from_int(3),
                CertRat::from_int(1),
            ],
            remainder_coeffs: vec![CertRat::from_int(-1)],
        },
    };
    let json = serde_json::to_string(&env).unwrap();
    assert_eq!(
        verify_certificate_json(&json, &claim, &Budget::default()),
        Ok(Verdict::Accepted)
    );

    // Exact division: (x^3 - 1) / (x - 1) => Q = x^2 + x + 1, R = 0
    let exact_claim = div_claim(
        sub(pow(var("x"), 3), rat(1)),
        sample_divisor(),
        add(add(pow(var("x"), 2), var("x")), rat(1)),
        rat(0),
        true,
    );
    let exact_env = CertificateEnvelope {
        version: CERT_VERSION,
        claim: exact_claim.clone(),
        witness: Witness::PolyDivQ {
            divisor_coeffs: vec![CertRat::from_int(-1), CertRat::from_int(1)],
            quotient_coeffs: vec![
                CertRat::from_int(1),
                CertRat::from_int(1),
                CertRat::from_int(1),
            ],
            remainder_coeffs: Vec::new(),
        },
    };
    assert_eq!(
        verify_certificate(&exact_env, &exact_claim, &Budget::default()),
        Ok(Verdict::Accepted)
    );
}

#[test]
fn rejects_mutated_and_unreduced_remainder() {
    // 1. Mutated remainder (+1 instead of -1)
    let bad_rem = div_claim(
        sample_dividend(),
        sample_divisor(),
        sample_quotient(),
        rat(1),
        true,
    );
    let env_bad_rem = CertificateEnvelope {
        version: CERT_VERSION,
        claim: bad_rem.clone(),
        witness: Witness::PolyDivQ {
            divisor_coeffs: vec![CertRat::from_int(-1), CertRat::from_int(1)],
            quotient_coeffs: vec![
                CertRat::from_int(-2),
                CertRat::from_int(3),
                CertRat::from_int(1),
            ],
            remainder_coeffs: vec![CertRat::from_int(1)],
        },
    };
    assert_eq!(
        verify_certificate(&env_bad_rem, &bad_rem, &Budget::default()),
        Err(CertError::ConclusionMismatch)
    );

    // 2. Unreduced remainder: Q' = x^2 + 3x - 3, R' = x - 2 satisfies A = B*Q' + R'
    //    algebraically, yet violates Euclidean bound deg(R') < deg(B).
    let unreduced = div_claim(
        sample_dividend(),
        sample_divisor(),
        sub(add(pow(var("x"), 2), mul(rat(3), var("x"))), rat(3)),
        sub(var("x"), rat(2)),
        true,
    );
    let env_unreduced = CertificateEnvelope {
        version: CERT_VERSION,
        claim: unreduced.clone(),
        witness: Witness::PolyDivQ {
            divisor_coeffs: vec![CertRat::from_int(-1), CertRat::from_int(1)],
            quotient_coeffs: vec![
                CertRat::from_int(-3),
                CertRat::from_int(3),
                CertRat::from_int(1),
            ],
            remainder_coeffs: vec![CertRat::from_int(-2), CertRat::from_int(1)],
        },
    };
    assert_eq!(
        verify_certificate(&env_unreduced, &unreduced, &Budget::default()),
        Err(CertError::ConclusionMismatch)
    );
}

#[test]
fn rejects_zero_divisor_and_lost_exclusion() {
    // 3. Zero divisor
    let zero_div = div_claim(sample_dividend(), rat(0), rat(0), sample_dividend(), false);
    let env_zero_div = CertificateEnvelope {
        version: CERT_VERSION,
        claim: zero_div.clone(),
        witness: Witness::PolyDivQ {
            divisor_coeffs: Vec::new(),
            quotient_coeffs: Vec::new(),
            remainder_coeffs: vec![
                CertRat::from_int(1),
                CertRat::from_int(-5),
                CertRat::from_int(2),
                CertRat::from_int(1),
            ],
        },
    };
    assert_eq!(
        verify_certificate(&env_zero_div, &zero_div, &Budget::default()),
        Err(CertError::NonCanonicalWitness)
    );

    // 4. Dropped denominator exclusion x - 1 != 0
    let no_excl = div_claim(
        sample_dividend(),
        sample_divisor(),
        sample_quotient(),
        rat(-1),
        false,
    );
    let env_no_excl = CertificateEnvelope {
        version: CERT_VERSION,
        claim: no_excl.clone(),
        witness: Witness::PolyDivQ {
            divisor_coeffs: vec![CertRat::from_int(-1), CertRat::from_int(1)],
            quotient_coeffs: vec![
                CertRat::from_int(-2),
                CertRat::from_int(3),
                CertRat::from_int(1),
            ],
            remainder_coeffs: vec![CertRat::from_int(-1)],
        },
    };
    assert_eq!(
        verify_certificate(&env_no_excl, &no_excl, &Budget::default()),
        Err(CertError::LostDomainExclusion)
    );
}
