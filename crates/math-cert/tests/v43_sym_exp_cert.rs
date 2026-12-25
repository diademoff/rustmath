//! Conformance and adversarial rejection tests for `v4.3.0` `SymExpIdentityQ` certificates.

use math_cert::{
    BaseSet, Budget, CERT_VERSION, CertError, CertExpr, CertRat, CertSymExpExpr, CertSymExpFactor,
    CertSymExpTerm, CertificateEnvelope, Claim, Completeness, Conclusion, Verdict, Witness,
    verify_certificate, verify_certificate_json,
};

fn r(n: i64, d: i64) -> CertRat {
    CertRat::new(n, d)
}

fn pow_lin(base: &str, vars: Vec<(&str, CertRat)>, c: CertRat) -> CertSymExpExpr {
    CertSymExpExpr::PowLinear {
        base: base.to_owned(),
        exp_vars: vars.into_iter().map(|(k, v)| (k.to_owned(), v)).collect(),
        exp_const: c,
    }
}

fn factor(base: &str, vars: Vec<(&str, CertRat)>, c: CertRat) -> CertSymExpFactor {
    CertSymExpFactor {
        base: base.to_owned(),
        exp_vars: vars.into_iter().map(|(k, v)| (k.to_owned(), v)).collect(),
        exp_const: c,
    }
}

fn sym_claim(lhs: CertSymExpExpr, rhs: CertSymExpExpr) -> Claim {
    Claim {
        problem: CertExpr::SymExpIdentityProblem {
            lhs: lhs.clone(),
            rhs: rhs.clone(),
        },
        targets: Vec::new(),
        base_set: BaseSet::Reals,
        domain_restrictions: Vec::new(),
        assumptions: Vec::new(),
        conclusion: Conclusion::SymExpIdentity { lhs, rhs },
        completeness: Completeness::Complete,
    }
}

#[test]
fn accepts_valid_symbolic_exponent_diff_of_squares_and_product() -> Result<(), serde_json::Error> {
    // a^(2n) - b^(2n) = (a^n - b^n)(a^n + b^n)
    let lhs = CertSymExpExpr::Sub {
        left: Box::new(pow_lin("a", vec![("n", r(2, 1))], r(0, 1))),
        right: Box::new(pow_lin("b", vec![("n", r(2, 1))], r(0, 1))),
    };
    let an = pow_lin("a", vec![("n", r(1, 1))], r(0, 1));
    let bn = pow_lin("b", vec![("n", r(1, 1))], r(0, 1));
    let rhs = CertSymExpExpr::Mul {
        left: Box::new(CertSymExpExpr::Sub {
            left: Box::new(an.clone()),
            right: Box::new(bn.clone()),
        }),
        right: Box::new(CertSymExpExpr::Add {
            left: Box::new(an),
            right: Box::new(bn),
        }),
    };
    let claim = sym_claim(lhs, rhs);
    let env = CertificateEnvelope {
        version: CERT_VERSION,
        claim: claim.clone(),
        witness: Witness::SymExpIdentityQ {
            terms: vec![
                CertSymExpTerm {
                    coeff: r(1, 1),
                    factors: vec![factor("a", vec![("n", r(2, 1))], r(0, 1))],
                },
                CertSymExpTerm {
                    coeff: r(-1, 1),
                    factors: vec![factor("b", vec![("n", r(2, 1))], r(0, 1))],
                },
            ],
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
fn rejects_wrong_exponent_or_forged_coefficient() {
    // False claim: a^m * a^2 = a^(2m)
    let lhs = CertSymExpExpr::Mul {
        left: Box::new(pow_lin("a", vec![("m", r(1, 1))], r(0, 1))),
        right: Box::new(CertSymExpExpr::PowInt {
            base: Box::new(CertSymExpExpr::Var {
                name: "a".to_owned(),
            }),
            exp: 2,
        }),
    };
    let rhs = pow_lin("a", vec![("m", r(2, 1))], r(0, 1));
    let claim = sym_claim(lhs, rhs);
    let env = CertificateEnvelope {
        version: CERT_VERSION,
        claim: claim.clone(),
        witness: Witness::SymExpIdentityQ {
            terms: vec![CertSymExpTerm {
                coeff: r(1, 1),
                factors: vec![factor("a", vec![("m", r(1, 1))], r(2, 1))],
            }],
        },
    };
    assert_eq!(
        verify_certificate(&env, &claim, &Budget::default()),
        Err(CertError::ConclusionMismatch)
    );
}

#[test]
fn rejects_noncanonical_zero_or_unsorted_witness() {
    let e = pow_lin("a", vec![("x", r(1, 1))], r(0, 1));
    let claim = sym_claim(e.clone(), e);
    let env_zero = CertificateEnvelope {
        version: CERT_VERSION,
        claim: claim.clone(),
        witness: Witness::SymExpIdentityQ {
            terms: vec![CertSymExpTerm {
                coeff: r(0, 1),
                factors: vec![factor("a", vec![("x", r(1, 1))], r(0, 1))],
            }],
        },
    };
    assert_eq!(
        verify_certificate(&env_zero, &claim, &Budget::default()),
        Err(CertError::NonCanonicalWitness)
    );
}
