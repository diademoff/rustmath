//! Conformance tests for `Witness::RationalCancelQ` (`N(x)/D(x) = R(x)` on `D(x) != 0`).
#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_cert::{
    BaseSet, Budget, CERT_VERSION, CertError, CertExpr, CertRat, CertificateEnvelope, Claim,
    Completeness, Conclusion, SchoolEquation, Verdict, Witness, verify_certificate,
    verify_certificate_json,
};

fn int(n: i64) -> CertExpr {
    CertExpr::Rat {
        value: CertRat::from_int(n),
    }
}

fn var(name: &str) -> CertExpr {
    CertExpr::Var {
        name: name.to_owned(),
    }
}

fn add(a: CertExpr, b: CertExpr) -> CertExpr {
    CertExpr::Add {
        left: Box::new(a),
        right: Box::new(b),
    }
}

fn sub(a: CertExpr, b: CertExpr) -> CertExpr {
    CertExpr::Sub {
        left: Box::new(a),
        right: Box::new(b),
    }
}

fn pow(base: CertExpr, exp: u32) -> CertExpr {
    CertExpr::Pow {
        base: Box::new(base),
        exp,
    }
}

fn div(num: CertExpr, den: CertExpr) -> CertExpr {
    CertExpr::Div {
        num: Box::new(num),
        den: Box::new(den),
    }
}

fn cancel_claim(num: CertExpr, den: CertExpr, rhs: CertExpr, include_guard: bool) -> Claim {
    let lhs = div(num, den.clone());
    let restrictions = if include_guard {
        vec![CertExpr::Neq {
            lhs: Box::new(den),
            rhs: Box::new(int(0)),
        }]
    } else {
        Vec::new()
    };
    Claim {
        problem: CertExpr::Eq {
            lhs: Box::new(lhs.clone()),
            rhs: Box::new(rhs.clone()),
        },
        targets: vec!["x".to_owned()],
        base_set: BaseSet::Reals,
        domain_restrictions: restrictions,
        assumptions: Vec::new(),
        conclusion: Conclusion::Identity { lhs, rhs },
        completeness: Completeness::Complete,
    }
}

#[test]
fn accepts_difference_of_squares_cancellation_with_domain_exclusion() {
    let num = sub(pow(var("x"), 2), int(1));
    let den = sub(var("x"), int(1));
    let rhs = add(var("x"), int(1));
    let claim = cancel_claim(num, den, rhs, true);
    let env = CertificateEnvelope {
        version: CERT_VERSION,
        claim: claim.clone(),
        witness: Witness::RationalCancelQ {
            denom_coeffs: vec![CertRat::from_int(-1), CertRat::from_int(1)],
            quotient_coeffs: vec![CertRat::from_int(1), CertRat::from_int(1)],
        },
    };
    let json = serde_json::to_string(&env).unwrap();
    assert_eq!(
        verify_certificate_json(&json, &claim, &Budget::default()),
        Ok(Verdict::Accepted)
    );
}

fn check_cancel(
    claim: &Claim,
    denom_coeffs: Vec<CertRat>,
    quotient_coeffs: Vec<CertRat>,
) -> Result<Verdict, CertError> {
    let env = CertificateEnvelope {
        version: CERT_VERSION,
        claim: claim.clone(),
        witness: Witness::RationalCancelQ {
            denom_coeffs,
            quotient_coeffs,
        },
    };
    verify_certificate(&env, claim, &Budget::default())
}

#[test]
fn a_school_problem_cannot_be_used_as_a_side_condition() {
    let problem = CertExpr::SchoolAlgebra {
        equation: SchoolEquation::SinTan { k: 1 },
    };
    for constraint in [problem.clone(), pow(problem, 2)] {
        let mut claim = cancel_claim(var("x"), var("x"), int(1), true);
        claim.domain_restrictions.push(constraint);
        let d = vec![CertRat::from_int(0), CertRat::from_int(1)];
        assert_eq!(
            check_cancel(&claim, d, vec![CertRat::from_int(1)]),
            Err(CertError::UnsupportedOperator)
        );
    }
}

#[test]
fn an_undefined_extra_restriction_cannot_pass_as_a_denominator_guard() {
    let mut claim = cancel_claim(var("x"), var("x"), int(1), true);
    let d = vec![CertRat::from_int(0), CertRat::from_int(1)];
    let check = |claim: &Claim| check_cancel(claim, d.clone(), vec![CertRat::from_int(1)]);
    assert_eq!(check(&claim), Ok(Verdict::Accepted));
    claim.domain_restrictions.push(CertExpr::Neq {
        lhs: Box::new(div(int(1), int(0))),
        rhs: Box::new(int(0)),
    });
    assert_eq!(check(&claim), Err(CertError::UnexpectedSideConditions));
}

#[test]
fn rejects_lost_domain_exclusion_wrong_quotient_and_zero_denom() {
    let num = sub(pow(var("x"), 2), int(1));
    let den = sub(var("x"), int(1));
    let rhs = add(var("x"), int(1));
    let d_w = vec![CertRat::from_int(-1), CertRat::from_int(1)];
    let q_w = vec![CertRat::from_int(1), CertRat::from_int(1)];

    let unguarded = cancel_claim(num.clone(), den.clone(), rhs, false);
    assert_eq!(
        check_cancel(&unguarded, d_w.clone(), q_w.clone()),
        Err(CertError::LostDomainExclusion)
    );

    let bad_rhs = cancel_claim(num, den, add(var("x"), int(2)), true);
    assert_eq!(
        check_cancel(
            &bad_rhs,
            d_w,
            vec![CertRat::from_int(2), CertRat::from_int(1)]
        ),
        Err(CertError::ConclusionMismatch)
    );

    let zero_den = cancel_claim(int(0), sub(var("x"), var("x")), add(var("x"), int(1)), true);
    assert_eq!(
        check_cancel(&zero_den, Vec::new(), q_w),
        Err(CertError::NonCanonicalWitness)
    );
}

#[test]
fn all_domain_restrictions_must_bind_their_variables() {
    let mut claim = cancel_claim(var("x"), var("x"), int(1), true);
    claim.domain_restrictions.push(CertExpr::Neq {
        lhs: Box::new(var("y")),
        rhs: Box::new(int(0)),
    });
    let env = CertificateEnvelope {
        version: CERT_VERSION,
        claim: claim.clone(),
        witness: Witness::RationalCancelQ {
            denom_coeffs: vec![CertRat::from_int(0), CertRat::from_int(1)],
            quotient_coeffs: vec![CertRat::from_int(1)],
        },
    };
    assert_eq!(
        verify_certificate(&env, &claim, &Budget::default()),
        Err(CertError::UnboundVariable("y".to_owned()))
    );
}
