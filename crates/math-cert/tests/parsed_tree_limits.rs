//! Parsed envelopes do not pass through the JSON depth guard.
use math_cert::{
    BaseSet, Budget, CERT_VERSION, CertComplex, CertComplexExpr, CertError, CertExpr, CertRat,
    CertSymExpExpr, CertificateEnvelope, Claim, Completeness, Conclusion, CondSumSpec,
    IntPredicate, Witness, verify_certificate,
};

fn claim() -> Claim {
    let one = CertExpr::Rat {
        value: CertRat::from_int(1),
    };
    Claim {
        problem: CertExpr::Eq {
            lhs: Box::new(one.clone()),
            rhs: Box::new(one.clone()),
        },
        targets: vec!["x".into()],
        base_set: BaseSet::Reals,
        domain_restrictions: vec![],
        assumptions: vec![],
        conclusion: Conclusion::Identity {
            lhs: one.clone(),
            rhs: one,
        },
        completeness: Completeness::Complete,
    }
}

fn check_limits(submitted: Claim) {
    let env = CertificateEnvelope {
        version: CERT_VERSION,
        claim: submitted,
        witness: Witness::PolyIdentityQ {
            coeffs: vec![CertRat::from_int(1)],
        },
    };
    for budget in [
        Budget {
            max_depth: 2,
            ..Budget::default()
        },
        Budget {
            max_nodes: 4,
            ..Budget::default()
        },
    ] {
        for expected in [&claim(), &env.claim] {
            assert!(matches!(
                verify_certificate(&env, expected, &budget),
                Err(CertError::BudgetExceeded(_))
            ));
        }
    }
}

fn check_positions(expr: CertExpr) {
    check_limits(Claim {
        problem: expr.clone(),
        ..claim()
    });
    check_limits(Claim {
        assumptions: vec![expr.clone()],
        ..claim()
    });
    check_limits(Claim {
        domain_restrictions: vec![expr],
        ..claim()
    });
}

#[test]
fn conditional_sum_predicates_are_bounded_before_comparison() {
    let mut predicate = IntPredicate::DivisibleBy { divisor: 2 };
    for _ in 0..4 {
        predicate = IntPredicate::And {
            clauses: vec![IntPredicate::Or {
                clauses: vec![predicate],
            }],
        };
    }
    check_positions(CertExpr::CondSum {
        spec: CondSumSpec {
            lo: 1,
            hi: 4,
            term_poly: vec![CertRat::from_int(1)],
            predicate,
        },
    });
}

#[test]
fn gaussian_arithmetic_is_bounded_before_comparison() {
    let mut expr = CertComplexExpr::Const {
        value: CertComplex {
            re: CertRat::from_int(1),
            im: CertRat::from_int(0),
        },
    };
    for _ in 0..8 {
        expr = CertComplexExpr::Neg {
            inner: Box::new(expr),
        };
    }
    check_positions(CertExpr::ComplexArith { expr });
}

#[test]
fn symbolic_exponents_are_bounded_on_both_sides_of_the_claim() {
    let lhs = CertSymExpExpr::Rat {
        value: CertRat::from_int(1),
    };
    let mut rhs = lhs.clone();
    for _ in 0..8 {
        rhs = CertSymExpExpr::PowInt {
            base: Box::new(rhs),
            exp: 1,
        };
    }
    check_limits(Claim {
        conclusion: Conclusion::SymExpIdentity {
            lhs: lhs.clone(),
            rhs: rhs.clone(),
        },
        ..claim()
    });
    check_positions(CertExpr::SymExpIdentityProblem { lhs: rhs, rhs: lhs });
}
