//! Conformance and adversarial tests for v4.3.0 CondSumQ, RealCompareQ, and ParamQuantifierQ.

mod v43_helpers;
#[allow(unused_imports)]
use math_cert::{
    AbsCellWitness, AbsPiecewiseSpec, AbsPiecewiseWitness, AbsWeightedTerm, BaseSet, Budget,
    CERT_VERSION, CertBound, CertError, CertExpr, CertInterval, CertRat, CertRelOp,
    CertificateEnvelope, Claim, Completeness, Conclusion, CondSumSpec, CondSumWitness,
    DiophConstraint, DiophConstraintKind, DiophantineBoxSpec, DiophantineBoxWitness, IntBound,
    IntPredicate, LogExpSubstKind, LogExpSubstSpec, LogExpSubstWitness, MvTerm, OptExtremumSpec,
    OptExtremumWitness, OptKind, ParamQuantKind, ParamQuantifierSpec, ParamQuantifierWitness,
    PlanarAreaPiece, PlanarAreaSpec, PlanarAreaWitness, PosCofactorWitness, RatPowExpr,
    RealCompareOrder, RealCompareSpec, RealCompareWitness, RootFactor, SosTerm, SplitFactorWitness,
    TrigIntervalKind, TrigIntervalSpec, TrigIntervalWitness, TrigWitnessPoint, Verdict, Witness,
    verify_certificate, verify_certificate_json,
};
use v43_helpers::*;

#[test]
fn cond_sum_q_accepts_div_and_quadratic_predicates() -> Result<(), CertError> {
    let div_e = env(
        BaseSet::Integers,
        Completeness::Complete,
        CertExpr::CondSum {
            spec: CondSumSpec {
                lo: 1,
                hi: 12,
                term_poly: poly(&[0, 1]),
                predicate: IntPredicate::And {
                    clauses: vec![
                        IntPredicate::DivisibleBy { divisor: 3 },
                        IntPredicate::NotDivisibleBy { divisor: 2 },
                    ],
                },
            },
        },
        Conclusion::CondSumValue {
            total: r(12),
            match_count: 2,
        },
        Witness::CondSumQ {
            witness: CondSumWitness {
                total: r(12),
                match_count: 2,
            },
        },
    );
    assert_eq!(ok_json(&div_e)?, Verdict::Accepted);

    let quad_e = env(
        BaseSet::Integers,
        Completeness::Complete,
        CertExpr::CondSum {
            spec: CondSumSpec {
                lo: -3,
                hi: 3,
                term_poly: poly(&[0, 0, 1]),
                predicate: IntPredicate::PolyRel {
                    rel: CertRelOp::Le,
                    poly: poly(&[-5, 0, 1]),
                },
            },
        },
        Conclusion::CondSumValue {
            total: r(10),
            match_count: 5,
        },
        Witness::CondSumQ {
            witness: CondSumWitness {
                total: r(10),
                match_count: 5,
            },
        },
    );
    assert_eq!(ok_json(&quad_e)?, Verdict::Accepted);
    Ok(())
}

#[test]
fn cond_sum_q_rejects_forged_sum_and_zero_divisor() {
    let forged = env(
        BaseSet::Integers,
        Completeness::Complete,
        CertExpr::CondSum {
            spec: CondSumSpec {
                lo: 1,
                hi: 12,
                term_poly: poly(&[0, 1]),
                predicate: IntPredicate::DivisibleBy { divisor: 3 },
            },
        },
        Conclusion::CondSumValue {
            total: r(31),
            match_count: 4,
        },
        Witness::CondSumQ {
            witness: CondSumWitness {
                total: r(31),
                match_count: 4,
            },
        },
    );
    assert_eq!(check(&forged), Err(CertError::ConclusionMismatch));

    let zero_div = env(
        BaseSet::Integers,
        Completeness::Complete,
        CertExpr::CondSum {
            spec: CondSumSpec {
                lo: 1,
                hi: 5,
                term_poly: poly(&[0, 1]),
                predicate: IntPredicate::DivisibleBy { divisor: 0 },
            },
        },
        Conclusion::CondSumValue {
            total: r(0),
            match_count: 0,
        },
        Witness::CondSumQ {
            witness: CondSumWitness {
                total: r(0),
                match_count: 0,
            },
        },
    );
    assert_eq!(check(&zero_div), Err(CertError::NonCanonicalWitness));
}

fn pow_expr(base: i64, exp_num: i32, exp_den: u32) -> RatPowExpr {
    RatPowExpr {
        base: r(base),
        exp_num,
        exp_den,
    }
}

#[test]
fn real_compare_q_accepts_power_lift_and_disjoint_intervals() -> Result<(), CertError> {
    let lift_e = env(
        BaseSet::Reals,
        Completeness::Complete,
        CertExpr::RealCompare {
            spec: RealCompareSpec::RatPowPair {
                lhs: pow_expr(2, 1, 2),
                rhs: pow_expr(3, 1, 3),
            },
        },
        Conclusion::RealCompareResult {
            order: RealCompareOrder::Less,
        },
        Witness::RealCompareQ {
            witness: RealCompareWitness::PowerLift {
                lhs_exp: 3,
                rhs_exp: 2,
            },
        },
    );
    assert_eq!(ok_json(&lift_e)?, Verdict::Accepted);

    let iv_e = env(
        BaseSet::Reals,
        Completeness::Complete,
        CertExpr::RealCompare {
            spec: RealCompareSpec::RatPowPair {
                lhs: pow_expr(2, 1, 2),
                rhs: pow_expr(3, 1, 2),
            },
        },
        Conclusion::RealCompareResult {
            order: RealCompareOrder::Less,
        },
        Witness::RealCompareQ {
            witness: RealCompareWitness::DisjointIntervals {
                lhs_lo: q(7, 5),
                lhs_hi: q(3, 2),
                rhs_lo: q(17, 10),
                rhs_hi: q(9, 5),
            },
        },
    );
    assert_eq!(ok_json(&iv_e)?, Verdict::Accepted);
    Ok(())
}

#[test]
fn real_compare_q_rejects_flipped_and_overlapping() {
    let flipped = env(
        BaseSet::Reals,
        Completeness::Complete,
        CertExpr::RealCompare {
            spec: RealCompareSpec::RatPowPair {
                lhs: pow_expr(2, 1, 2),
                rhs: pow_expr(3, 1, 3),
            },
        },
        Conclusion::RealCompareResult {
            order: RealCompareOrder::Greater,
        },
        Witness::RealCompareQ {
            witness: RealCompareWitness::PowerLift {
                lhs_exp: 3,
                rhs_exp: 2,
            },
        },
    );
    assert_eq!(check(&flipped), Err(CertError::ConclusionMismatch));

    let overlap = env(
        BaseSet::Reals,
        Completeness::Complete,
        CertExpr::RealCompare {
            spec: RealCompareSpec::IntervalPair {
                lhs_lo: r(1),
                lhs_hi: r(3),
                rhs_lo: r(2),
                rhs_hi: r(4),
            },
        },
        Conclusion::RealCompareResult {
            order: RealCompareOrder::Less,
        },
        Witness::RealCompareQ {
            witness: RealCompareWitness::DisjointIntervals {
                lhs_lo: r(1),
                lhs_hi: r(3),
                rhs_lo: r(2),
                rhs_hi: r(4),
            },
        },
    );
    assert_eq!(check(&overlap), Err(CertError::ConclusionMismatch));
}

fn param_sample(quantifier: ParamQuantKind) -> (ParamQuantifierSpec, ParamQuantifierWitness) {
    let spec = ParamQuantifierSpec {
        poly_a: poly(&[0, 1]),
        poly_b: poly(&[2]),
        poly_c: poly(&[1]),
        quantifier,
    };
    let wit = ParamQuantifierWitness {
        critical_points: vec![r(0), r(1)],
        cell_samples: vec![r(-1), q(1, 2), r(2)],
    };
    (spec, wit)
}

#[test]
fn param_quantifier_q_accepts_exists_card_and_forall() -> Result<(), CertError> {
    let (spec, wit) = param_sample(ParamQuantKind::Exists);
    let exists_e = env(
        BaseSet::Reals,
        Completeness::Complete,
        CertExpr::ParamQuantifier { spec },
        Conclusion::ParamQuantifierResult {
            intervals: vec![iv(None, false, Some(r(1)), true)],
        },
        Witness::ParamQuantifierQ {
            witness: wit.clone(),
        },
    );
    assert_eq!(ok_json(&exists_e)?, Verdict::Accepted);

    let (card_spec, _) = param_sample(ParamQuantKind::ExactCard { count: 1 });
    let card1_e = env(
        BaseSet::Reals,
        Completeness::Complete,
        CertExpr::ParamQuantifier { spec: card_spec },
        Conclusion::ParamQuantifierResult {
            intervals: vec![
                iv(Some(r(0)), true, Some(r(0)), true),
                iv(Some(r(1)), true, Some(r(1)), true),
            ],
        },
        Witness::ParamQuantifierQ { witness: wit },
    );
    assert_eq!(ok_json(&card1_e)?, Verdict::Accepted);

    let forall_e = env(
        BaseSet::Reals,
        Completeness::Complete,
        CertExpr::ParamQuantifier {
            spec: ParamQuantifierSpec {
                poly_a: poly(&[-1, 1]),
                poly_b: poly(&[-1, 1]),
                poly_c: poly(&[-1, 1]),
                quantifier: ParamQuantKind::Forall,
            },
        },
        Conclusion::ParamQuantifierResult {
            intervals: vec![iv(Some(r(1)), true, Some(r(1)), true)],
        },
        Witness::ParamQuantifierQ {
            witness: ParamQuantifierWitness {
                critical_points: vec![r(1)],
                cell_samples: vec![r(0), r(2)],
            },
        },
    );
    assert_eq!(ok_json(&forall_e)?, Verdict::Accepted);
    Ok(())
}

#[test]
fn param_quantifier_q_rejects_missing_cell_even_root_and_dup_json() {
    let miss_even = env(
        BaseSet::Reals,
        Completeness::Complete,
        CertExpr::ParamQuantifier {
            spec: ParamQuantifierSpec {
                poly_a: poly(&[1]),
                poly_b: poly(&[0, -2]),
                poly_c: poly(&[-1, 2]),
                quantifier: ParamQuantKind::ExactCard { count: 2 },
            },
        },
        Conclusion::ParamQuantifierResult {
            intervals: vec![iv(None, false, None, false)],
        },
        Witness::ParamQuantifierQ {
            witness: ParamQuantifierWitness {
                critical_points: Vec::new(),
                cell_samples: vec![r(0)],
            },
        },
    );
    assert_eq!(check(&miss_even), Err(CertError::ConclusionMismatch));

    let (spec, wit) = param_sample(ParamQuantKind::Exists);
    let miss_end = env(
        BaseSet::Reals,
        Completeness::Complete,
        CertExpr::ParamQuantifier { spec },
        Conclusion::ParamQuantifierResult {
            intervals: vec![iv(None, false, Some(r(1)), false)],
        },
        Witness::ParamQuantifierQ { witness: wit },
    );
    assert_eq!(check(&miss_end), Err(CertError::ConclusionMismatch));
    assert_eq!(
        verify_certificate_json(
            r#"{"version":1,"version":1}"#,
            &miss_end.claim,
            &Budget::default()
        ),
        Err(CertError::DuplicateKey)
    );
}
