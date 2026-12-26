//! Conformance and adversarial tests for v4.3.0 OptExtremumQ, PlanarAreaQ, and DiophantineBoxQ.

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
fn opt_extremum_q_accepts_min_and_max() -> Result<(), CertError> {
    let min_e = env(
        BaseSet::Reals,
        Completeness::Complete,
        CertExpr::OptExtremum {
            spec: OptExtremumSpec {
                kind: OptKind::GlobalMin,
                poly: poly(&[7, -4, 1]),
            },
        },
        Conclusion::OptExtremumValue {
            value: r(3),
            attainer: r(2),
        },
        Witness::OptExtremumQ {
            witness: OptExtremumWitness {
                sos_terms: vec![sos(r(1), poly(&[-2, 1]))],
                attainer: r(2),
            },
        },
    );
    assert_eq!(ok_json(&min_e)?, Verdict::Accepted);

    let max_e = env(
        BaseSet::Reals,
        Completeness::Complete,
        CertExpr::OptExtremum {
            spec: OptExtremumSpec {
                kind: OptKind::GlobalMax,
                poly: poly(&[-5, 8, -2]),
            },
        },
        Conclusion::OptExtremumValue {
            value: r(3),
            attainer: r(2),
        },
        Witness::OptExtremumQ {
            witness: OptExtremumWitness {
                sos_terms: vec![sos(r(2), poly(&[-2, 1]))],
                attainer: r(2),
            },
        },
    );
    assert_eq!(ok_json(&max_e)?, Verdict::Accepted);
    Ok(())
}

#[test]
fn opt_extremum_q_rejects_bad_and_negative_sos() {
    let spec = OptExtremumSpec {
        kind: OptKind::GlobalMin,
        poly: poly(&[7, -4, 1]),
    };
    let bad_c = env(
        BaseSet::Reals,
        Completeness::Complete,
        CertExpr::OptExtremum { spec: spec.clone() },
        Conclusion::OptExtremumValue {
            value: r(3),
            attainer: r(2),
        },
        Witness::OptExtremumQ {
            witness: OptExtremumWitness {
                sos_terms: vec![sos(r(2), poly(&[-2, 1]))],
                attainer: r(2),
            },
        },
    );
    assert_eq!(check(&bad_c), Err(CertError::ConclusionMismatch));

    let neg_c = env(
        BaseSet::Reals,
        Completeness::Complete,
        CertExpr::OptExtremum { spec },
        Conclusion::OptExtremumValue {
            value: r(3),
            attainer: r(2),
        },
        Witness::OptExtremumQ {
            witness: OptExtremumWitness {
                sos_terms: vec![sos(r(-1), poly(&[-2, 1]))],
                attainer: r(2),
            },
        },
    );
    assert_eq!(check(&neg_c), Err(CertError::NonCanonicalWitness));
}

#[test]
fn opt_extremum_q_rejects_unattained_lower_bound() {
    let loose = env(
        BaseSet::Reals,
        Completeness::Complete,
        CertExpr::OptExtremum {
            spec: OptExtremumSpec {
                kind: OptKind::GlobalMin,
                poly: poly(&[7, -4, 1]),
            },
        },
        Conclusion::OptExtremumValue {
            value: r(2),
            attainer: r(2),
        },
        Witness::OptExtremumQ {
            witness: OptExtremumWitness {
                sos_terms: vec![sos(r(1), poly(&[-2, 1])), sos(r(1), poly(&[1]))],
                attainer: r(2),
            },
        },
    );
    assert_eq!(check(&loose), Err(CertError::ConclusionMismatch));
}

fn planar_area_sample() -> (PlanarAreaSpec, Vec<Vec<CertRat>>) {
    let spec = PlanarAreaSpec {
        breakpoints: vec![r(0), r(1), r(2)],
        pieces: vec![
            PlanarAreaPiece {
                upper: poly(&[0, 1]),
                lower: poly(&[0, 0, 1]),
            },
            PlanarAreaPiece {
                upper: poly(&[0, 0, 1]),
                lower: poly(&[0, 1]),
            },
        ],
    };
    let antiderivs = vec![
        vec![r(0), r(0), q(1, 2), q(-1, 3)],
        vec![r(0), r(0), q(-1, 2), q(1, 3)],
    ];
    (spec, antiderivs)
}

#[test]
fn planar_area_q_accepts_piecewise() -> Result<(), CertError> {
    let (spec, antiderivs) = planar_area_sample();
    let ok_e = env(
        BaseSet::Reals,
        Completeness::Complete,
        CertExpr::PlanarArea { spec },
        Conclusion::PlanarAreaValue { area: r(1) },
        Witness::PlanarAreaQ {
            witness: PlanarAreaWitness { antiderivs },
        },
    );
    assert_eq!(ok_json(&ok_e)?, Verdict::Accepted);
    Ok(())
}

#[test]
fn planar_area_q_rejects_wrong_antideriv_and_crossing() {
    let (spec, mut bad_f) = planar_area_sample();
    bad_f[0][3] = q(-1, 2);
    let forged_f = env(
        BaseSet::Reals,
        Completeness::Complete,
        CertExpr::PlanarArea { spec },
        Conclusion::PlanarAreaValue { area: r(1) },
        Witness::PlanarAreaQ {
            witness: PlanarAreaWitness { antiderivs: bad_f },
        },
    );
    assert_eq!(check(&forged_f), Err(CertError::ConclusionMismatch));

    let crossing = env(
        BaseSet::Reals,
        Completeness::Complete,
        CertExpr::PlanarArea {
            spec: PlanarAreaSpec {
                breakpoints: vec![r(0), r(2)],
                pieces: vec![PlanarAreaPiece {
                    upper: poly(&[0, 0, 1]),
                    lower: poly(&[0, 1]),
                }],
            },
        },
        Conclusion::PlanarAreaValue { area: q(2, 3) },
        Witness::PlanarAreaQ {
            witness: PlanarAreaWitness {
                antiderivs: vec![vec![r(0), r(0), q(-1, 2), q(1, 3)]],
            },
        },
    );
    assert_eq!(check(&crossing), Err(CertError::ConclusionMismatch));
}

fn dioph_sample() -> DiophantineBoxSpec {
    DiophantineBoxSpec {
        bounds: vec![IntBound { lo: -3, hi: 3 }, IntBound { lo: -3, hi: 3 }],
        constraints: vec![
            DiophConstraint {
                kind: DiophConstraintKind::EqZero,
                poly: vec![mv(1, &[2, 0]), mv(1, &[0, 2]), mv(-5, &[0, 0])],
            },
            DiophConstraint {
                kind: DiophConstraintKind::GeZero,
                poly: vec![mv(1, &[1, 0])],
            },
        ],
    }
}

#[test]
fn diophantine_box_q_accepts_exact_solution_set() -> Result<(), CertError> {
    let sols = vec![vec![1, -2], vec![1, 2], vec![2, -1], vec![2, 1]];
    let ok_e = env(
        BaseSet::Integers,
        Completeness::Complete,
        CertExpr::DiophantineBox {
            spec: dioph_sample(),
        },
        Conclusion::DiophantineBoxResult {
            solutions: sols.clone(),
        },
        Witness::DiophantineBoxQ {
            witness: DiophantineBoxWitness {
                box_cardinality: 49,
                solutions: sols,
            },
        },
    );
    assert_eq!(ok_json(&ok_e)?, Verdict::Accepted);
    Ok(())
}

#[test]
fn diophantine_box_q_rejects_missing_tuple_and_oversized_box() {
    let spec = dioph_sample();
    let miss = vec![vec![1, -2], vec![1, 2], vec![2, -1]];
    let miss_e = env(
        BaseSet::Integers,
        Completeness::Complete,
        CertExpr::DiophantineBox { spec: spec.clone() },
        Conclusion::DiophantineBoxResult {
            solutions: miss.clone(),
        },
        Witness::DiophantineBoxQ {
            witness: DiophantineBoxWitness {
                box_cardinality: 49,
                solutions: miss,
            },
        },
    );
    assert_eq!(check(&miss_e), Err(CertError::ConclusionMismatch));

    let huge = env(
        BaseSet::Integers,
        Completeness::Complete,
        CertExpr::DiophantineBox {
            spec: DiophantineBoxSpec {
                bounds: vec![IntBound { lo: -50, hi: 50 }, IntBound { lo: -50, hi: 50 }],
                constraints: spec.constraints,
            },
        },
        Conclusion::DiophantineBoxResult {
            solutions: Vec::new(),
        },
        Witness::DiophantineBoxQ {
            witness: DiophantineBoxWitness {
                box_cardinality: 10_201,
                solutions: Vec::new(),
            },
        },
    );
    assert_eq!(
        check(&huge),
        Err(CertError::BudgetExceeded("lattice_points"))
    );
}
