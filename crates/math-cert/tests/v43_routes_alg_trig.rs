//! Conformance and adversarial tests for v4.3.0 LogExpSubstQ, AbsPiecewiseQ, and TrigIntervalQ.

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

fn log_exp_sample() -> (LogExpSubstSpec, LogExpSubstWitness) {
    let spec = LogExpSubstSpec {
        kind: LogExpSubstKind::ExpPos,
        base: r(2),
        poly_u: poly(&[-2, -1, -1, -1, 1]),
        positive_guards: Vec::new(),
    };
    let wit = LogExpSubstWitness {
        factorization: SplitFactorWitness {
            leading: r(1),
            factors: vec![rf(r(-1), 1), rf(r(2), 1)],
            pos_cofactor: Some(PosCofactorWitness {
                poly: poly(&[1, 0, 1]),
                pos_const: r(1),
                sos_terms: vec![sos(r(1), poly(&[0, 1]))],
            }),
        },
    };
    (spec, wit)
}

#[test]
fn log_exp_subst_q_accepts_exp_pos_and_log_any() -> Result<(), CertError> {
    let (spec, wit) = log_exp_sample();
    let e = env(
        BaseSet::Reals,
        Completeness::Complete,
        CertExpr::LogExpSubst { spec },
        Conclusion::LogExpSubstResult {
            kept_u: vec![r(2)],
            rejected_u: vec![r(-1)],
        },
        Witness::LogExpSubstQ { witness: wit },
    );
    assert_eq!(ok_json(&e)?, Verdict::Accepted);

    let log_e = env(
        BaseSet::Reals,
        Completeness::Complete,
        CertExpr::LogExpSubst {
            spec: LogExpSubstSpec {
                kind: LogExpSubstKind::LogAny,
                base: r(10),
                poly_u: poly(&[3, -4, 1]),
                positive_guards: vec![poly(&[-1, 1])],
            },
        },
        Conclusion::LogExpSubstResult {
            kept_u: vec![r(3)],
            rejected_u: vec![r(1)],
        },
        Witness::LogExpSubstQ {
            witness: LogExpSubstWitness {
                factorization: SplitFactorWitness {
                    leading: r(1),
                    factors: vec![rf(r(1), 1), rf(r(3), 1)],
                    pos_cofactor: None,
                },
            },
        },
    );
    assert_eq!(ok_json(&log_e)?, Verdict::Accepted);
    Ok(())
}

#[test]
fn log_exp_subst_q_rejects_kept_extraneous_and_bad_base() {
    let (spec, wit) = log_exp_sample();
    let keep_neg = env(
        BaseSet::Reals,
        Completeness::Complete,
        CertExpr::LogExpSubst { spec: spec.clone() },
        Conclusion::LogExpSubstResult {
            kept_u: vec![r(-1), r(2)],
            rejected_u: Vec::new(),
        },
        Witness::LogExpSubstQ {
            witness: wit.clone(),
        },
    );
    assert_eq!(check(&keep_neg), Err(CertError::ConclusionMismatch));

    let mut bad_base = spec;
    bad_base.base = r(1);
    let bad_e = env(
        BaseSet::Reals,
        Completeness::Complete,
        CertExpr::LogExpSubst { spec: bad_base },
        Conclusion::LogExpSubstResult {
            kept_u: vec![r(2)],
            rejected_u: vec![r(-1)],
        },
        Witness::LogExpSubstQ { witness: wit },
    );
    assert_eq!(check(&bad_e), Err(CertError::NonCanonicalWitness));
}

fn abs_linear_sample() -> (AbsPiecewiseSpec, AbsPiecewiseWitness) {
    let spec = AbsPiecewiseSpec {
        rel: CertRelOp::Le,
        abs_terms: vec![
            AbsWeightedTerm {
                weight: r(1),
                inner: poly(&[-1, 1]),
            },
            AbsWeightedTerm {
                weight: r(1),
                inner: poly(&[-3, 1]),
            },
        ],
        base_poly: poly(&[-4]),
    };
    let cell = |signs, p, lead, facs| AbsCellWitness {
        abs_signs: signs,
        piece_poly: p,
        factorization: Some(SplitFactorWitness {
            leading: lead,
            factors: facs,
            pos_cofactor: None,
        }),
    };
    let wit = AbsPiecewiseWitness {
        breakpoints: vec![r(1), r(3)],
        cells: vec![
            cell(vec![false, false], poly(&[0, -2]), r(-2), vec![rf(r(0), 1)]),
            cell(vec![true, false], poly(&[-2]), r(-2), Vec::new()),
            cell(vec![true, true], poly(&[-8, 2]), r(2), vec![rf(r(4), 1)]),
        ],
    };
    (spec, wit)
}

#[test]
fn abs_piecewise_q_accepts_linear_and_zero_piece() -> Result<(), CertError> {
    let (spec, wit) = abs_linear_sample();
    let e = env(
        BaseSet::Reals,
        Completeness::Complete,
        CertExpr::AbsPiecewise { spec },
        Conclusion::AbsPiecewiseResult {
            intervals: vec![iv(Some(r(0)), true, Some(r(4)), true)],
        },
        Witness::AbsPiecewiseQ { witness: wit },
    );
    assert_eq!(ok_json(&e)?, Verdict::Accepted);

    let zero_e = env(
        BaseSet::Reals,
        Completeness::Complete,
        CertExpr::AbsPiecewise {
            spec: AbsPiecewiseSpec {
                rel: CertRelOp::Le,
                abs_terms: vec![AbsWeightedTerm {
                    weight: r(1),
                    inner: poly(&[0, 1]),
                }],
                base_poly: poly(&[0, -1]),
            },
        },
        Conclusion::AbsPiecewiseResult {
            intervals: vec![iv(Some(r(0)), true, None, false)],
        },
        Witness::AbsPiecewiseQ {
            witness: AbsPiecewiseWitness {
                breakpoints: vec![r(0)],
                cells: vec![
                    AbsCellWitness {
                        abs_signs: vec![false],
                        piece_poly: poly(&[0, -2]),
                        factorization: Some(SplitFactorWitness {
                            leading: r(-2),
                            factors: vec![rf(r(0), 1)],
                            pos_cofactor: None,
                        }),
                    },
                    AbsCellWitness {
                        abs_signs: vec![true],
                        piece_poly: Vec::new(),
                        factorization: None,
                    },
                ],
            },
        },
    );
    assert_eq!(ok_json(&zero_e)?, Verdict::Accepted);
    Ok(())
}

#[test]
fn abs_piecewise_q_accepts_quadratic_cofactor() -> Result<(), CertError> {
    let outer = AbsCellWitness {
        abs_signs: vec![true],
        piece_poly: poly(&[-4, 0, 1]),
        factorization: Some(SplitFactorWitness {
            leading: r(1),
            factors: vec![rf(r(-2), 1), rf(r(2), 1)],
            pos_cofactor: None,
        }),
    };
    let mid = AbsCellWitness {
        abs_signs: vec![false],
        piece_poly: poly(&[-2, 0, -1]),
        factorization: Some(SplitFactorWitness {
            leading: r(-1),
            factors: Vec::new(),
            pos_cofactor: Some(PosCofactorWitness {
                poly: poly(&[2, 0, 1]),
                pos_const: r(2),
                sos_terms: vec![sos(r(1), poly(&[0, 1]))],
            }),
        }),
    };
    let quad_e = env(
        BaseSet::Reals,
        Completeness::Complete,
        CertExpr::AbsPiecewise {
            spec: AbsPiecewiseSpec {
                rel: CertRelOp::Lt,
                abs_terms: vec![AbsWeightedTerm {
                    weight: r(1),
                    inner: poly(&[-1, 0, 1]),
                }],
                base_poly: poly(&[-3]),
            },
        },
        Conclusion::AbsPiecewiseResult {
            intervals: vec![iv(Some(r(-2)), false, Some(r(2)), false)],
        },
        Witness::AbsPiecewiseQ {
            witness: AbsPiecewiseWitness {
                breakpoints: vec![r(-1), r(1)],
                cells: vec![outer.clone(), mid, outer],
            },
        },
    );
    assert_eq!(ok_json(&quad_e)?, Verdict::Accepted);
    Ok(())
}

#[test]
fn abs_piecewise_q_rejects_omitted_breakpoint_and_bad_endpoint() {
    let (spec, wit) = abs_linear_sample();
    let miss_bp = env(
        BaseSet::Reals,
        Completeness::Complete,
        CertExpr::AbsPiecewise { spec: spec.clone() },
        Conclusion::AbsPiecewiseResult {
            intervals: vec![iv(Some(r(0)), true, Some(r(4)), true)],
        },
        Witness::AbsPiecewiseQ {
            witness: AbsPiecewiseWitness {
                breakpoints: vec![r(3)],
                cells: vec![wit.cells[0].clone(), wit.cells[2].clone()],
            },
        },
    );
    assert_eq!(check(&miss_bp), Err(CertError::ConclusionMismatch));

    let bad_end = env(
        BaseSet::Reals,
        Completeness::Complete,
        CertExpr::AbsPiecewise { spec },
        Conclusion::AbsPiecewiseResult {
            intervals: vec![iv(Some(r(0)), false, Some(r(4)), true)],
        },
        Witness::AbsPiecewiseQ { witness: wit },
    );
    assert_eq!(check(&bad_end), Err(CertError::ConclusionMismatch));
}

fn trig_pt() -> TrigWitnessPoint {
    TrigWitnessPoint {
        half_tan: q(1, 2),
        cos_val: q(3, 5),
        sin_val: q(4, 5),
    }
}

#[test]
fn trig_interval_q_accepts_complete_and_sound_only() -> Result<(), CertError> {
    let pt = trig_pt();
    let eq_e = env(
        BaseSet::Reals,
        Completeness::Complete,
        CertExpr::TrigInterval {
            spec: TrigIntervalSpec {
                kind: TrigIntervalKind::Equation,
                trig_poly: vec![mv(5, &[1, 0]), mv(-3, &[0, 0])],
                t_lo: r(0),
                t_hi: r(1),
            },
        },
        Conclusion::TrigIntervalResult {
            points: vec![pt.clone()],
        },
        Witness::TrigIntervalQ {
            witness: TrigIntervalWitness {
                points: vec![pt.clone()],
                complete_factor: Some(SplitFactorWitness {
                    leading: r(-8),
                    factors: vec![rf(q(-1, 2), 1), rf(q(1, 2), 1)],
                    pos_cofactor: None,
                }),
            },
        },
    );
    assert_eq!(ok_json(&eq_e)?, Verdict::Accepted);

    let ineq_e = env(
        BaseSet::Reals,
        Completeness::SoundOnly,
        CertExpr::TrigInterval {
            spec: TrigIntervalSpec {
                kind: TrigIntervalKind::InequalityGe,
                trig_poly: vec![mv(5, &[1, 0]), mv(5, &[0, 1]), mv(-7, &[0, 0])],
                t_lo: r(0),
                t_hi: r(1),
            },
        },
        Conclusion::TrigIntervalResult {
            points: vec![pt.clone()],
        },
        Witness::TrigIntervalQ {
            witness: TrigIntervalWitness {
                points: vec![pt],
                complete_factor: None,
            },
        },
    );
    assert_eq!(ok_json(&ineq_e)?, Verdict::Accepted);
    Ok(())
}

#[test]
fn trig_interval_q_rejects_unproved_and_off_circle() {
    let pt = trig_pt();
    let unproved = env(
        BaseSet::Reals,
        Completeness::Complete,
        CertExpr::TrigInterval {
            spec: TrigIntervalSpec {
                kind: TrigIntervalKind::Equation,
                trig_poly: vec![mv(5, &[1, 0]), mv(-3, &[0, 0])],
                t_lo: r(0),
                t_hi: r(1),
            },
        },
        Conclusion::TrigIntervalResult {
            points: vec![pt.clone()],
        },
        Witness::TrigIntervalQ {
            witness: TrigIntervalWitness {
                points: vec![pt],
                complete_factor: None,
            },
        },
    );
    assert_eq!(check(&unproved), Err(CertError::CompletenessUnproved));

    let off = TrigWitnessPoint {
        half_tan: q(1, 2),
        cos_val: q(4, 5),
        sin_val: q(4, 5),
    };
    let bad = env(
        BaseSet::Reals,
        Completeness::SoundOnly,
        CertExpr::TrigInterval {
            spec: TrigIntervalSpec {
                kind: TrigIntervalKind::InequalityGe,
                trig_poly: vec![mv(5, &[1, 0]), mv(5, &[0, 1]), mv(-7, &[0, 0])],
                t_lo: r(0),
                t_hi: r(1),
            },
        },
        Conclusion::TrigIntervalResult {
            points: vec![off.clone()],
        },
        Witness::TrigIntervalQ {
            witness: TrigIntervalWitness {
                points: vec![off],
                complete_factor: None,
            },
        },
    );
    assert_eq!(check(&bad), Err(CertError::ConclusionMismatch));
}
