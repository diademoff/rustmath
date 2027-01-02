//! Standalone checker and adversarial tampering tests for `math-cert::real::parametric`.

use math_cert::{
    CertError,
    real::{
        Limits, Location, Mode, Op, Point, Program, State, Term, Witness as RealWitness,
        parametric::{
            self, AlgebraicFiberWitness, BezoutWitness, Certificate, Decision, Degeneracy,
            FiberPoint, FiberSummary, FiberWitness, PairBezoutWitness, ParamCell, PolyDecomp,
            Quantifier, Report, Request, Witness,
        },
    },
};

type TestResult<T = ()> = std::result::Result<T, String>;

fn ok<T, E: std::fmt::Debug>(r: std::result::Result<T, E>) -> TestResult<T> {
    r.map_err(|e| format!("{e:?}"))
}

fn prog_ax_eq_1() -> Program {
    Program {
        terms: vec![
            Term::Variable { name: "a".into() },
            Term::Variable { name: "x".into() },
            Term::Apply {
                op: Op::Multiply,
                args: vec![0, 1],
            },
            Term::Number {
                decimal: "1".into(),
            },
            Term::Apply {
                op: Op::Equal,
                args: vec![2, 3],
            },
        ],
    }
}

fn prog_quad_sqrt2() -> Program {
    Program {
        terms: vec![
            Term::Variable { name: "x".into() },
            Term::Number {
                decimal: "2".into(),
            },
            Term::Apply {
                op: Op::Power,
                args: vec![0, 1],
            },
            Term::Variable { name: "a".into() },
            Term::Apply {
                op: Op::Multiply,
                args: vec![3, 0],
            },
            Term::Apply {
                op: Op::Add,
                args: vec![2, 4],
            },
            Term::Number {
                decimal: "1".into(),
            },
            Term::Apply {
                op: Op::Divide,
                args: vec![6, 1],
            },
            Term::Apply {
                op: Op::Add,
                args: vec![5, 7],
            },
            Term::Number {
                decimal: "0".into(),
            },
            Term::Apply {
                op: Op::Equal,
                args: vec![8, 9],
            },
        ],
    }
}

fn linear_request(quantifier: Quantifier) -> Request {
    Request {
        mode: Mode::School,
        parameter: "a".into(),
        variable: "x".into(),
        quantifier,
        predicate: prog_ax_eq_1(),
        assumptions: vec![],
    }
}

fn real_witness(basis: &[&str], points: Vec<Point>) -> RealWitness {
    RealWitness {
        power_relations: vec![],
        quadratics: vec![],
        levels: vec![],
        scales: vec![],
        basis: basis.iter().map(|s| (*s).to_owned()).collect(),
        points,
        power_images: vec![],
    }
}

fn valid_linear_cert(quantifier: Quantifier) -> TestResult<Certificate> {
    let request = linear_request(quantifier);
    let witness = Witness {
        parameter_line: real_witness(&["0", "1"], vec![Point::Rational { value: "0".into() }]),
        factors: vec![vec![vec!["-1".into()], vec!["0".into(), "1".into()]]],
        decompositions: vec![
            PolyDecomp {
                poly: vec![vec!["1".into()]],
                content: vec!["1".into()],
                powers: vec![],
            },
            PolyDecomp {
                poly: vec![vec!["-1".into()], vec!["0".into(), "1".into()]],
                content: vec!["1".into()],
                powers: vec![(0, 1)],
            },
        ],
        self_bezouts: vec![],
        pair_bezouts: vec![],
        fibers: vec![
            FiberWitness::Rational(real_witness(
                &["1", "1"],
                vec![Point::Rational { value: "-1".into() }],
            )),
            FiberWitness::Rational(real_witness(&["1"], vec![])),
            FiberWitness::Rational(real_witness(
                &["-1", "1"],
                vec![Point::Rational { value: "1".into() }],
            )),
        ],
    };
    let report = ok(parametric::replay(&request, &witness, Limits::default()))?;
    Ok(Certificate {
        version: parametric::VERSION,
        request,
        witness,
        report,
    })
}

fn irrational_fibers() -> Vec<FiberWitness> {
    let iso = |lo: &str, hi: &str, poly: &[&str]| Point::Isolated {
        lower: lo.into(),
        upper: hi.into(),
        polynomial: poly.iter().map(|s| (*s).to_owned()).collect(),
    };
    let cover = vec![vec!["0".into(), "1/2".into()], vec!["1".into()]];
    vec![
        FiberWitness::Rational(real_witness(
            &["1/2", "-3", "1"],
            vec![
                iso("0", "1", &["1/2", "-3", "1"]),
                iso("2", "3", &["1/2", "-3", "1"]),
            ],
        )),
        FiberWitness::Algebraic(AlgebraicFiberWitness {
            cover: cover.clone(),
            points: vec![FiberPoint::Isolated {
                lower: "1/2".into(),
                upper: "1".into(),
            }],
        }),
        FiberWitness::Rational(real_witness(&["1/2", "0", "1"], vec![])),
        FiberWitness::Algebraic(AlgebraicFiberWitness {
            cover,
            points: vec![FiberPoint::Isolated {
                lower: "-1".into(),
                upper: "-1/2".into(),
            }],
        }),
        FiberWitness::Rational(real_witness(
            &["1/2", "3", "1"],
            vec![
                iso("-3", "-2", &["1/2", "3", "1"]),
                iso("-1", "0", &["1/2", "3", "1"]),
            ],
        )),
    ]
}

fn irrational_param_line() -> RealWitness {
    let min_poly = vec!["-2".into(), "0".into(), "1".into()];
    real_witness(
        &["-2", "0", "1"],
        vec![
            Point::Isolated {
                lower: "-2".into(),
                upper: "-1".into(),
                polynomial: min_poly.clone(),
            },
            Point::Isolated {
                lower: "1".into(),
                upper: "2".into(),
                polynomial: min_poly,
            },
        ],
    )
}

fn valid_irrational_cert() -> TestResult<Certificate> {
    let request = Request {
        mode: Mode::School,
        parameter: "a".into(),
        variable: "x".into(),
        quantifier: Quantifier::ExistsUnique,
        predicate: prog_quad_sqrt2(),
        assumptions: vec![],
    };
    let f = vec![
        vec!["1".into()],
        vec!["0".into(), "2".into()],
        vec!["2".into()],
    ];
    let witness = Witness {
        parameter_line: irrational_param_line(),
        factors: vec![f.clone()],
        decompositions: vec![
            PolyDecomp {
                poly: vec![vec!["1".into()]],
                content: vec!["1".into()],
                powers: vec![],
            },
            PolyDecomp {
                poly: vec![vec!["2".into()]],
                content: vec!["2".into()],
                powers: vec![],
            },
            PolyDecomp {
                poly: f,
                content: vec!["1".into()],
                powers: vec![(0, 1)],
            },
        ],
        self_bezouts: vec![(
            0,
            BezoutWitness {
                u: vec![vec!["-4".into()]],
                v: vec![vec!["0".into(), "1".into()], vec!["2".into()]],
                r: vec!["-4".into(), "0".into(), "2".into()],
            },
        )],
        pair_bezouts: vec![],
        fibers: irrational_fibers(),
    };
    let report = ok(parametric::replay(&request, &witness, Limits::default()))?;
    Ok(Certificate {
        version: parametric::VERSION,
        request,
        witness,
        report,
    })
}

#[test]
fn valid_linear_and_irrational_certificates_verify_json_roundtrip() -> TestResult {
    let lin = valid_linear_cert(Quantifier::Exists)?;
    let json = ok(serde_json::to_string(&lin))?;
    let rep = ok(parametric::verify_json(
        &lin.request,
        &json,
        Limits::default(),
    ))?;
    assert_eq!(rep.decision, Decision::Conditional);
    assert_eq!(rep.counterexample_cell, Some(1));
    assert_eq!(
        rep.cells[1].degeneracies,
        vec![Degeneracy::LeadingCoefficientZero]
    );

    let irr = valid_irrational_cert()?;
    let json_irr = ok(serde_json::to_string(&irr))?;
    let rep_irr = ok(parametric::verify_json(
        &irr.request,
        &json_irr,
        Limits::default(),
    ))?;
    assert_eq!(rep_irr.decision, Decision::Conditional);
    assert_eq!(rep_irr.cells[1].quantified, State::True);
    assert_eq!(
        rep_irr.cells[1].degeneracies,
        vec![Degeneracy::RootCollision]
    );
    assert_eq!(rep_irr.cells[3].quantified, State::True);
    assert_eq!(
        rep_irr.cells[3].degeneracies,
        vec![Degeneracy::RootCollision]
    );
    Ok(())
}

#[test]
fn rejects_missing_critical_root_and_tampered_delineability() -> TestResult {
    let mut dropped = valid_linear_cert(Quantifier::Exists)?;
    dropped.witness.parameter_line = real_witness(&["1"], vec![]);
    dropped.witness.fibers = vec![dropped.witness.fibers[0].clone()];
    assert!(parametric::replay(&dropped.request, &dropped.witness, Limits::default()).is_err());

    let mut bad_decomp = valid_linear_cert(Quantifier::Exists)?;
    bad_decomp.witness.decompositions[1].content = vec!["2".into()];
    assert_eq!(
        parametric::replay(&bad_decomp.request, &bad_decomp.witness, Limits::default()),
        Err(CertError::ConclusionMismatch)
    );

    let mut missing_decomp = valid_linear_cert(Quantifier::Exists)?;
    missing_decomp.witness.decompositions.pop();
    assert_eq!(
        parametric::replay(
            &missing_decomp.request,
            &missing_decomp.witness,
            Limits::default()
        ),
        Err(CertError::CompletenessUnproved)
    );

    let mut missing_bez = valid_irrational_cert()?;
    missing_bez.witness.self_bezouts.clear();
    assert_eq!(
        parametric::replay(
            &missing_bez.request,
            &missing_bez.witness,
            Limits::default()
        ),
        Err(CertError::CompletenessUnproved)
    );

    let mut bad_bez = valid_irrational_cert()?;
    bad_bez.witness.self_bezouts[0].1.r = vec!["1".into()];
    assert_eq!(
        parametric::replay(&bad_bez.request, &bad_bez.witness, Limits::default()),
        Err(CertError::ConclusionMismatch)
    );

    let mut extra_pair = valid_linear_cert(Quantifier::Exists)?;
    extra_pair.witness.pair_bezouts.push(PairBezoutWitness {
        left: 0,
        right: 0,
        identity: BezoutWitness {
            u: vec![vec!["1".into()]],
            v: vec![vec!["1".into()]],
            r: vec!["1".into()],
        },
    });
    assert_eq!(
        parametric::replay(&extra_pair.request, &extra_pair.witness, Limits::default()),
        Err(CertError::CompletenessUnproved)
    );
    Ok(())
}

#[test]
fn rejects_tampered_algebraic_fiber_and_report_claims() -> TestResult {
    let mut drop_root = valid_irrational_cert()?;
    if let FiberWitness::Algebraic(ref mut af) = drop_root.witness.fibers[1] {
        af.points.clear();
    }
    assert_eq!(
        parametric::replay(&drop_root.request, &drop_root.witness, Limits::default()),
        Err(CertError::CompletenessUnproved)
    );

    let mut bad_box = valid_irrational_cert()?;
    if let FiberWitness::Algebraic(ref mut af) = bad_box.witness.fibers[1] {
        af.points = vec![FiberPoint::Isolated {
            lower: "2".into(),
            upper: "3".into(),
        }];
    }
    assert_eq!(
        parametric::replay(&bad_box.request, &bad_box.witness, Limits::default()),
        Err(CertError::CompletenessUnproved)
    );

    let mut padded_cover = valid_irrational_cert()?;
    if let FiberWitness::Algebraic(ref mut af) = padded_cover.witness.fibers[1] {
        af.cover.push(vec!["-2".into(), "0".into(), "1".into()]);
    }
    assert_eq!(
        parametric::replay(
            &padded_cover.request,
            &padded_cover.witness,
            Limits::default()
        ),
        Err(CertError::NonCanonicalWitness)
    );

    let mut swapped = valid_irrational_cert()?;
    swapped.witness.fibers[1] = FiberWitness::Rational(real_witness(&["1"], vec![]));
    assert_eq!(
        parametric::replay(&swapped.request, &swapped.witness, Limits::default()),
        Err(CertError::RouteMismatch)
    );

    let mut bad_rep = valid_linear_cert(Quantifier::Exists)?;
    bad_rep.report = Report {
        decision: Decision::AlwaysTrue,
        counterexample_cell: None,
        cells: vec![ParamCell {
            location: Location::Interior { sample: "0".into() },
            admitted: true,
            quantified: State::True,
            fiber: FiberSummary {
                admitted_cells: 1,
                true_points: 1,
                true_intervals: 0,
                false_cells: 0,
                undefined_cells: 0,
            },
            degeneracies: vec![],
        }],
    };
    assert_eq!(
        parametric::verify(&bad_rep.request, &bad_rep, Limits::default()),
        Err(CertError::ConclusionMismatch)
    );
    Ok(())
}

#[test]
fn rejects_envelope_tampering_and_tight_budgets() -> TestResult {
    let cert = valid_linear_cert(Quantifier::Exists)?;

    let other_req = linear_request(Quantifier::Forall);
    assert_eq!(
        parametric::verify(&other_req, &cert, Limits::default()),
        Err(CertError::ClaimMismatch)
    );

    let mut bad_ver = cert.clone();
    bad_ver.version = 99;
    assert_eq!(
        parametric::verify(&bad_ver.request, &bad_ver, Limits::default()),
        Err(CertError::UnsupportedVersion(99))
    );

    let raw = ok(serde_json::to_string(&cert))?;
    let dup = raw.replacen(r#""version":1,"#, r#""version":1,"version":1,"#, 1);
    assert!(parametric::verify_json(&cert.request, &dup, Limits::default()).is_err());

    let extra = raw.replacen(r#""version":1,"#, r#""version":1,"extra":true,"#, 1);
    assert!(parametric::verify_json(&cert.request, &extra, Limits::default()).is_err());

    let noncanon = raw.replacen(r#""value":"1""#, r#""value":"2/2""#, 1);
    assert!(parametric::verify_json(&cert.request, &noncanon, Limits::default()).is_err());

    let tight = Limits {
        operations: 5,
        ..Limits::default()
    };
    assert!(matches!(
        parametric::verify(&cert.request, &cert, tight),
        Err(CertError::BudgetExceeded(_))
    ));
    Ok(())
}
