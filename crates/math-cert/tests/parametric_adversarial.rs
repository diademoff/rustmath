//! Adversarial factor-primitivity, unused-factor forgery, and shared-DAG DoS
//! tests for `math-cert::real::parametric`.

use math_cert::{
    CertError,
    real::{
        Limits, Mode, Op, Point, Program, Term, Witness as RealWitness,
        parametric::{
            self, BezoutWitness, Decision, FiberWitness, PairBezoutWitness, PolyDecomp, Quantifier,
            Request, Witness,
        },
    },
};

type TestResult<T = ()> = std::result::Result<T, String>;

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

fn make_req(quantifier: Quantifier, terms: Vec<Term>) -> Request {
    Request {
        mode: Mode::School,
        parameter: "a".into(),
        variable: "x".into(),
        quantifier,
        predicate: Program { terms },
        assumptions: vec![],
    }
}

fn one_decomp() -> PolyDecomp {
    PolyDecomp {
        poly: vec![vec!["1".into()]],
        content: vec!["1".into()],
        powers: vec![],
    }
}

#[test]
fn rejects_unused_factor_root_collision_forgery() {
    let x_eq_0 = make_req(
        Quantifier::Exists,
        vec![
            Term::Variable { name: "x".into() },
            Term::Number {
                decimal: "0".into(),
            },
            Term::Apply {
                op: Op::Equal,
                args: vec![0, 1],
            },
        ],
    );
    let line0 = real_witness(&["0", "1"], vec![Point::Rational { value: "0".into() }]);
    let forged = Witness {
        parameter_line: line0.clone(),
        factors: vec![
            vec![vec![], vec!["1".into()]],
            vec![vec!["0".into(), "-1".into()], vec![], vec!["1".into()]],
        ],
        decompositions: vec![
            one_decomp(),
            PolyDecomp {
                poly: vec![vec![], vec!["1".into()]],
                content: vec!["1".into()],
                powers: vec![(0, 1)],
            },
        ],
        self_bezouts: vec![(
            1,
            BezoutWitness {
                u: vec![vec!["-2".into()]],
                v: vec![vec![], vec!["1".into()]],
                r: vec!["0".into(), "2".into()],
            },
        )],
        pair_bezouts: vec![PairBezoutWitness {
            left: 0,
            right: 1,
            identity: BezoutWitness {
                u: vec![vec![], vec!["-1".into()]],
                v: vec![vec!["1".into()]],
                r: vec!["0".into(), "-1".into()],
            },
        }],
        fibers: vec![
            FiberWitness::Rational(line0.clone()),
            FiberWitness::Rational(line0.clone()),
            FiberWitness::Rational(line0),
        ],
    };
    assert_eq!(
        parametric::replay(&x_eq_0, &forged, Limits::default()),
        Err(CertError::NonCanonicalWitness)
    );
}

#[test]
fn rejects_non_primitive_factor_collision_suppression() {
    let req = make_req(
        Quantifier::Exists,
        vec![
            Term::Variable { name: "a".into() },
            Term::Number {
                decimal: "1".into(),
            },
            Term::Apply {
                op: Op::Subtract,
                args: vec![0, 1],
            },
            Term::Variable { name: "x".into() },
            Term::Apply {
                op: Op::Subtract,
                args: vec![3, 1],
            },
            Term::Apply {
                op: Op::Multiply,
                args: vec![2, 4],
            },
            Term::Number {
                decimal: "0".into(),
            },
            Term::Apply {
                op: Op::Equal,
                args: vec![5, 6],
            },
        ],
    );
    let line1 = real_witness(&["-1", "1"], vec![Point::Rational { value: "1".into() }]);
    let non_prim_f = vec![vec!["1".into(), "-1".into()], vec!["-1".into(), "1".into()]];
    let witness = Witness {
        parameter_line: line1.clone(),
        factors: vec![non_prim_f.clone()],
        decompositions: vec![
            one_decomp(),
            PolyDecomp {
                poly: non_prim_f,
                content: vec!["1".into()],
                powers: vec![(0, 1)],
            },
        ],
        self_bezouts: vec![],
        pair_bezouts: vec![],
        fibers: vec![
            FiberWitness::Rational(line1.clone()),
            FiberWitness::Rational(real_witness(&["1"], vec![])),
            FiberWitness::Rational(line1),
        ],
    };
    assert_eq!(
        parametric::replay(&req, &witness, Limits::default()),
        Err(CertError::NonCanonicalWitness)
    );
}

#[test]
fn shared_dag_stays_linear_without_exponential_blowup() -> TestResult {
    let mut terms = vec![
        Term::Number {
            decimal: "1".into(),
        },
        Term::Apply {
            op: Op::Divide,
            args: vec![0, 0],
        },
    ];
    for i in 1..30u32 {
        terms.push(Term::Apply {
            op: Op::Subtract,
            args: vec![i, i],
        });
    }
    let zero_slot = (terms.len() - 1) as u32;
    terms.push(Term::Apply {
        op: Op::Equal,
        args: vec![zero_slot, zero_slot],
    });
    let eq_slot = (terms.len() - 1) as u32;
    for i in 0..30u32 {
        terms.push(Term::Apply {
            op: Op::And,
            args: vec![eq_slot + i, eq_slot + i],
        });
    }
    let dag_req = make_req(Quantifier::Forall, terms);
    let dag_w = Witness {
        parameter_line: real_witness(&["1"], vec![]),
        factors: vec![],
        decompositions: vec![one_decomp()],
        self_bezouts: vec![],
        pair_bezouts: vec![],
        fibers: vec![FiberWitness::Rational(real_witness(&["1"], vec![]))],
    };
    let rep =
        parametric::replay(&dag_req, &dag_w, Limits::default()).map_err(|e| format!("{e:?}"))?;
    assert_eq!(rep.decision, Decision::AlwaysTrue);
    Ok(())
}
