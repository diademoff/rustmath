//! Independent, manually supplied claims. No solver or parser is linked.

use math_cert::{CertError, real::*};

type Result<T = ()> = std::result::Result<T, CertError>;

fn x() -> Term {
    Term::Variable { name: "x".into() }
}
fn n(decimal: &str) -> Term {
    Term::Number {
        decimal: decimal.into(),
    }
}
fn apply(op: Op, args: &[u32]) -> Term {
    Term::Apply {
        op,
        args: args.to_vec(),
    }
}
fn program(terms: Vec<Term>) -> Program {
    Program { terms }
}
fn query(goal: Goal, inputs: Vec<Program>) -> Request {
    Request {
        mode: Mode::School,
        variable: "x".into(),
        goal,
        inputs,
        assumptions: vec![],
    }
}
fn rational(value: &str) -> Point {
    Point::Rational {
        value: value.into(),
    }
}
fn witness(basis: &[&str], roots: &[&str]) -> Witness {
    Witness {
        levels: vec![],
        scales: vec![],
        quadratics: vec![],
        power_relations: vec![],
        power_images: vec![],
        basis: basis.iter().map(|s| s.to_string()).collect(),
        points: roots.iter().map(|s| rational(s)).collect(),
    }
}
#[path = "real/exponential_brackets.rs"]
mod exponential_brackets;
#[path = "real/quadratics.rs"]
mod quadratics;
fn with_relation(mut w: Witness, relation: (i64, i64, u32)) -> Witness {
    w.power_relations.push(relation);
    w
}
fn with_scales(scales: &[&str], mut w: Witness) -> Witness {
    w.scales = scales.iter().map(|s| s.to_string()).collect();
    w
}
fn with_levels(levels: &[&str], basis: &[&str], points: &[&str]) -> Witness {
    Witness {
        levels: levels.iter().map(|s| s.to_string()).collect(),
        ..witness(basis, points)
    }
}
fn bracket(a: &str, b: &str, p: &[&str]) -> Point {
    Point::Isolated {
        lower: a.into(),
        upper: b.into(),
        polynomial: p.iter().map(|s| s.to_string()).collect(),
    }
}
fn run(q: &Request, w: &Witness) -> Result<Report> {
    replay(q, w, Limits::default())
}
fn signs(r: &Report) -> Vec<State> {
    r.cells.iter().map(|c| c.left).collect()
}
fn proof(q: Request, w: Witness) -> Result<Certificate> {
    let report = run(&q, &w)?;
    Ok(Certificate {
        version: VERSION,
        request: q,
        witness: w,
        report,
    })
}

#[test]
fn the_same_hole_has_different_consequences_for_different_claims() -> Result {
    let fraction = program(vec![x(), apply(Op::Divide, &[0, 0])]);
    let mut q = query(Goal::Strict, vec![fraction, program(vec![n("1")])]);
    let w = witness(&["0", "1"], &["0"]);
    let result = run(&q, &w)?;
    assert_eq!(result.decision, Decision::Counterexample { cell: 1 });
    assert_eq!(result.cells[1].left, State::Undefined);
    assert_eq!(result.cells[1].right, State::Defined);
    q.goal = Goal::Common;
    assert_eq!(run(&q, &w)?.decision, Decision::Established);
    q.goal = Goal::Strict;
    q.assumptions
        .push(program(vec![x(), n("0"), apply(Op::NotEqual, &[0, 1])]));
    let checked = run(&q, &w)?;
    assert!(!checked.cells[1].admitted);
    assert_eq!(checked.decision, Decision::Established);
    assert_eq!(
        run(&q, &witness(&["1"], &[])),
        Err(CertError::CompletenessUnproved)
    );
    Ok(())
}

#[test]
fn implication_does_not_close_the_reverse_obligation() -> Result {
    let lhs = program(vec![
        x(),
        n("2"),
        apply(Op::Power, &[0, 1]),
        apply(Op::Equal, &[2, 0]),
    ]);
    let rhs = program(vec![x(), n("1"), apply(Op::Equal, &[0, 1])]);
    let w = witness(&["0", "-1", "1"], &["0", "1"]);
    let mut q = query(Goal::Implies, vec![lhs, rhs]);
    assert_eq!(run(&q, &w)?.decision, Decision::Counterexample { cell: 1 });
    q.inputs.reverse();
    assert_eq!(run(&q, &w)?.decision, Decision::Established);
    q.goal = Goal::Solutions;
    assert_eq!(run(&q, &w)?.decision, Decision::Counterexample { cell: 1 });
    Ok(())
}

#[test]
fn isolated_points_detect_even_multiplicity_and_original_poles() -> Result {
    let mut p = vec![
        x(),
        n("2"),
        apply(Op::Power, &[0, 1]),
        apply(Op::Subtract, &[2, 1]),
    ];
    let basis = ["-2", "0", "1"];
    let mut w = witness(&basis, &[]);
    w.points = vec![bracket("-2", "-1", &basis), bracket("1", "2", &basis)];
    let mut repeated = p.clone();
    repeated.extend([apply(Op::Power, &[3, 1]), n("0"), apply(Op::Equal, &[4, 5])]);
    let q = query(Goal::Solve, vec![program(repeated)]);
    use State::{False, True, Undefined};
    assert_eq!(signs(&run(&q, &w)?), vec![False, True, False, True, False]);
    p.extend([
        apply(Op::Divide, &[3, 3]),
        n("1"),
        apply(Op::Equal, &[4, 5]),
    ]);
    let q = query(Goal::Solve, vec![program(p)]);
    assert_eq!(
        signs(&run(&q, &w)?),
        vec![True, Undefined, True, Undefined, True]
    );
    assert_eq!(
        run(&q, &witness(&["1"], &[])),
        Err(CertError::CompletenessUnproved)
    );
    Ok(())
}

#[test]
fn real_boxes_cannot_overlap_or_count_a_root_twice() -> Result {
    let q = query(Goal::Sign, vec![program(vec![x()])]);
    let valid = witness(&["0", "-1", "1"], &["0", "1"]);
    run(&q, &valid)?;
    let mut w = valid.clone();
    w.points[1] = bracket("-1", "1/2", &["0", "1"]);
    assert_eq!(run(&q, &w), Err(CertError::NonCanonicalWitness));
    for roots in [vec!["0", "0"], vec!["1", "0"], vec!["0", "2"], vec!["0"]] {
        assert!(run(&q, &witness(&["0", "-1", "1"], &roots)).is_err());
    }
    let mut bad = valid.clone();
    bad.points[1] = bracket("1/2", "2", &["-3/2", "1"]);
    assert_eq!(run(&q, &bad), Err(CertError::CompletenessUnproved));
    bad.points[1] = bracket("1", "2", &["-1", "1"]);
    assert_eq!(run(&q, &bad), Err(CertError::CompletenessUnproved));
    assert_eq!(
        run(&q, &witness(&["0", "0", "1"], &["0"])),
        Err(CertError::NonCanonicalWitness)
    );
    Ok(())
}

#[test]
fn square_root_signs_discard_an_extraneous_candidate() -> Result {
    let q = query(
        Goal::Solve,
        vec![program(vec![
            x(),
            n("2"),
            apply(Op::Add, &[0, 1]),
            apply(Op::Sqrt, &[2]),
            apply(Op::Equal, &[3, 0]),
        ])],
    );
    // x (x+2) (x+1) (x-2)
    let w = witness(&["0", "-4", "-4", "1", "1"], &["-2", "-1", "0", "2"]);
    let r = run(&q, &w)?;
    assert_eq!(r.cells[0].left, State::Undefined);
    assert_eq!(r.cells[3].left, State::False);
    assert_eq!(r.cells[7].left, State::True);
    assert_eq!(r.cells.iter().filter(|c| c.left == State::True).count(), 1);
    Ok(())
}

#[test]
fn no_real_domain_and_contradiction_are_distinct() -> Result {
    let nowhere = program(vec![n("1"), n("0"), apply(Op::Divide, &[0, 1])]);
    let w = witness(&["1"], &[]);
    let mut q = query(Goal::Common, vec![nowhere.clone(), nowhere]);
    assert_eq!(run(&q, &w)?.decision, Decision::NoCommonDomain);
    q.goal = Goal::Strict;
    assert_eq!(run(&q, &w)?.decision, Decision::Established);
    q.assumptions
        .push(program(vec![n("1"), n("0"), apply(Op::Less, &[0, 1])]));
    assert_eq!(run(&q, &w)?.decision, Decision::InconsistentAssumptions);
    let is_false = program(vec![n("0"), n("1"), apply(Op::Equal, &[0, 1])]);
    let is_unknown = program(vec![
        n("1"),
        n("0"),
        apply(Op::Divide, &[0, 1]),
        apply(Op::Equal, &[2, 1]),
    ]);
    let mut q = query(Goal::Solutions, vec![is_false, is_unknown]);
    assert_eq!(run(&q, &w)?.decision, Decision::Established);
    q.goal = Goal::Strict;
    assert_eq!(run(&q, &w)?.decision, Decision::Counterexample { cell: 0 });
    Ok(())
}

#[test]
fn division_and_zero_power_retain_the_original_domain() -> Result {
    let q = query(
        Goal::Solve,
        vec![program(vec![
            x(),
            n("1"),
            n("2"),
            apply(Op::Subtract, &[0, 2]),
            apply(Op::Add, &[0, 1]),
            apply(Op::Divide, &[3, 4]),
            apply(Op::Divide, &[1, 5]),
            n("0"),
            apply(Op::GreaterEqual, &[6, 7]),
        ])],
    );
    let w = witness(&["-2", "-1", "1"], &["-1", "2"]);
    use State::{False, True, Undefined};
    assert_eq!(
        signs(&run(&q, &w)?),
        vec![True, Undefined, False, Undefined, True]
    );
    let q = query(
        Goal::Solve,
        vec![program(vec![
            x(),
            n("0"),
            apply(Op::Power, &[0, 1]),
            n("1"),
            apply(Op::Equal, &[2, 3]),
        ])],
    );
    assert_eq!(
        signs(&run(&q, &witness(&["0", "1"], &["0"]))?),
        vec![True, Undefined, True]
    );
    Ok(())
}

#[test]
fn corruption_is_detected_after_decoding_a_well_formed_payload() -> Result {
    let q = query(Goal::Sign, vec![program(vec![x()])]);
    let c = proof(q.clone(), witness(&["0", "1"], &["0"]))?;
    let json = serde_json::to_string(&c).map_err(|_| CertError::ConclusionMismatch)?;
    assert_eq!(verify_json(&q, &json, Limits::default())?, c.report);
    let duplicate = json.replacen('{', r#"{"version":2,"#, 1);
    assert_eq!(
        verify_json(&q, &duplicate, Limits::default()),
        Err(CertError::DuplicateKey)
    );
    let extra = json.replacen('{', r#"{"unknown":2,"#, 1);
    assert!(matches!(
        decode(&extra),
        Err(CertError::MalformedEnvelope(_))
    ));
    for invalid in [
        json.replace(r#""established""#, r#""established","extra":5"#),
        json.replace(r#""defined""#, r#"{"defined":null}"#),
        json.replace(r#""sign""#, r#"{"sign":null}"#),
        json.replace(r#""school""#, r#"{"school":null}"#),
    ] {
        assert!(decode(&invalid).is_err(), "{invalid}");
    }
    let mut altered = c.clone();
    altered
        .request
        .assumptions
        .push(program(vec![x(), n("0"), apply(Op::Greater, &[0, 1])]));
    assert_eq!(
        verify(&q, &altered, Limits::default()),
        Err(CertError::ClaimMismatch)
    );
    let mut altered = c.clone();
    altered.report.cells[1].left = State::Undefined;
    assert_eq!(
        verify(&q, &altered, Limits::default()),
        Err(CertError::ConclusionMismatch)
    );
    let mut altered = c;
    altered.witness.points[0] = rational("0/2");
    assert_eq!(
        verify(&q, &altered, Limits::default()),
        Err(CertError::NonCanonicalRational)
    );
    Ok(())
}

#[test]
fn malformed_programs_and_limit_failures_never_grant_a_verdict() -> Result {
    let w = witness(&["0", "1"], &["0"]);
    let request = |v| query(Goal::Sign, vec![program(v)]);
    for invalid in [
        vec![x(), x()],
        vec![apply(Op::Negate, &[0])],
        vec![x(), apply(Op::Divide, &[0])],
        vec![n("01")],
    ] {
        assert!(run(&request(invalid), &w).is_err());
    }
    let q = request(vec![x()]);
    let limits = Limits {
        operations: 2,
        ..Limits::default()
    };
    assert_eq!(
        replay(&q, &w, limits),
        Err(CertError::BudgetExceeded("operations"))
    );
    assert_eq!(
        replay_with(&q, &w, Limits::default(), &mut |_, _| Err(
            CertError::BudgetExceeded("interrupted")
        )),
        Err(CertError::BudgetExceeded("interrupted"))
    );
    Ok(())
}

#[path = "real/point.rs"]
mod point;

#[path = "real/analysis.rs"]
mod variation;

#[path = "real/bounds.rs"]
mod extrema;

#[path = "real/section.rs"]
mod composed;

#[path = "real/graph.rs"]
mod graph;

#[test]
fn losing_either_sign_branch_invalidates_a_power_comparison() -> Result {
    let q = query(
        Goal::Solve,
        vec![program(vec![
            x(),
            n("2"),
            n("3"),
            apply(Op::Divide, &[1, 2]),
            apply(Op::Power, &[0, 3]),
            n("1"),
            apply(Op::Equal, &[4, 5]),
        ])],
    );
    let w = witness(&["0", "-1", "0", "1"], &["-1", "0", "1"]);
    use State::{False, True};
    assert_eq!(
        signs(&run(&q, &w)?),
        [False, True, False, False, False, True, False]
    );
    for missing in [
        witness(&["0", "-1", "1"], &["0", "1"]),
        witness(&["0", "1", "1"], &["-1", "0"]),
    ] {
        assert!(run(&q, &missing).is_err());
    }
    Ok(())
}

#[test]
fn signs_are_checked_before_composition_at_zero_and_negative_bases() -> Result {
    let q = |power| {
        query(
            Goal::Solve,
            vec![program(vec![
                n("4"),
                x(),
                apply(Op::Root, &[0, 1]),
                n(power),
                apply(Op::Power, &[2, 3]),
                n("1"),
                apply(Op::Equal, &[4, 5]),
            ])],
        )
    };
    let w = witness(&["0", "-1", "1"], &["0", "1"]);
    use State::{False, True, Undefined};
    assert_eq!(
        signs(&run(&q("4"), &w)?),
        [Undefined, False, False, True, False]
    );
    assert_eq!(
        signs(&run(&q("0"), &w)?),
        [Undefined, Undefined, True, True, True]
    );
    assert!(run(&q("0"), &witness(&["1"], &[])).is_err());
    Ok(())
}

#[path = "real/tower.rs"]
mod tower;

#[path = "real/basis.rs"]
mod basis;

#[path = "real/same_base.rs"]
mod same_base;

#[path = "real/logarithm.rs"]
mod logarithm;

#[path = "real/lin_combo.rs"]
mod lin_combo;
#[path = "real/log_laws.rs"]
mod log_laws;

#[path = "real/stage15_laws.rs"]
mod stage15_laws;

#[path = "real/shifted_sums.rs"]
mod shifted_sums;
