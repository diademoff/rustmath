use math_tutor::{
    Answer, Presentation, QuadraticAnswer, QuadraticLesson, QuadraticMove, quadratic,
};
use rustmath::{
    Budget, Error, Goal, Interpretation, Limits, Profile, Query, Rational as Q, Resource, Result,
    Session, Status,
};

fn teach(text: &str) -> Result<QuadraticLesson> {
    quadratic(text, Presentation::Full, &mut Budget::new(Limits::MOBILE))?
        .ok_or(Error::Invalid("expected a quadratic equation"))
}

fn check_chain(lesson: &QuadraticLesson) -> Vec<&str> {
    let mut current = lesson.source();
    let mut shown = Vec::new();
    assert_eq!(lesson.endpoint().conclusion().status, Status::Certified);
    for step in lesson.steps() {
        assert_eq!(step.before(), current);
        assert!(step.proof().accepted());
        assert_ne!(step.before(), step.after());
        current = step.after();
        shown.push(current);
    }
    shown
}

fn assert_trace(cases: &[(&str, &[&str])]) -> Result<()> {
    for &(input, outputs) in cases {
        let lesson = teach(input)?;
        let shown = check_chain(&lesson);
        assert_eq!(shown, outputs, "{input}");
        let expected_end = match lesson.answer() {
            QuadraticAnswer::TwoRational { equation, .. }
            | QuadraticAnswer::TwoRadical { equation, .. }
            | QuadraticAnswer::Double { equation, .. }
            | QuadraticAnswer::Linear(Answer::Unique { equation, .. }) => Some(equation.as_str()),
            QuadraticAnswer::NoRealRoots { .. } => Some("0 = 1"),
            QuadraticAnswer::Linear(Answer::AllReals | Answer::Empty) => None,
        };
        if let Some(end) = expected_end {
            assert_eq!(shown.last().copied(), Some(end), "{input}");
        }
    }
    Ok(())
}

#[test]
fn show_pure_and_completed_square_steps() -> Result<()> {
    assert_trace(&[
        ("x^2=9", &[r"x = -3 \lor x = 3"]),
        ("x^2=0", &["x = 0"]),
        ("x^2=-1", &["0 = 1"]),
        ("x^2=2", &[r"x = -\sqrt{2} \lor x = \sqrt{2}"]),
        ("x^2-9=0", &["x^{2} = 9", r"x = -3 \lor x = 3"]),
        ("2x^2=8", &["x^{2} = 4", r"x = -2 \lor x = 2"]),
        ("-x^2=-4", &["x^{2} = 4", r"x = -2 \lor x = 2"]),
        (
            "0=x^2-4",
            &["x^{2} - 4 = 0", "x^{2} = 4", r"x = -2 \lor x = 2"],
        ),
        (
            "(x-1)^2=4",
            &[r"x - 1 = -2 \lor x - 1 = 2", r"x = -1 \lor x = 3"],
        ),
        ("(x-1)^2=0", &["x - 1 = 0", "x = 1"]),
        ("(x+2)^2=-3", &["0 = 1"]),
        (
            "(x-1)^2=2",
            &[
                r"x - 1 = -\sqrt{2} \lor x - 1 = \sqrt{2}",
                r"x = 1 - \sqrt{2} \lor x = 1 + \sqrt{2}",
            ],
        ),
        (r"\frac{-x^2}{2}=-2", &["x^{2} = 4", r"x = -2 \lor x = 2"]),
        (
            "(2x)^2=9",
            &[
                r"4 \cdot x^{2} = 9",
                r"x^{2} = \frac{9}{4}",
                r"x = -\frac{3}{2} \lor x = \frac{3}{2}",
            ],
        ),
        (
            "x^2+2x^2=12",
            &[r"3 \cdot x^{2} = 12", "x^{2} = 4", r"x = -2 \lor x = 2"],
        ),
    ])
}

#[test]
fn show_general_completing_the_square_steps() -> Result<()> {
    assert_trace(&[
        ("x^2-2x+1=0", &["(x - 1)^{2} = 0", "x - 1 = 0", "x = 1"]),
        (
            "4x^2-4x+1=0",
            &[
                r"x^{2} - x + \frac{1}{4} = 0",
                r"(x - \frac{1}{2})^{2} = 0",
                r"x - \frac{1}{2} = 0",
                r"x = \frac{1}{2}",
            ],
        ),
        (
            "x^2-2x-1=0",
            &[
                r"x^{2} - 2 \cdot x = 1",
                r"x^{2} - 2 \cdot x + 1 = 2",
                "(x - 1)^{2} = 2",
                r"x - 1 = -\sqrt{2} \lor x - 1 = \sqrt{2}",
                r"x = 1 - \sqrt{2} \lor x = 1 + \sqrt{2}",
            ],
        ),
        (
            "x^2+2x+5=0",
            &[
                r"x^{2} + 2 \cdot x = -5",
                r"x^{2} + 2 \cdot x + 1 = -4",
                "(x + 1)^{2} = -4",
                "0 = 1",
            ],
        ),
        (
            "2(x-1)^2=8",
            &[
                r"2 \cdot x^{2} - 4 \cdot x + 2 = 8",
                r"x^{2} - 2 \cdot x + 1 = 4",
                "(x - 1)^{2} = 4",
                r"x - 1 = -2 \lor x - 1 = 2",
                r"x = -1 \lor x = 3",
            ],
        ),
        (
            "(x-2)(x-3)=0",
            &[
                r"x^{2} - 5 \cdot x + 6 = 0",
                r"x^{2} - 5 \cdot x = -6",
                r"x^{2} - 5 \cdot x + \frac{25}{4} = \frac{1}{4}",
                r"(x - \frac{5}{2})^{2} = \frac{1}{4}",
                r"x - \frac{5}{2} = -\frac{1}{2} \lor x - \frac{5}{2} = \frac{1}{2}",
                r"x = 2 \lor x = 3",
            ],
        ),
    ])
}

#[test]
fn show_balanced_and_named_variable_steps() -> Result<()> {
    assert_trace(&[
        (
            "0=2(x^2-1)",
            &[
                r"0 = 2 \cdot x^{2} - 2",
                r"2 \cdot x^{2} - 2 = 0",
                r"2 \cdot x^{2} = 2",
                "x^{2} = 1",
                r"x = -1 \lor x = 1",
            ],
        ),
        (
            "3x^2+2x+1=x^2-4x+9",
            &[
                r"2 \cdot x^{2} + 6 \cdot x + 1 = 9",
                r"2 \cdot x^{2} + 6 \cdot x = 8",
                r"x^{2} + 3 \cdot x = 4",
                r"x^{2} + 3 \cdot x + \frac{9}{4} = \frac{25}{4}",
                r"(x + \frac{3}{2})^{2} = \frac{25}{4}",
                r"x + \frac{3}{2} = -\frac{5}{2} \lor x + \frac{3}{2} = \frac{5}{2}",
                r"x = -4 \lor x = 1",
            ],
        ),
        (
            "-2x^2+5x-2=0",
            &[
                r"-(2 \cdot x^{2}) + 5 \cdot x = 2",
                r"x^{2} - \frac{5}{2} \cdot x = -1",
                r"x^{2} - \frac{5}{2} \cdot x + \frac{25}{16} = \frac{9}{16}",
                r"(x - \frac{5}{4})^{2} = \frac{9}{16}",
                r"x - \frac{5}{4} = -\frac{3}{4} \lor x - \frac{5}{4} = \frac{3}{4}",
                r"x = \frac{1}{2} \lor x = 2",
            ],
        ),
        (
            "t^2-3=0",
            &["t^{2} = 3", r"t = -\sqrt{3} \lor t = \sqrt{3}"],
        ),
        (
            "y_1^2+2y_1+1=0",
            &["(y_{1} + 1)^{2} = 0", "y_{1} + 1 = 0", "y_{1} = -1"],
        ),
    ])
}

#[test]
fn show_cancelled_quadratic_steps() -> Result<()> {
    assert_trace(&[
        ("x^2=x^2", &["0 = 0"]),
        ("x^2=x^2+1", &["0 = 1"]),
        ("x^2+2x=x^2+6", &[r"2 \cdot x = 6", "x = 3"]),
        (
            "x^2=x^2+2x-4",
            &[
                r"0 = 2 \cdot x - 4",
                r"2 \cdot x - 4 = 0",
                r"2 \cdot x = 4",
                "x = 2",
            ],
        ),
        (
            "(x-2)(x-3)=(x-2)(x-3)",
            &[
                r"x^{2} - 5 \cdot x + 6 = x^{2} - 5 \cdot x + 6",
                r"-(5 \cdot x) + 6 = -(5 \cdot x) + 6",
                "6 = 6",
            ],
        ),
        (
            "(x-2)(x-3)=x^2-5x+7",
            &[
                r"x^{2} - 5 \cdot x + 6 = x^{2} - 5 \cdot x + 7",
                r"-(5 \cdot x) + 6 = -(5 \cdot x) + 7",
                "6 = 7",
            ],
        ),
    ])
}

#[test]
fn structured_operands_and_radical_answers_preserve_exact_data() -> Result<()> {
    let lesson = teach("2x^2-3x-1=0")?;
    assert_eq!(
        lesson.answer(),
        &QuadraticAnswer::TwoRadical {
            roots: [
                r"\frac{3}{4} - \frac{\sqrt{17}}{4}".into(),
                r"\frac{3}{4} + \frac{\sqrt{17}}{4}".into(),
            ],
            midpoint: Q::ratio(3, 4)?,
            radicand: Q::ratio(17, 16)?,
            equation:
                r"x = \frac{3}{4} - \frac{\sqrt{17}}{4} \lor x = \frac{3}{4} + \frac{\sqrt{17}}{4}"
                    .into(),
            discriminant: Q::from(17),
        }
    );
    let actions = lesson
        .steps()
        .iter()
        .map(|s| s.action().clone())
        .collect::<Vec<_>>();
    assert_eq!(
        actions,
        vec![
            QuadraticMove::Add { term: "1".into() },
            QuadraticMove::Divide {
                divisor: "2".into()
            },
            QuadraticMove::Add {
                term: r"\frac{9}{16}".into()
            },
            QuadraticMove::CompleteSquare {
                shift: r"-\frac{3}{4}".into()
            },
            QuadraticMove::TakeSquareRoot {
                radicand: r"\frac{17}{16}".into()
            },
            QuadraticMove::IsolateBranches {
                term: r"\frac{3}{4}".into()
            },
        ]
    );

    let non_square_den = teach("3x^2+3x-1=0")?;
    assert_eq!(
        non_square_den.answer(),
        &QuadraticAnswer::TwoRadical {
            roots: [
                r"-\frac{1}{2} - \sqrt{\frac{7}{12}}".into(),
                r"-\frac{1}{2} + \sqrt{\frac{7}{12}}".into(),
            ],
            midpoint: Q::ratio(-1, 2)?,
            radicand: Q::ratio(7, 12)?,
            equation:
                r"x = -\frac{1}{2} - \sqrt{\frac{7}{12}} \lor x = -\frac{1}{2} + \sqrt{\frac{7}{12}}"
                    .into(),
            discriminant: Q::from(21),
        }
    );
    check_chain(&non_square_den);
    Ok(())
}

#[test]
fn certificates_for_endpoint_and_every_step_replay_independently() -> Result<()> {
    for input in [
        "x^2-5x+6=0",
        "2x^2-3x-1=0",
        "4x^2-4x+1=0",
        "x^2+2x+5=0",
        "(x-1)^2=(x+1)^2",
        r"\alpha^2-2\alpha-1=0",
    ] {
        let mut b = Budget::new(Limits::INTERACTIVE);
        let lesson = quadratic(input, Presentation::Full, &mut b)?
            .ok_or(Error::Invalid("expected a quadratic equation"))?;
        let verifier = Session::new(Interpretation::School, Profile::Mobile)
            .for_variable(lesson.variable(), &mut b)?;
        let claim = match lesson.answer() {
            QuadraticAnswer::TwoRational { equation, .. }
            | QuadraticAnswer::TwoRadical { equation, .. }
            | QuadraticAnswer::Double { equation, .. }
            | QuadraticAnswer::Linear(Answer::Unique { equation, .. }) => equation.as_str(),
            QuadraticAnswer::NoRealRoots { .. } | QuadraticAnswer::Linear(Answer::Empty) => "0=1",
            QuadraticAnswer::Linear(Answer::AllReals) => "0=0",
        };
        let wire = lesson.endpoint().export(&mut b)?;
        let replayed = verifier.verify_certificate(
            Query::compare(Goal::Solutions, input, claim),
            &wire,
            &mut b,
        )?;
        assert_eq!(&replayed, lesson.endpoint(), "{input}");
        for step in lesson.steps() {
            let mut sb = Budget::new(Limits::INTERACTIVE);
            let step_wire = step.proof().export(&mut sb)?;
            let step_copy = verifier.verify_derivation_certificate(
                step.proof().submission(),
                &step_wire,
                &mut sb,
            )?;
            assert!(step_copy.accepted(), "{input}: {:?}", step.action());
        }
    }
    Ok(())
}

#[test]
fn rejects_non_quadratic_poles_and_respects_cancellation() -> Result<()> {
    for other in [
        "x=2",
        "2x+1=5",
        "0x=0",
        "x+y=x^2",
        "x^3=1",
        "x^2<4",
        r"\frac{x^3}{x}=1",
        r"x^2+\frac{x}{x}=2",
        "x^0+x^2=2",
        "1=2",
    ] {
        assert!(
            quadratic(other, Presentation::Full, &mut Budget::new(Limits::MOBILE))?.is_none(),
            "{other}"
        );
    }
    let mut b = Budget::new(Limits::MOBILE);
    b.cancellation().cancel();
    assert!(matches!(
        quadratic("x^2=4", Presentation::Full, &mut b),
        Err(Error::Resource(Resource::Cancelled))
    ));
    Ok(())
}

#[test]
fn completing_square_proves_both_sides_strictly() -> Result<()> {
    let lesson = teach("x^2-2x+1=0")?;
    let first = &lesson.steps()[0];
    assert_eq!(
        first.action(),
        &QuadraticMove::CompleteSquare { shift: "-1".into() }
    );
    let facts = first
        .proof()
        .obligations()
        .iter()
        .map(|o| o.kind)
        .collect::<Vec<_>>();
    assert_eq!(facts, ["left_side", "right_side"]);
    Ok(())
}
