use rustmath::{Quadratic, Rational, Result, Session, Status};

#[test]
fn quadratic_operands_are_total_and_disjoint_from_affine() -> Result<()> {
    let s = Session::default();
    let mut b = s.budget();
    let eq = s
        .quadratic_equation(r"\frac{2x^2 - 3x + 1}{2} = x - 1", &mut b)?
        .ok_or(rustmath::Error::Invalid("expected a quadratic equation"))?;
    assert_eq!(
        eq.left,
        Quadratic {
            a: Rational::one(),
            b: Rational::ratio(-3, 2)?,
            c: Rational::ratio(1, 2)?,
        }
    );
    assert_eq!(
        eq.right,
        Quadratic::affine(Rational::one(), Rational::from(-1))
    );
    assert_eq!(
        eq.left.at(&Rational::from(2), &mut b)?,
        Rational::ratio(3, 2)?
    );
    assert_eq!(eq.left.discriminant(&mut b)?, Rational::ratio(1, 4)?);
    assert_eq!(eq.left.vertex_x(&mut b)?, Some(Rational::ratio(3, 4)?));

    let canonical = eq.equation(&eq.left, &eq.right, &mut b)?;
    let checked = s.check_equivalence(&eq.source, &canonical, &mut b)?;
    assert_eq!(checked.conclusion().status, Status::Certified);

    let cancelling = s.quadratic_equation("x^2 + 2x = x^2 + 6", &mut b)?;
    assert!(cancelling.is_some());
    assert!(s.affine_equation("x^2 + 2x = x^2 + 6", &mut b)?.is_none());

    for other in [
        "2x + 1 = 5",
        "x = 0",
        "x + y = x^2",
        "x^3 = 1",
        "x^2 < 4",
        r"\frac{x^3}{x} = 1",
        r"x^2 + \frac{x}{x} = 2",
        r"\frac{x^2}{0} = 1",
        "x^0 + x^2 = 2",
        "1 = 2",
        r"\sin(x) + x^2 = 0",
    ] {
        assert!(s.quadratic_equation(other, &mut b)?.is_none(), "{other}");
    }
    Ok(())
}

#[test]
fn completed_square_and_root_formatting_certify_against_original() -> Result<()> {
    let s = Session::default();
    let mut b = s.budget();
    let eq = s
        .quadratic_equation("2x^2 - 3x - 1 = 0", &mut b)?
        .ok_or(rustmath::Error::Invalid("expected a quadratic equation"))?;
    let shift = Rational::ratio(-3, 4)?;
    let radicand = Rational::ratio(17, 16)?;
    let square = eq.completed_square(&shift, &radicand, &mut b)?;
    assert_eq!(square, r"(x - \frac{3}{4})^{2} = \frac{17}{16}");
    let branches = eq.square_root_branches(&shift, &radicand, &mut b)?;
    assert_eq!(
        branches,
        r"x - \frac{3}{4} = -\frac{\sqrt{17}}{4} \lor x - \frac{3}{4} = \frac{\sqrt{17}}{4}"
    );
    let (roots, isolated) = eq.isolated_roots(&shift.neg(), &radicand, &mut b)?;
    assert_eq!(
        roots,
        [
            r"\frac{3}{4} - \frac{\sqrt{17}}{4}".to_string(),
            r"\frac{3}{4} + \frac{\sqrt{17}}{4}".to_string()
        ]
    );
    for stage in [&square, &branches, &isolated] {
        let checked = s.run(
            rustmath::Query::compare(rustmath::Goal::Solutions, &eq.source, stage),
            &mut b,
        )?;
        assert_eq!(checked.conclusion().status, Status::Certified, "{stage}");
    }
    Ok(())
}
