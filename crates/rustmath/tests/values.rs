use rustmath::{
    AtPoint, Budget, Error, ExactReal, Limits, Order, Query, Rational, Result, Session, State,
};

#[test]
fn isolate_only_admitted_true_points_of_a_finite_set() -> Result<()> {
    let b = &mut Budget::new(Limits::BATCH);
    let s = Session::default();
    let query = Query::solve(r"\frac{(x^2-2)(x-1)(x-3)}{x-1}=0");
    let answer = s.run(query, b)?;
    let checked = s.verify_certificate(query, &answer.export(b)?, b)?;
    let roots = checked
        .finite_solutions(b)?
        .ok_or(Error::Invalid("expected a finite set"))?;
    assert_eq!(roots.len(), 3);
    assert!(roots[0].try_cmp(&roots[1], b)?.is_lt());
    assert!(roots[1].try_cmp(&roots[2], b)?.is_lt());
    assert!(roots[0].as_rational().is_none());
    assert_eq!(roots[2].as_rational(), Some(&Rational::from(3)));
    assert!(roots[2].defining_polynomial(b)?.is_none());
    assert!(
        roots[1]
            .defining_polynomial(b)?
            .is_some_and(|t| t.contains('t'))
    );
    let positive = s.assuming("x>0", b)?.solve("x^2=2", b)?;
    let pos = positive
        .finite_solutions(b)?
        .ok_or(Error::Invalid("expected a single solution"))?;
    assert_eq!(pos.len(), 1);
    assert!(pos[0].try_cmp(&roots[1], b)?.is_eq());
    assert_eq!(positive.at(&roots[0], b)?, AtPoint::OutsideAssumptions);
    assert!(matches!(
        positive.at(&roots[1], b)?,
        AtPoint::Admitted {
            left: State::True,
            ..
        }
    ));
    assert!(matches!(
        positive.at(&roots[2], b)?,
        AtPoint::Admitted {
            left: State::False,
            ..
        }
    ));
    assert!(matches!(
        checked.at(&ExactReal::from(Rational::one()), b)?,
        AtPoint::Admitted {
            left: State::Undefined,
            ..
        }
    ));
    Ok(())
}

#[test]
fn infinite_empty_and_undecided_have_different_results() -> Result<()> {
    let b = &mut Budget::default();
    let s = Session::default();
    assert!(
        s.solve("x^2+1=0", b)?
            .finite_solutions(b)?
            .is_some_and(|v| v.is_empty())
    );
    assert!(s.solve("x^2>2", b)?.finite_solutions(b)?.is_none());
    assert!(
        s.assuming("x^2<0", b)?
            .solve("x=3", b)?
            .finite_solutions(b)
            .is_err()
    );
    assert!(s.run(Query::sign("x^2"), b)?.finite_solutions(b).is_err());
    Ok(())
}

#[test]
fn signs_at_exact_algebraic_roots_preserve_removed_denominators() -> Result<()> {
    let b = &mut Budget::new(Limits::BATCH);
    let s = Session::default();
    let roots = s
        .solve(r"x^3=2", b)?
        .finite_solutions(b)?
        .ok_or(Error::Invalid("expected finite roots"))?;
    assert_eq!(roots.len(), 1);
    let x = &roots[0];
    let range = x.enclose(192, b)?;
    assert!(range.lower().pow(3, b)? < Rational::from(2));
    assert!(range.upper().pow(3, b)? > Rational::from(2));
    for (source, state, order) in [
        ("x-1", State::Defined, Order::Positive),
        ("x-2", State::Defined, Order::Negative),
        ("x^6-4", State::Defined, Order::Zero),
        (r"\frac{x^6-4}{x^3-2}", State::Undefined, Order::Unavailable),
    ] {
        let checked = s.run(Query::sign(source), b)?;
        assert_eq!(
            checked.at(x, b)?,
            AtPoint::Admitted {
                left: state,
                right: State::Absent,
                order
            }
        );
    }
    Ok(())
}

#[test]
fn exact_real_arithmetic_connects_solutions_across_queries() -> Result<()> {
    let b = &mut Budget::new(Limits::BATCH);
    let s = Session::default();
    let s2 = &s
        .assuming("x>0", b)?
        .solve("x^2=2", b)?
        .finite_solutions(b)?
        .ok_or(Error::Invalid("expected finite root"))?[0];
    let c2 = &s
        .solve("x^3=2", b)?
        .finite_solutions(b)?
        .ok_or(Error::Invalid("expected finite root"))?[0];

    let sum = s2.add(c2, b)?;
    assert_eq!(sum.sign(b)?, std::cmp::Ordering::Greater);
    assert!(sum.as_rational().is_none());
    let poly_check = s.run(Query::sign("x^6-6x^4-4x^3+12x^2-24x-4"), b)?;
    assert_eq!(
        poly_check.at(&sum, b)?,
        AtPoint::Admitted {
            left: State::Defined,
            right: State::Absent,
            order: Order::Zero,
        }
    );

    let s3 = ExactReal::from(Rational::from(3)).sqrt(b)?;
    let sum23 = s2.add(&s3, b)?;
    let inv23 = sum23.inv(b)?;
    assert!(inv23.try_cmp(&s3.sub(s2, b)?, b)?.is_eq());
    assert_eq!(sum23.mul(&inv23, b)?.as_rational(), Some(&Rational::one()));
    assert_eq!(
        s2.pow(2, b)?.add(&c2.pow(3, b)?, b)?.as_rational(),
        Some(&Rational::from(4))
    );
    Ok(())
}
