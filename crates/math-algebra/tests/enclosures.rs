use math_algebra::{Budget, Enclosure, Error, Limits, NewtonOutcome, Poly, Q, Result};
use math_kernel::Resource;
use std::cmp::Ordering;

fn interval(a: i64, b: i64) -> Result<Enclosure> {
    Enclosure::new(Q::from(a), Q::from(b))
}

#[test]
fn arithmetic_encloses_values_for_every_sign_pair() -> Result<()> {
    for lo in -3..=3 {
        for hi in lo..=3 {
            let x = interval(lo, hi)?;
            for a in -3..=3 {
                for d in a..=3 {
                    let b = &mut Budget::default();
                    let y = interval(a, d)?;
                    let sum = x.add(&y, b)?;
                    let diff = x.sub(&y, b)?;
                    let product = x.mul(&y, b)?;
                    let quotient = x.div(&y, b);
                    assert_eq!(quotient.is_err(), a <= 0 && d >= 0);
                    for l in [x.lower(), &x.midpoint(b)?, x.upper()] {
                        for r in [y.lower(), &y.midpoint(b)?, y.upper()] {
                            assert!(sum.contains(&l.add(r, b)?));
                            assert!(diff.contains(&l.sub(r, b)?));
                            assert!(product.contains(&l.mul(r, b)?));
                            if let Ok(q) = &quotient {
                                assert!(q.contains(&l.div(r, b)?));
                            }
                        }
                    }
                }
            }
        }
    }
    Ok(())
}

#[test]
fn powers_preserve_singular_inputs_and_include_interior_extrema() -> Result<()> {
    let b = &mut Budget::default();
    let x = interval(-2, 3)?;
    assert_eq!(x.pow(2, b)?, interval(0, 9)?);
    assert_eq!(x.pow(3, b)?, interval(-8, 27)?);
    assert_eq!(x.pow(0, b), Err(Error::DivisionByZero));
    assert_eq!(x.pow(-3, b), Err(Error::DivisionByZero));
    let negative = interval(-4, -2)?;
    assert_eq!(
        negative.pow(-2, b)?,
        Enclosure::new(Q::ratio(1, 16)?, Q::ratio(1, 4)?)?
    );
    assert_eq!(
        negative.pow(-1, b)?,
        Enclosure::new(Q::ratio(-1, 2)?, Q::ratio(-1, 4)?)?
    );
    assert!(negative.sqrt(2, b).is_err());
    assert!(interval(1, -1).is_err());
    assert_eq!(
        x.intersection(&negative),
        Some(Enclosure::point(Q::from(-2)))
    );
    assert_eq!(x.intersection(&interval(4, 5)?), None);
    assert_eq!(interval(-3, 0)?.sign(), None);
    assert_eq!(interval(0, 0)?.sign(), Some(Ordering::Equal));
    Ok(())
}

#[test]
fn sqrt_is_outward_even_if_the_integral_part_is_a_square() -> Result<()> {
    let b = &mut Budget::default();
    assert_eq!(
        Enclosure::point(Q::ratio(5, 4)?).sqrt(0, b)?,
        interval(1, 2)?
    );
    assert_eq!(
        Enclosure::point(Q::ratio(1, 9)?).sqrt(2, b)?,
        Enclosure::point(Q::ratio(1, 3)?)
    );
    assert_eq!(interval(0, 4)?.sqrt(1, b)?, interval(0, 2)?);
    for n in 0..=32 {
        for bits in [0u32, 1, 7, 67, 255] {
            let b = &mut Budget::default();
            let q = Q::ratio(n, 13)?;
            let enclosure = Enclosure::point(q.clone()).sqrt(bits, b)?;
            assert!(!enclosure.lower().sign().is_lt());
            assert!(enclosure.lower().pow(2, b)? <= q);
            assert!(enclosure.upper().pow(2, b)? >= q);
            assert!(enclosure.width(b)? <= Q::from(2).pow(-i64::from(bits), b)?);
        }
    }
    Ok(())
}

#[test]
fn ball_operations_and_outward_rounding_preserve_inclusion() -> Result<()> {
    let b = &mut Budget::default();
    assert!(Enclosure::from_ball(Q::one(), Q::from(-1), b).is_err());
    let ball = Enclosure::from_ball(Q::ratio(3, 2)?, Q::ratio(1, 4)?, b)?;
    assert_eq!(ball, Enclosure::new(Q::ratio(5, 4)?, Q::ratio(7, 4)?)?);
    assert_eq!(ball.midpoint(b)?, Q::ratio(3, 2)?);
    assert_eq!(ball.radius(b)?, Q::ratio(1, 4)?);
    assert!(!ball.is_point());
    assert!(Enclosure::point(Q::one()).is_point());
    assert_eq!(interval(-3, 2)?.neg(), interval(-2, 3)?);
    assert_eq!(interval(-3, 2)?.abs(), interval(0, 3)?);
    assert_eq!(interval(-5, -2)?.abs(), interval(2, 5)?);
    assert_eq!(interval(2, 5)?.abs(), interval(2, 5)?);
    assert_eq!(interval(-4, -1)?.hull(&interval(2, 5)?), interval(-4, 5)?);
    assert!(interval(0, 2)?.subset_of(&interval(-1, 3)?));
    assert!(!interval(-2, 2)?.subset_of(&interval(-1, 3)?));

    let raw = Enclosure::new(Q::ratio(-7, 13)?, Q::ratio(11, 17)?)?;
    for bits in [0u32, 1, 4, 24] {
        let rounded = raw.round_outward(bits, b)?;
        assert!(raw.subset_of(&rounded));
        let slack = Q::from(2).pow(-i64::from(bits), b)?.mul(&Q::from(2), b)?;
        assert!(rounded.width(b)? <= raw.width(b)?.add(&slack, b)?);
    }
    Ok(())
}

#[test]
fn nth_root_encloses_even_and_odd_real_roots_outward() -> Result<()> {
    let b = &mut Budget::default();
    assert!(interval(0, 1)?.nth_root(0, 4, b).is_err());
    assert_eq!(interval(-3, 5)?.nth_root(1, 4, b)?, interval(-3, 5)?);
    assert!(interval(-1, 1)?.nth_root(4, 4, b).is_err());
    assert_eq!(
        Enclosure::point(Q::ratio(-8, 27)?).nth_root(3, 4, b)?,
        Enclosure::point(Q::ratio(-2, 3)?)
    );
    assert_eq!(
        Enclosure::point(Q::ratio(16, 81)?).nth_root(4, 4, b)?,
        Enclosure::point(Q::ratio(2, 3)?)
    );
    assert_eq!(interval(-8, 27)?.nth_root(3, 4, b)?, interval(-2, 3)?);
    for degree in [3u64, 4, 5] {
        for n in -10i64..=10 {
            if degree % 2 == 0 && n < 0 {
                continue;
            }
            let q = Q::ratio(n, 7)?;
            for bits in [0u32, 2, 11] {
                let b = &mut Budget::default();
                let box_r = Enclosure::point(q.clone()).nth_root(degree, bits, b)?;
                let exp = i64::try_from(degree).map_err(|_| Error::InvalidNumber)?;
                assert!(box_r.lower().pow(exp, b)? <= q);
                assert!(box_r.upper().pow(exp, b)? >= q);
                assert!(box_r.width(b)? <= Q::from(2).pow(-i64::from(bits), b)?);
            }
        }
    }
    let narrow = &mut Budget::new(Limits {
        integer_bits: 24,
        ..Limits::default()
    });
    assert_eq!(
        interval(2, 2)?.nth_root(5, 10, narrow),
        Err(Error::Resource(Resource::IntegerBits))
    );
    Ok(())
}

#[test]
fn interval_horner_and_centered_form_enclose_polynomial_values() -> Result<()> {
    let b = &mut Budget::default();
    let p = Poly::from_coefficients(vec![Q::one(), Q::from(-2), Q::zero(), Q::from(3)]);
    let domain = interval(-1, 3)?;
    let horner = p.range(&domain, b)?;
    let centered = p.range_centered(&domain, b)?;
    assert!(centered.subset_of(&horner));
    for n in -30..=90 {
        let val = p.eval(&Q::ratio(n, 30)?, b)?;
        assert!(horner.contains(&val));
        assert!(centered.contains(&val));
    }
    // Centered form strictly improves cancellation on x^2 - x over [0, 1].
    let cancel = Poly::from_coefficients(vec![Q::zero(), Q::from(-1), Q::one()]);
    let unit = interval(0, 1)?;
    let h = cancel.range(&unit, b)?;
    let c = cancel.range_centered(&unit, b)?;
    assert!(c.width(b)? < h.width(b)?);
    for k in 0..=20 {
        assert!(c.contains(&cancel.eval(&Q::ratio(k, 20)?, b)?));
    }
    let b = &mut Budget::new(Limits {
        integer_bits: 20,
        ..Limits::default()
    });
    assert_eq!(
        interval(2, 2)?.sqrt(u32::MAX, b),
        Err(Error::Resource(Resource::IntegerBits))
    );
    Ok(())
}

#[test]
fn interval_newton_certifies_unique_roots_and_quadratically_refines() -> Result<()> {
    let b = &mut Budget::default();
    let lin = Poly::from_coefficients(vec![Q::from(-3), Q::from(2)]);
    assert_eq!(
        lin.newton_step(&interval(0, 5)?, b)?,
        NewtonOutcome::UniqueRoot(Enclosure::point(Q::ratio(3, 2)?))
    );
    let cases = [
        (
            Poly::from_coefficients(vec![Q::from(-2), Q::zero(), Q::one()]),
            128u32,
            10usize,
        ),
        (
            Poly::from_coefficients(vec![Q::from(-2), Q::zero(), Q::zero(), Q::one()]),
            100u32,
            10usize,
        ),
        (
            Poly::from_coefficients(vec![
                Q::from(-1),
                Q::from(-1),
                Q::zero(),
                Q::zero(),
                Q::zero(),
                Q::one(),
            ]),
            96u32,
            12usize,
        ),
    ];
    for (poly, bits, steps) in cases {
        let domain = interval(1, 2)?;
        let NewtonOutcome::UniqueRoot(root_box) = poly.newton_refine(&domain, bits, steps, b)?
        else {
            return Err(Error::Invariant("expected certified unique root"));
        };
        assert!(root_box.subset_of(&domain));
        assert!(root_box.width(b)? <= Q::from(2).pow(-i64::from(bits), b)?);
        let lo_val = poly.eval(root_box.lower(), b)?;
        let hi_val = poly.eval(root_box.upper(), b)?;
        assert!(lo_val.sign().is_le() && hi_val.sign().is_ge());
    }
    Ok(())
}

#[test]
fn interval_newton_handles_nonexistence_endpoints_and_singular_derivatives() -> Result<()> {
    let b = &mut Budget::default();
    let quad = Poly::from_coefficients(vec![Q::from(-2), Q::zero(), Q::one()]);
    assert_eq!(
        quad.newton_step(&interval(2, 3)?, b)?,
        NewtonOutcome::NoRoot
    );
    assert_eq!(
        quad.newton_step(
            &Enclosure::new(Q::ratio(140, 100)?, Q::ratio(141, 100)?)?,
            b
        )?,
        NewtonOutcome::NoRoot
    );
    let end_root = Poly::from_coefficients(vec![Q::from(-4), Q::zero(), Q::one()]);
    assert_eq!(
        end_root.newton_step(&interval(1, 3)?, b)?,
        NewtonOutcome::UniqueRoot(Enclosure::point(Q::from(2)))
    );
    let NewtonOutcome::Contracted(at_end) = end_root.newton_refine(&interval(1, 2)?, 32, 8, b)?
    else {
        return Err(Error::Invariant("expected boundary root contraction"));
    };
    assert!(at_end.contains(&Q::from(2)));
    assert!(at_end.width(b)? <= Q::from(2).pow(-32, b)?);

    let double = Poly::from_coefficients(vec![Q::one(), Q::from(-2), Q::one()]);
    assert_eq!(
        double.newton_step(&interval(0, 2)?, b)?,
        NewtonOutcome::Indeterminate
    );
    assert_eq!(
        quad.newton_step(&interval(-2, 2)?, b)?,
        NewtonOutcome::Indeterminate
    );
    assert_eq!(
        Poly::constant(Q::from(5)).newton_step(&interval(0, 1)?, b)?,
        NewtonOutcome::Indeterminate
    );
    assert_eq!(
        quad.newton_refine(&interval(1, 2)?, 16, 0, b)?,
        NewtonOutcome::Indeterminate
    );
    Ok(())
}
