use math_algebra::{Budget, Enclosure, Error, ExactReal, Limits, Poly, Q, Result};
use math_kernel::Resource;
use std::cmp::Ordering::{Equal, Greater, Less};

fn poly(coeff: &[i64]) -> Poly {
    Poly::from_coefficients(coeff.iter().copied().map(Q::from).collect())
}

fn rat(n: i64) -> ExactReal {
    ExactReal::rational(Q::from(n))
}

fn ratio(n: i64, d: i64) -> Result<ExactReal> {
    Ok(ExactReal::rational(Q::ratio(n, d)?))
}

fn root(p: &Poly, lo: i64, hi: i64, b: &mut Budget) -> Result<ExactReal> {
    ExactReal::isolated(p, Enclosure::new(lo.into(), hi.into())?, b)
}

#[test]
fn rational_arithmetic_and_exact_roots() -> Result<()> {
    let b = &mut Budget::default();
    let x = ratio(3, 2)?;
    let y = ratio(-4, 9)?;
    assert_eq!(x.sign(b)?, Greater);
    assert_eq!(y.sign(b)?, Less);
    assert_eq!(rat(0).sign(b)?, Equal);
    assert_eq!(y.abs(b)?.as_rational(), Some(&Q::ratio(4, 9)?));
    assert_eq!(x.inv(b)?.as_rational(), Some(&Q::ratio(2, 3)?));
    assert_eq!(x.add(&y, b)?.as_rational(), Some(&Q::ratio(19, 18)?));
    assert_eq!(x.sub(&y, b)?.as_rational(), Some(&Q::ratio(35, 18)?));
    assert_eq!(x.mul(&y, b)?.as_rational(), Some(&Q::ratio(-2, 3)?));
    assert_eq!(x.div(&y, b)?.as_rational(), Some(&Q::ratio(-27, 8)?));
    assert_eq!(x.pow(-2, b)?.as_rational(), Some(&Q::ratio(4, 9)?));
    assert_eq!(ratio(9, 4)?.sqrt(b)?.as_rational(), Some(&Q::ratio(3, 2)?));
    assert_eq!(
        ratio(-8, 27)?.nth_root(3, b)?.as_rational(),
        Some(&Q::ratio(-2, 3)?)
    );
    assert_eq!(
        ratio(16, 81)?.nth_root(4, b)?.as_rational(),
        Some(&Q::ratio(2, 3)?)
    );
    assert_eq!(rat(0).nth_root(5, b)?.as_rational(), Some(&Q::zero()));
    assert_eq!(rat(-5).nth_root(1, b)?.as_rational(), Some(&Q::from(-5)));
    Ok(())
}

#[test]
fn unary_and_rational_mixed_ops_preserve_degree() -> Result<()> {
    let b = &mut Budget::default();
    let s2 = rat(2).sqrt(b)?;
    let c2 = rat(2).nth_root(3, b)?;
    assert_eq!(s2.sign(b)?, Greater);
    assert_eq!(s2.neg(b)?.sign(b)?, Less);
    assert_eq!(s2.neg(b)?.abs(b)?.try_cmp(&s2, b)?, Equal);
    assert_eq!(
        s2.add(&rat(5), b)?
            .defining_polynomial()
            .and_then(Poly::degree),
        Some(2)
    );
    assert_eq!(
        c2.mul(&ratio(-3, 2)?, b)?
            .defining_polynomial()
            .and_then(Poly::degree),
        Some(3)
    );
    assert_eq!(s2.mul(&rat(0), b)?.as_rational(), Some(&Q::zero()));
    assert_eq!(s2.add(&rat(0), b)?.try_cmp(&s2, b)?, Equal);
    assert_eq!(s2.mul(&rat(1), b)?.try_cmp(&s2, b)?, Equal);
    assert_eq!(s2.mul(&rat(-1), b)?.try_cmp(&s2.neg(b)?, b)?, Equal);

    // Reciprocal on a reducible polynomial with factor t and on zero-straddling boxes.
    let reducible = poly(&[-2, 0, 1]).mul(&poly(&[0, 1]), b)?;
    let r = root(&reducible, 1, 2, b)?;
    assert_eq!(r.inv(b)?.mul(&s2, b)?.as_rational(), Some(&Q::one()));
    let pos_straddle = root(&poly(&[-2, 0, 1]), -1, 2, b)?;
    let neg_straddle = root(&poly(&[-2, 0, 1]), -2, 1, b)?;
    assert_eq!(
        pos_straddle.inv(b)?.mul(&pos_straddle, b)?.as_rational(),
        Some(&Q::one())
    );
    assert_eq!(
        neg_straddle.inv(b)?.mul(&neg_straddle, b)?.as_rational(),
        Some(&Q::one())
    );
    assert_eq!(neg_straddle.inv(b)?.sign(b)?, Less);
    Ok(())
}

#[test]
fn algebraic_cancellations_collapse_to_exact_rationals() -> Result<()> {
    let b = &mut Budget::new(Limits::BATCH);
    let s2 = rat(2).sqrt(b)?;
    let s3 = rat(3).sqrt(b)?;
    let c2 = rat(2).nth_root(3, b)?;
    let c4 = rat(4).nth_root(3, b)?;

    let p = rat(1).add(&s2, b)?;
    let m = rat(1).sub(&s2, b)?;
    assert_eq!(p.add(&m, b)?.as_rational(), Some(&Q::from(2)));
    assert_eq!(p.mul(&m, b)?.as_rational(), Some(&Q::from(-1)));
    assert_eq!(s2.sub(&s2, b)?.as_rational(), Some(&Q::zero()));
    assert_eq!(s2.mul(&s2, b)?.as_rational(), Some(&Q::from(2)));
    assert_eq!(c2.mul(&c4, b)?.as_rational(), Some(&Q::from(2)));

    let sum = s2.add(&s3, b)?;
    let diff = s3.sub(&s2, b)?;
    assert_eq!(sum.mul(&diff, b)?.as_rational(), Some(&Q::one()));
    assert_eq!(sum.inv(b)?.try_cmp(&diff, b)?, Equal);

    // (cbrt(2) - 1) * (cbrt(4) + cbrt(2) + 1) = 1.
    let lhs = c2.sub(&rat(1), b)?;
    let rhs = c4.add(&c2, b)?.add(&rat(1), b)?;
    assert_eq!(lhs.mul(&rhs, b)?.as_rational(), Some(&Q::one()));

    // Golden ratio identity: phi^2 - phi - 1 = 0 and 1/phi = phi - 1.
    let phi = rat(1).add(&rat(5).sqrt(b)?, b)?.div(&rat(2), b)?;
    let zero = phi.pow(2, b)?.sub(&phi, b)?.sub(&rat(1), b)?;
    assert_eq!(zero.as_rational(), Some(&Q::zero()));
    assert_eq!(phi.inv(b)?.try_cmp(&phi.sub(&rat(1), b)?, b)?, Equal);
    Ok(())
}

#[test]
fn irrational_sums_products_and_quotients_match_defining_polynomials() -> Result<()> {
    let b = &mut Budget::new(Limits::BATCH);
    let s2 = rat(2).sqrt(b)?;
    let s3 = rat(3).sqrt(b)?;
    let s5 = rat(5).sqrt(b)?;
    let c2 = rat(2).nth_root(3, b)?;
    let c3 = rat(3).nth_root(3, b)?;

    let sum_23 = s2.add(&s3, b)?;
    assert_eq!(
        sum_23.defining_polynomial(),
        Some(&poly(&[1, 0, -10, 0, 1]))
    );
    let box_23 = sum_23.enclose(64, b)?;
    assert!(box_23.lower() > &Q::ratio(314, 100)?);
    assert!(box_23.upper() < &Q::ratio(315, 100)?);

    // sqrt(2) + cbrt(2) has minimal polynomial t^6 - 6t^4 - 4t^3 + 12t^2 - 24t - 4.
    let mixed = s2.add(&c2, b)?;
    assert_eq!(
        mixed.defining_polynomial(),
        Some(&poly(&[-4, -24, 12, -4, -6, 0, 1]))
    );
    assert_eq!(mixed.sub(&c2, b)?.try_cmp(&s2, b)?, Equal);

    // (sqrt(2) * cbrt(3))^6 = 2^3 * 3^2 = 72.
    let prod = s2.mul(&c3, b)?;
    assert_eq!(prod.pow(6, b)?.as_rational(), Some(&Q::from(72)));

    // Exact division check by cross multiplication.
    let denom = s5.sub(&s2, b)?;
    let quot = sum_23.div(&denom, b)?;
    assert_eq!(quot.mul(&denom, b)?.try_cmp(&sum_23, b)?, Equal);
    Ok(())
}

#[test]
fn integer_powers_and_fibonacci_identities() -> Result<()> {
    let b = &mut Budget::new(Limits::BATCH);
    let s2 = rat(2).sqrt(b)?;
    let c2 = rat(2).nth_root(3, b)?;
    let c4 = rat(4).nth_root(3, b)?;

    assert_eq!(s2.pow(0, b)?.as_rational(), Some(&Q::one()));
    assert_eq!(s2.pow(1, b)?.try_cmp(&s2, b)?, Equal);
    assert_eq!(s2.pow(2, b)?.as_rational(), Some(&Q::from(2)));
    assert_eq!(s2.pow(3, b)?.try_cmp(&s2.mul(&rat(2), b)?, b)?, Equal);
    assert_eq!(s2.pow(4, b)?.as_rational(), Some(&Q::from(4)));
    assert_eq!(s2.pow(-2, b)?.as_rational(), Some(&Q::ratio(1, 2)?));
    assert_eq!(s2.pow(-3, b)?.try_cmp(&s2.div(&rat(4), b)?, b)?, Equal);

    assert_eq!(c2.pow(2, b)?.try_cmp(&c4, b)?, Equal);
    assert_eq!(c2.pow(3, b)?.as_rational(), Some(&Q::from(2)));
    assert_eq!(c2.pow(5, b)?.try_cmp(&c4.mul(&rat(2), b)?, b)?, Equal);
    assert_eq!(c2.pow(6, b)?.as_rational(), Some(&Q::from(4)));
    assert_eq!(c2.pow(-3, b)?.as_rational(), Some(&Q::ratio(1, 2)?));

    // Negative base powers and reducible defining polynomial collapse.
    let neg_base = rat(1).sub(&s2, b)?;
    assert_eq!(
        neg_base
            .pow(2, b)?
            .try_cmp(&rat(3).sub(&s2.mul(&rat(2), b)?, b)?, b)?,
        Equal
    );
    assert_eq!(
        neg_base
            .pow(3, b)?
            .try_cmp(&rat(7).sub(&s2.mul(&rat(5), b)?, b)?, b)?,
        Equal
    );
    let red = root(&poly(&[-2, 0, 1]).mul(&poly(&[-3, 1]), b)?, 1, 2, b)?;
    assert_eq!(red.pow(2, b)?.as_rational(), Some(&Q::from(2)));

    // phi^10 = 55*phi + 34.
    let phi = rat(1).add(&rat(5).sqrt(b)?, b)?.div(&rat(2), b)?;
    let rhs = phi.mul(&rat(55), b)?.add(&rat(34), b)?;
    assert_eq!(phi.pow(10, b)?.try_cmp(&rhs, b)?, Equal);
    Ok(())
}

#[test]
fn nested_radicals_denesting_and_negative_odd_roots() -> Result<()> {
    let b = &mut Budget::new(Limits::BATCH);
    let s2 = rat(2).sqrt(b)?;
    let s3 = rat(3).sqrt(b)?;
    let s5 = rat(5).sqrt(b)?;
    let s6 = rat(6).sqrt(b)?;

    // sqrt(3 + 2*sqrt(2)) = 1 + sqrt(2).
    let nested_1 = rat(3).add(&s2.mul(&rat(2), b)?, b)?.sqrt(b)?;
    assert_eq!(nested_1.try_cmp(&rat(1).add(&s2, b)?, b)?, Equal);

    // sqrt(5 - 2*sqrt(6)) = sqrt(3) - sqrt(2).
    let nested_2 = rat(5).sub(&s6.mul(&rat(2), b)?, b)?.sqrt(b)?;
    assert_eq!(nested_2.try_cmp(&s3.sub(&s2, b)?, b)?, Equal);

    // Cardano cube roots: cbrt(2 + sqrt(5)) = (1 + sqrt(5))/2 and cbrt(2 - sqrt(5)) = (1 - sqrt(5))/2.
    let phi = rat(1).add(&s5, b)?.div(&rat(2), b)?;
    let conj = rat(1).sub(&s5, b)?.div(&rat(2), b)?;
    let u = rat(2).add(&s5, b)?.nth_root(3, b)?;
    let v = rat(2).sub(&s5, b)?.nth_root(3, b)?;
    assert_eq!(u.try_cmp(&phi, b)?, Equal);
    assert_eq!(v.try_cmp(&conj, b)?, Equal);
    assert_eq!(v.sign(b)?, Less);

    // Odd root of negative rational and negative irrational.
    let neg_c2 = rat(-2).nth_root(3, b)?;
    assert_eq!(neg_c2.try_cmp(&rat(2).nth_root(3, b)?.neg(b)?, b)?, Equal);
    let neg_val = rat(1).sub(&s2, b)?;
    let neg_cbrt = neg_val.nth_root(3, b)?;
    assert_eq!(neg_cbrt.sign(b)?, Less);
    assert_eq!(neg_cbrt.pow(3, b)?.try_cmp(&neg_val, b)?, Equal);
    Ok(())
}

#[test]
fn distributivity_domain_errors_and_budget_enforcement() -> Result<()> {
    let b = &mut Budget::new(Limits::BATCH);
    let s2 = rat(2).sqrt(b)?;
    let c2 = rat(2).nth_root(3, b)?;
    let s3 = rat(3).sqrt(b)?;

    let lhs = s2.add(&c2, b)?.mul(&s3, b)?;
    let rhs = s2.mul(&s3, b)?.add(&c2.mul(&s3, b)?, b)?;
    assert_eq!(lhs.try_cmp(&rhs, b)?, Equal);

    assert!(matches!(rat(0).inv(b), Err(Error::DivisionByZero)));
    assert!(matches!(s2.div(&rat(0), b), Err(Error::DivisionByZero)));
    assert!(matches!(rat(0).pow(0, b), Err(Error::DivisionByZero)));
    assert!(matches!(rat(0).pow(-1, b), Err(Error::DivisionByZero)));
    assert!(matches!(rat(-1).sqrt(b), Err(Error::Unsupported(_))));
    assert!(matches!(s2.neg(b)?.sqrt(b), Err(Error::Unsupported(_))));
    assert!(matches!(rat(-2).nth_root(4, b), Err(Error::Unsupported(_))));
    assert!(matches!(s2.nth_root(0, b), Err(Error::Unsupported(_))));

    // Exceeding the composed degree cap fails closed.
    let r7 = rat(2).nth_root(7, b)?;
    let r5 = rat(3).nth_root(5, b)?;
    assert!(matches!(r7.add(&r5, b), Err(Error::Unsupported(_))));
    assert!(matches!(r7.nth_root(5, b), Err(Error::Unsupported(_))));

    // Cancelled and exhausted budgets fail closed.
    let cancelled = &mut Budget::default();
    cancelled.cancellation().cancel();
    assert!(matches!(
        s2.add(&s3, cancelled),
        Err(Error::Resource(Resource::Cancelled))
    ));
    let no_ops = &mut Budget::new(Limits {
        operations: 0,
        ..Limits::BATCH
    });
    assert!(matches!(
        s2.mul(&s3, no_ops),
        Err(Error::Resource(Resource::Operations))
    ));
    Ok(())
}

#[test]
fn arithmetic_results_satisfy_strict_isolation_invariant() -> Result<()> {
    let b = &mut Budget::new(Limits::BATCH);
    let s2 = rat(2).sqrt(b)?;
    let s3 = rat(3).sqrt(b)?;
    let c2 = rat(2).nth_root(3, b)?;
    let straddle = root(&poly(&[-2, 0, 1]), -1, 2, b)?;
    let samples = [
        s2.clone(),
        s2.neg(b)?,
        straddle.inv(b)?,
        s2.add(&ratio(3, 5)?, b)?,
        c2.mul(&ratio(-7, 4)?, b)?,
        s2.add(&s3, b)?,
        s2.mul(&c2, b)?,
        c2.pow(2, b)?,
        rat(3).add(&s2.mul(&rat(2), b)?, b)?.sqrt(b)?,
        rat(-5).nth_root(3, b)?,
    ];
    for val in samples {
        let p = val
            .defining_polynomial()
            .ok_or(Error::Invariant("expected irrational sample"))?;
        assert_eq!(p.leading(), Some(&Q::one()));
        assert_eq!(p.square_free(b)?, *p);
        let rechecked = ExactReal::isolated(p, val.isolator(), b)?;
        assert!(rechecked.as_rational().is_none());
        assert_eq!(rechecked.try_cmp(&val, b)?, Equal);
    }
    Ok(())
}
