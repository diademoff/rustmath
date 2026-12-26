use super::*;
use math_core::canon_expand;

pub(super) fn pi_ratio(expr: &E) -> Option<(i64, i64)> {
    let value = canon(expr).ok()?;
    if value == pi(1, 1) {
        return Some((1, 1));
    }
    if value == n(0) {
        return Some((0, 1));
    }
    let E::Mul(parts) = value else { return None };
    let [coeff, E::Const(MathConst::Pi)] = parts.as_slice() else {
        return None;
    };
    match coeff {
        E::Rat(r) => Some((r.numer().to_i64()?, r.denom().to_i64()?)),
        _ => Some((integer(coeff)?, 1)),
    }
}

pub(super) fn nested(lhs: &E, rhs: &E, x: &E) -> Option<Rows> {
    let angle = arg(Sin, lhs)?;
    let E::Mul(parts) = angle else { return None };
    let [scale, inner] = parts.as_slice() else {
        return None;
    };
    let k = integer(scale)?;
    if !(1..=5).contains(&k) {
        return None;
    }
    let levels: &[i64] = if *rhs == E::rat(1, 2) {
        &[1, 5]
    } else if *rhs == n(1) {
        &[3]
    } else {
        return None;
    };
    let mut result = Vec::new();
    let limit = if *inner == cos(x) && k <= 3 {
        result.push(relation(f(Abs, angle.clone()), RelOp::Le, n(k)));
        result.push(relation(n(k), RelOp::Lt, pi(1, 1)));
        // In sixths of pi: pi/6 < 1 and 2 < 5pi/6 < 3.
        2 * k - 1
    } else if *inner == f(Acos, x.clone()) || *inner == f(Acot, x.clone()) {
        let bound = if *inner == f(Acos, x.clone()) {
            RelOp::Le
        } else {
            RelOp::Lt
        };
        result.push(relation(n(0), bound, angle.clone()));
        result.push(relation(angle.clone(), bound, pi(k, 1)));
        6 * k
    } else {
        return None;
    };
    for &level in levels {
        result.push(vec![sin(&pi(level, 6)), rhs.clone()]);
    }
    result.push(vec![sin(&add(angle.clone(), pi(2, 1))), lhs.clone()]);
    let mut factors = Vec::new();
    for j in 1..=limit {
        if levels.contains(&(j % 12)) {
            factors.push(sub(inner.clone(), pi(j, 6 * k)));
        }
    }
    if factors.is_empty() || factors.len() > 5 {
        return None;
    }
    result.push(vec![E::mul(factors), n(0)]);
    if arg(Acos, inner).is_some() {
        result.push(vec![cos(inner), x.clone()]);
    } else if arg(Acot, inner).is_some() {
        result.push(vec![f(Cot, inner.clone()), x.clone()]);
    }
    Some(result)
}

fn pair(expr: &E) -> Option<(&E, &E)> {
    let E::Mul(parts) = expr else { return None };
    let [a, b] = parts.as_slice() else {
        return None;
    };
    Some((a, b))
}

fn power_base(expr: &E, exponent: i64) -> Option<&E> {
    let E::Pow(base, exp) = expr else { return None };
    (**exp == n(exponent)).then_some(base)
}

// Reduce tan²((m ± 1/3)π) and cos²((2m + 1)π/4) before changing angles.
fn coefficients(tangent: &E, quotient: &E) -> Option<(Rows, i64)> {
    let (a, b) = pi_ratio(arg(Tan, power_base(tangent, 2)?)?)?;
    let (scale, inverse) = pair(quotient)?;
    let square = power_base(inverse, -1)?;
    let (c, d) = pi_ratio(arg(Cos, power_base(square, 2)?)?)?;
    if b != 3 || a % 3 == 0 || d != 4 || c % 2 == 0 {
        return None;
    }
    let linear = integer(scale)?.checked_mul(2)?;
    Some((
        vec![
            vec![tangent.clone(), sq(f(Tan, pi(1, 3))), n(3)],
            vec![square.clone(), sq(cos(&pi(1, 4))), E::rat(1, 2)],
            vec![quotient.clone(), n(linear)],
        ],
        linear,
    ))
}

pub(super) fn quadratic(lhs: &E, x: &E, factors: &E) -> Option<Rows> {
    let E::Add(outer) = lhs else { return None };
    let [E::Add(inner), last] = outer.as_slice() else {
        return None;
    };
    let [constant, negative] = inner.as_slice() else {
        return None;
    };
    let (sign, term) = pair(negative)?;
    let (tangent, harmonic) = pair(term)?;
    let (quotient, wave) = pair(last)?;
    let (mut result, linear) = coefficients(tangent, quotient)?;
    let double = mul(n(2), x.clone());
    let four = mul(n(4), x.clone());
    let shift = canon_expand(&sub(arg(Cos, harmonic)?.clone(), four.clone())).ok()?;
    let (a, b) = pi_ratio(&shift)?;
    let (c, d) = pi_ratio(&add(arg(Sin, wave)?.clone(), double.clone()))?;
    if *sign != n(-1) || b != 1 || a % 2 != 0 || d != 2 || c.rem_euclid(4) != 1 {
        return None;
    }
    let u = cos(&double);
    let polynomial = E::add(vec![
        mul(n(-6), sq(u.clone())),
        mul(n(linear), u.clone()),
        n(integer(constant)?.checked_add(3)?),
    ]);
    if canon_expand(&polynomial).ok()? != canon_expand(factors).ok()? {
        return None;
    }
    result.push(vec![wave.clone(), u.clone()]);
    result.push(vec![
        harmonic.clone(),
        cos(&four),
        sub(mul(n(2), sq(u.clone())), n(1)),
    ]);
    result.push(vec![polynomial, n(0)]);
    result.push(vec![factors.clone(), n(0)]);
    result.push(relation(f(Abs, u), RelOp::Le, n(1)));
    Some(result)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn shifted_quadratic_checks_the_supplied_factorization() {
        let x = E::sym("u");
        let u = cos(&mul(n(2), x.clone()));
        let phase = mul(
            n(4),
            sub(x.clone(), mul(mul(n(7), pi(1, 1)), E::pow(n(2), n(-1)))),
        );
        let coefficient = mul(n(8), E::pow(sq(cos(&pi(9, 4))), n(-1)));
        let lhs = add(
            sub(n(3), mul(sq(f(Tan, pi(10, 3))), cos(&phase))),
            mul(coefficient, sin(&sub(pi(5, 2), mul(n(2), x.clone())))),
        );
        let factors = E::mul(vec![n(-6), sub(u.clone(), E::rat(-1, 3)), sub(u, n(3))]);
        assert!(quadratic(&lhs, &x, &factors).is_some());
        assert!(quadratic(&lhs, &x, &n(0)).is_none());
    }
}
