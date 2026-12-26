use super::*;
use math_core::MathConst;

pub(super) fn rows(rule: &str, op: RelOp, left: &Expr, right: &Expr) -> Option<Rows> {
    match (rule, op) {
        ("trig_v43_atom_ineq", Ge) => tangent(left, right),
        ("trig_bounded_extrema_lock", Ge) if *right == n(1) => vertex(left),
        ("trig_bounded_contradiction", Le) => bounds(left, right),
        ("trig_v43_periodic_cells", Gt) => quadrant(left, right),
        ("inv_trig_factored", Gt) if *right == n(0) => inverse(left),
        ("trig_v43_bounded_mixed", Ge) if *right == n(0) => mixed(left),
        _ => None,
    }
}

fn tangent(left: &Expr, right: &Expr) -> Option<Rows> {
    let (first, second) = sum(left)?;
    let (scale, power) = product(first)?;
    let Expr::Pow(base, exponent) = power else {
        return None;
    };
    let (one, t) = difference(base)?;
    let x = arg(Tan, t)?;
    let m = integer(exponent)?;
    let k = m.checked_add(2)?;
    if *one != n(1)
        || *scale != n(4)
        || m < 2
        || m % 2 != 0
        || *second != pow(&add(one, t), k)
        || *right != pow(&n(2), k)
    {
        return None;
    }
    let half = Expr::rat(1, 2);
    let a = mul(&half, base);
    let b = mul(&half, &add(one, t));
    // Inside (-1,1) both powers are strictly smaller than their bases.
    // Outside, one base is at least one and the other power is nonnegative.
    Some(vec![
        relation(&call(Cos, x), Neq, &n(0)),
        relation(&add(&pow(&a, m), &pow(&b, k)), Ge, one),
        vec![add(&a, &b), n(1)],
        relation(&call(Abs, t), Ge, one),
    ])
}

fn vertex(left: &Expr) -> Option<Rows> {
    let (square, log) = product(left)?;
    let Expr::Pow(cos, degree) = square else {
        return None;
    };
    let u = arg(Cos, cos)?;
    let (x, shift) = sum(u)?;
    let (a, base) = log_parts(log)?;
    let (linear, xx) = difference(a)?;
    let (c, term) = difference(linear)?;
    let h = integer(shift)?;
    if *degree.as_ref() != n(2)
        || integer(base)? <= 1
        || *xx != pow(x, 2)
        || *term != mul(&n(h.checked_mul(2)?), x)
        || integer(c)?.checked_add(h.checked_mul(h)?)? != integer(base)?
    {
        return None;
    }
    Some(vec![
        vec![a.clone(), sub(base, &pow(u, 2))],
        relation(a, Gt, &n(0)),
        relation(log, Le, &n(1)),
        relation(square, Ge, &n(0)),
        relation(square, Le, &n(1)),
        vec![log.clone(), n(1)],
        vec![pow(u, 2), n(0)],
    ])
}

fn bounds(left: &Expr, right: &Expr) -> Option<Rows> {
    let Expr::Func(Root, args) = left else {
        return None;
    };
    let [degree, radicand] = args.as_slice() else {
        return None;
    };
    let (c, tower) = sum(radicand)?;
    let Expr::Pow(base, exponent) = tower else {
        return None;
    };
    let Expr::Pow(inner, angle) = exponent.as_ref() else {
        return None;
    };
    let (one, cosine) = difference(angle)?;
    arg(Cos, cosine)?;
    let (term, offset) = difference(arg(Sqrt, right)?)?;
    let (scale, exponential) = product(term)?;
    let Expr::Pow(e, negative) = exponential else {
        return None;
    };
    let (coefficient, square) = product(negative)?;
    let (sign, magnitude) = product(coefficient)?;
    let Expr::Pow(_, two) = square else {
        return None;
    };
    let lower = integer(c)?.checked_add(integer(base)?)?;
    if *degree != n(3)
        || integer(base)? <= 1
        || integer(inner)? <= 1
        || *one != n(1)
        || lower <= 8
        || **e != Expr::Const(MathConst::E)
        || **two != n(2)
        || *scale != n(5)
        || *offset != n(1)
        || *sign != n(-1)
        || integer(magnitude)? <= 0
    {
        return None;
    }
    Some(vec![
        relation(angle, Ge, &n(0)),
        relation(exponent, Ge, &n(1)),
        relation(radicand, Ge, &n(lower)),
        relation(&Expr::root(n(3), n(lower)), Gt, &n(2)),
        relation(left, Gt, &n(2)),
        relation(exponential, Le, &n(1)),
        relation(right, Le, &n(2)),
    ])
}

fn quadrant(left: &Expr, right: &Expr) -> Option<Rows> {
    let together = *right == n(1);
    let (a, b) = if together { sum(left)? } else { (left, right) };
    let s = arg(Sqrt, a)?;
    let x = arg(Sin, s)?;
    let c = call(Cos, x);
    let radicand = arg(Sqrt, b)?;
    if *radicand != if together { c.clone() } else { mul(&n(-1), &c) } {
        return None;
    }
    let mut result = vec![relation(s, Ge, &n(0)), relation(radicand, Ge, &n(0))];
    if together {
        let sc = mul(s, &c);
        result.extend([
            vec![pow(&add(s, &c), 2), add(&n(1), &mul(&n(2), &sc))],
            vec![
                pow(left, 2),
                add(&add(s, &c), &mul(&n(2), &call(Sqrt, &sc))),
            ],
            relation(&sc, Gt, &n(0)),
        ]);
    } else {
        result.push(relation(s, Gt, radicand));
        result.push(relation(&add(s, &c), Gt, &n(0)));
    }
    Some(result)
}

fn inverse(left: &Expr) -> Option<Rows> {
    let (first, log) = product(left)?;
    let (asin, angle) = difference(first)?;
    let x = arg(Asin, asin)?;
    let (a, base) = log_parts(log)?;
    let (square, offset) = sum(a)?;
    if *angle != mul(&Expr::Const(MathConst::Pi), &pow(&n(6), -1))
        || *square != pow(x, 2)
        || *offset != Expr::rat(9, 25)
        || integer(base)? <= 1
    {
        return None;
    }
    let half = Expr::rat(1, 2);
    let root = Expr::rat(4, 5);
    let factors = mul(&sub(x, &root), &add(x, &root));
    Some(vec![
        relation(&call(Abs, x), Le, &n(1)),
        vec![call(Sin, angle), half.clone()],
        vec![
            sub(a, &n(1)),
            sub(square, &Expr::rat(16, 25)),
            factors.clone(),
        ],
        relation(&mul(&sub(x, &half), &factors), Gt, &n(0)),
    ])
}

fn mixed(left: &Expr) -> Option<Rows> {
    let (root, factor) = product(left)?;
    let poly = arg(Sqrt, root)?;
    let (first, second) = difference(factor)?;
    let (scale, c) = product(first)?;
    let x = arg(Cos, c)?;
    let double = call(Cos, &mul(&n(2), x));
    if *scale != call(Sqrt, &n(2)) || *second != call(Sqrt, &add(&n(1), &double)) {
        return None;
    }
    let absolute = call(Abs, c);
    let mut rows = Vec::new();
    if *poly == sub(&sub(&mul(&n(4), x), &pow(x, 2)), &n(3)) {
        rows.push(vec![poly.clone(), mul(&sub(x, &n(1)), &sub(&n(3), x))]);
    }
    rows.extend([
        relation(poly, Ge, &n(0)),
        vec![
            second.clone(),
            call(Sqrt, &mul(&n(2), &pow(c, 2))),
            mul(scale, &absolute),
        ],
        relation(&sub(c, &absolute), Le, &n(0)),
        vec![mul(root, &sub(c, &absolute)), n(0)],
    ]);
    Some(rows)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn upper_bound_requires_nonpositive_exponent() {
        let x = Expr::sym("u");
        let angle = sub(&n(1), &call(Cos, &x));
        let tower = Expr::pow(n(3), Expr::pow(n(3), angle));
        let lhs = Expr::root(n(3), add(&n(13), &tower));
        let rhs = |sign| {
            let exponent = mul(&mul(&n(sign), &n(2)), &pow(&x, 2));
            let exp = Expr::pow(Expr::Const(MathConst::E), exponent);
            call(Sqrt, &sub(&mul(&n(5), &exp), &n(1)))
        };
        assert!(bounds(&lhs, &rhs(-1)).is_some());
        assert!(bounds(&lhs, &rhs(1)).is_none());
    }

    #[test]
    fn comparison_checks_the_angle_and_sign() {
        let x = Expr::sym("u");
        let a = call(Sqrt, &call(Sin, &x));
        let b = call(Cos, &x);
        assert!(quadrant(&a, &call(Sqrt, &mul(&n(-1), &b))).is_some());
        assert!(quadrant(&a, &call(Sqrt, &b)).is_none());
        assert!(quadrant(&a, &n(1)).is_none());
    }
}
