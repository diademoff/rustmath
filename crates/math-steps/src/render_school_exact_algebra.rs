use super::{Answer, Completeness, E, FuncKind, RelOp, Rows, SymbolId, canon};
use math_core::{canon::QuadSurd, num::Rat, poly::MultiPoly};

fn pow(x: &E, n: i64) -> E {
    E::pow(x.clone(), E::int(n))
}

fn sub(x: E, y: E) -> E {
    E::add(vec![x, E::mul(vec![E::int(-1), y])])
}

fn frac(x: E, y: &E) -> E {
    E::mul(vec![x, pow(y, -1)])
}

fn poly(x: &E) -> Option<MultiPoly> {
    MultiPoly::from_expr(x).ok()?
}

fn integer(x: &E) -> Option<i64> {
    let E::Int(i) = x else { return None };
    i.to_i64()
}

pub(super) fn root_comparison(expr: &E) -> Option<Rows> {
    let E::Rel(op @ (RelOp::Lt | RelOp::Le), l, r) = expr else {
        return None;
    };
    let root = |e: &E| {
        let E::Func(FuncKind::Root, args) = e else {
            return None;
        };
        let [n, rad] = args.as_slice() else {
            return None;
        };
        let n = integer(n)?;
        (n > 0 && n % 2 == 0).then(|| (n, rad.clone()))
    };
    let ((m, a), (n, b)) = (root(l)?, root(r)?);
    let (mut d, mut rem) = (m, n);
    while rem != 0 {
        (d, rem) = (rem, d % rem);
    }
    Some(vec![
        vec![E::rel(RelOp::Ge, a.clone(), E::int(0))],
        vec![E::rel(RelOp::Ge, b.clone(), E::int(0))],
        vec![E::rel(*op, pow(&a, n / d), pow(&b, m / d))],
    ])
}

fn affine_sum(target: &E) -> Option<MultiPoly> {
    let E::Sum {
        body,
        var,
        lower,
        upper,
    } = target
    else {
        return None;
    };
    let (lo, hi) = (integer(lower)?, integer(upper)?);
    let count = hi.checked_sub(lo)?.checked_add(1)?;
    let p = poly(body)?;
    if count <= 0 || p.degree_in(var) != 1 {
        return None;
    }
    // The mean of an affine sequence is its value at the midpoint.
    let mid = poly(&E::rat(lo.checked_add(hi)?, 2))?;
    p.substitute_var(var, &mid)
        .ok()?
        .checked_scale(&Rat::from_i64(count))
        .ok()
}

pub(super) fn progression(items: &[E], answer: &Answer) -> Option<Rows> {
    let [E::Rel(RelOp::Eq, given, rhs), E::Rel(RelOp::Eq, x, target)] = items else {
        return None;
    };
    let Answer::RootSet {
        roots,
        completeness: Completeness::Complete,
    } = answer
    else {
        return None;
    };
    let [root] = roots.as_slice() else {
        return None;
    };
    if !matches!(x.as_ref(), E::Symbol(_)) || !rhs.free_symbols().is_empty() {
        return None;
    }
    let g = poly(given)?;
    let mut rows = vec![vec![g.to_expr(), *rhs.clone()]];
    if matches!(target.as_ref(), E::Sum { .. }) {
        let total = affine_sum(target)?;
        let multiple = total.exact_div(&g).ok()??;
        multiple.as_constant()?;
        let k = multiple.to_expr();
        rows.push(vec![*x.clone(), *target.clone(), total.to_expr()]);
        rows.push(vec![
            E::mul(vec![k.clone(), g.to_expr()]),
            E::mul(vec![k, *rhs.clone()]),
            root.expr.clone(),
        ]);
    } else {
        let t = poly(target)?;
        if g.terms().len() != 1 || t.terms().len() != 1 {
            return None;
        }
        let var = given.free_symbols().into_iter().next()?;
        let (a, b) = (g.degree_in(&var), t.degree_in(&var));
        if !(2..=12).contains(&a)
            || !(1..=12).contains(&b)
            || t.checked_pow(a).ok()? != g.checked_pow(b).ok()?
        {
            return None;
        }
        rows.push(vec![*x.clone(), t.to_expr()]);
        rows.push(vec![
            pow(x, a.into()),
            pow(&g.to_expr(), b.into()),
            pow(rhs, b.into()),
            pow(&root.expr, a.into()),
        ]);
    }
    Some(rows)
}

pub(super) fn evaluate(args: &[E], result: &E) -> Option<Rows> {
    let [target, E::System(conditions)] = args else {
        return None;
    };
    match conditions.as_slice() {
        [
            E::Rel(RelOp::Gt, x, z),
            E::Rel(RelOp::Gt, y, w),
            E::Rel(RelOp::Eq, p, q),
        ] if **z == E::int(0) && z == w && w == q => ratio(target, result, x, y, p),
        [E::Rel(RelOp::Eq, sum, s), E::Rel(RelOp::Eq, product, p)] => {
            reciprocal_cubes(target, result, sum, product, s, p)
        }
        _ => None,
    }
}

fn ratio(target: &E, result: &E, x: &E, y: &E, equation: &E) -> Option<Rows> {
    let (E::Symbol(a), E::Symbol(b)) = (x, y) else {
        return None;
    };
    let E::Mul(parts) = target else { return None };
    let [num, E::Pow(den, exp)] = parts.as_slice() else {
        return None;
    };
    if **exp != E::int(-1)
        || a == b
        || *num != E::add(vec![x.clone(), y.clone()])
        || **den != sub(x.clone(), y.clone())
    {
        return None;
    }
    // For (x+y)/(x-y)=r the candidate factor is x - ((r+1)/(r-1))y.
    let r = poly(result)?.as_constant()?.clone();
    let k = r
        .checked_add(&Rat::one())
        .ok()?
        .checked_div(&r.checked_sub(&Rat::one()).ok()?)
        .ok()?;
    let k = MultiPoly::constant(k).to_expr();
    let ky = E::mul(vec![k.clone(), y.clone()]);
    let factor = sub(x.clone(), ky.clone());
    let other = poly(equation)?.exact_div(&poly(&factor)?).ok()??;
    if other.is_zero()
        || !other.terms().values().all(Rat::is_positive)
        || !other
            .to_expr()
            .free_symbols()
            .iter()
            .all(|v| v == a || v == b)
    {
        return None;
    }
    Some(vec![
        vec![E::mul(vec![factor, other.to_expr()]), E::int(0)],
        vec![E::rel(RelOp::Gt, other.to_expr(), E::int(0))],
        vec![x.clone(), ky],
        vec![
            target.clone(),
            frac(E::add(vec![k.clone(), E::int(1)]), &sub(k, E::int(1))),
            result.clone(),
        ],
    ])
}

fn reciprocal_cubes(target: &E, result: &E, sum: &E, product: &E, s: &E, p: &E) -> Option<Rows> {
    let E::Add(pair) = sum else { return None };
    let [a @ E::Symbol(_), b @ E::Symbol(_)] = pair.as_slice() else {
        return None;
    };
    let abs = E::func(FuncKind::Abs, vec![b.clone()]);
    let left = frac(E::int(1), &pow(a, 3));
    if *product != E::mul(pair.clone())
        || *target != sub(left.clone(), frac(abs.clone(), &pow(b, 4)))
        || !poly(s)?.as_constant()?.is_negative()
        || !poly(p)?.as_constant()?.is_positive()
    {
        return None;
    }
    let identity = |s: &E, p: &E| {
        frac(
            sub(pow(s, 3), E::mul(vec![E::int(3), p.clone(), s.clone()])),
            &pow(p, 3),
        )
    };
    Some(vec![
        vec![E::rel(RelOp::Lt, a.clone(), E::int(0))],
        vec![E::rel(RelOp::Lt, b.clone(), E::int(0))],
        vec![abs, E::mul(vec![E::int(-1), b.clone()])],
        vec![
            target.clone(),
            E::add(vec![left, frac(E::int(1), &pow(b, 3))]),
            frac(E::add(vec![pow(a, 3), pow(b, 3)]), &pow(product, 3)),
        ],
        vec![
            identity(sum, product),
            identity(&canon(s).ok()?, p),
            result.clone(),
        ],
    ])
}

pub(super) fn trig_square(obj: &E, x: &SymbolId, minimum: &E) -> Option<Rows> {
    let E::Add(outer) = obj else { return None };
    let [E::Add(inner), E::Mul(last)] = outer.as_slice() else {
        return None;
    };
    let [E::Mul(first), E::Mul(middle)] = inner.as_slice() else {
        return None;
    };
    let ([a, cos2], [b, sin], [c, sin2]) = (first.as_slice(), middle.as_slice(), last.as_slice())
    else {
        return None;
    };
    let trig = |kind| E::func(kind, vec![E::Symbol(x.clone())]);
    if *cos2 != pow(&trig(FuncKind::Cos), 2) || *sin != trig(FuncKind::Sin) || *sin2 != pow(sin, 2)
    {
        return None;
    }
    let d = integer(c)?.checked_sub(integer(a)?)?;
    if d <= 0 {
        return None;
    }
    let surd = |e: &E| QuadSurd::try_from_expr(e).ok().flatten();
    let shift = surd(b)?
        .checked_div(&surd(&E::int(d.checked_mul(2)?))?)
        .ok()?;
    let offset = surd(&E::int(d))?
        .checked_mul(&shift.checked_pow(2).ok()?)
        .ok()?;
    if surd(a)?.checked_sub(&offset).ok()? != surd(minimum)? {
        return None;
    }
    let square = pow(&E::add(vec![sin.clone(), shift.to_expr()]), 2);
    Some(vec![
        vec![cos2.clone(), sub(E::int(1), sin2.clone())],
        vec![
            obj.clone(),
            E::add(vec![E::mul(vec![E::int(d), square]), minimum.clone()]),
        ],
        vec![E::rel(RelOp::Ge, obj.clone(), minimum.clone())],
    ])
}
