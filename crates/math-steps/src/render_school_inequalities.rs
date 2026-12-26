//! Exact reductions for verified conclusions that have no recorded substeps.
use math_core::{Answer, Expr, FuncKind, FuncKind::*, RelOp, RelOp::*, Step};

#[path = "render_school_inequalities_trig.rs"]
mod trig;

type Rows = Vec<Vec<Expr>>;

pub(super) fn rows(step: &Step, _answer: &Answer) -> Option<Rows> {
    let Expr::Rel(op, left, right) = &step.before else {
        return None;
    };
    match (step.rule.as_str(), *op) {
        ("abs_eq_split_cases", Eq) => {
            distances(left, right).or_else(|| distance_ratio(&step.before))
        }
        ("kernel_build_sign_chart", Lt) => exponential(left, right).or_else(|| surd(left, right)),
        ("kernel_build_sign_chart", Ge) => nested(left, right),
        ("kernel_build_sign_chart", Gt) => radical(left, right),
        ("kernel_build_sign_chart", Le) => cancel_logs(left, right),
        (rule, op) => trig::rows(rule, op, left, right),
    }
}

fn n(value: i64) -> Expr {
    Expr::int(value)
}

fn integer(e: &Expr) -> Option<i64> {
    let Expr::Int(i) = e else { return None };
    i.to_i64()
}

fn add(a: &Expr, b: &Expr) -> Expr {
    Expr::add(vec![a.clone(), b.clone()])
}

fn mul(a: &Expr, b: &Expr) -> Expr {
    Expr::mul(vec![a.clone(), b.clone()])
}

fn sub(a: &Expr, b: &Expr) -> Expr {
    add(a, &mul(&n(-1), b))
}

fn pow(a: &Expr, k: i64) -> Expr {
    Expr::pow(a.clone(), n(k))
}

fn call(kind: FuncKind, a: &Expr) -> Expr {
    Expr::func(kind, vec![a.clone()])
}

fn relation(a: &Expr, op: RelOp, b: &Expr) -> Vec<Expr> {
    vec![Expr::rel(op, a.clone(), b.clone())]
}

fn sum(e: &Expr) -> Option<(&Expr, &Expr)> {
    let Expr::Add(v) = e else { return None };
    let [a, b] = v.as_slice() else { return None };
    Some((a, b))
}

fn product(e: &Expr) -> Option<(&Expr, &Expr)> {
    let Expr::Mul(v) = e else { return None };
    let [a, b] = v.as_slice() else { return None };
    Some((a, b))
}

fn difference(e: &Expr) -> Option<(&Expr, &Expr)> {
    let (a, neg) = sum(e)?;
    let (sign, b) = product(neg)?;
    (*sign == n(-1)).then_some((a, b))
}

fn arg(kind: FuncKind, e: &Expr) -> Option<&Expr> {
    let Expr::Func(k, v) = e else { return None };
    let [a] = v.as_slice() else { return None };
    (*k == kind).then_some(a)
}

fn log_parts(e: &Expr) -> Option<(&Expr, &Expr)> {
    let Expr::Func(Log, v) = e else { return None };
    let [a, b] = v.as_slice() else { return None };
    Some((a, b))
}

fn distances(left: &Expr, right: &Expr) -> Option<Rows> {
    let (a, b) = sum(left)?;
    let (u, v) = (arg(Abs, a)?, arg(Abs, b)?);
    let (t, lo) = difference(u)?;
    let (hi, other) = difference(v)?;
    if t != other
        || integer(hi)?.checked_sub(integer(lo)?)? != integer(right)?
        || integer(right)? < 0
    {
        return None;
    }
    Some(vec![
        vec![add(u, v), sub(hi, lo), right.clone()],
        relation(u, Ge, &n(0)),
        relation(v, Ge, &n(0)),
        relation(t, Ge, lo),
        relation(t, Le, hi),
    ])
}

// Equality in |x| ≤ |x-d| + d for d > 0 requires x ≥ d.
pub(super) fn distance_ratio(expr: &Expr) -> Option<Rows> {
    let Expr::Rel(Eq, left, right) = expr else {
        return None;
    };
    let (numerator, inverse) = product(left)?;
    let Expr::Pow(denominator, exponent) = inverse else {
        return None;
    };
    let (first, a) = difference(numerator)?;
    let (second, b) = difference(denominator)?;
    let x = arg(Abs, first)?;
    let shifted = arg(Abs, second)?;
    let (other, gap) = difference(shifted)?;
    let (d, offset) = (integer(gap)?, integer(b)?);
    if **right != n(1)
        || **exponent != n(-1)
        || !matches!(x, Expr::Symbol(_))
        || x != other
        || offset < 0
        || d <= 0
        || integer(a)?.checked_sub(offset)? != d
    {
        return None;
    }
    let mut rows = vec![relation(second, Neq, b)];
    if offset > 0 {
        rows.push(relation(x, Neq, &n(d.checked_sub(offset)?)));
    }
    rows.extend([
        relation(x, Neq, a),
        relation(numerator, Eq, denominator),
        vec![sub(first, second), sub(a, b), gap.clone()],
        relation(shifted, Eq, second),
        relation(x, Ge, gap),
    ]);
    Some(rows)
}

fn exponential(left: &Expr, right: &Expr) -> Option<Rows> {
    let Expr::Pow(base, log) = left else {
        return None;
    };
    let (a, b) = log_parts(log)?;
    let reciprocal = |e: &Expr| {
        let Expr::Rat(r) = e else { return None };
        let d = r.denom().to_i64()?;
        (d > 1 && *e == Expr::rat(1, d)).then_some(d)
    };
    let d = reciprocal(base)?;
    let k = reciprocal(b)?;
    if integer(right)? != d.checked_mul(d)? {
        return None;
    }
    Some(vec![
        relation(a, Gt, &n(0)),
        vec![right.clone(), pow(base, -2)],
        relation(log, Gt, &n(-2)),
        vec![pow(b, -2), n(k.checked_mul(k)?)],
        relation(a, Lt, &n(k.checked_mul(k)?)),
    ])
}

fn nested(left: &Expr, right: &Expr) -> Option<Rows> {
    let (inner, b) = log_parts(left)?;
    let (a, base) = log_parts(inner)?;
    if *right != n(1) || *b != Expr::rat(1, 2) || integer(base)? <= 1 {
        return None;
    }
    Some(vec![
        relation(inner, Gt, &n(0)),
        relation(inner, Le, b),
        relation(a, Gt, &n(1)),
        relation(a, Le, &call(Sqrt, base)),
    ])
}

fn surd(left: &Expr, right: &Expr) -> Option<Rows> {
    let (a, b) = log_parts(left)?;
    let (p, q) = difference(b)?;
    if *right != n(2) || *p != call(Sqrt, &n(6)) || *q != call(Sqrt, &n(2)) {
        return None;
    }
    let common = mul(&n(4), &call(Sqrt, &n(3)));
    let limit = sub(&n(8), &common);
    let mut rows = vec![
        relation(b, Gt, &n(1)),
        vec![pow(b, 2), limit.clone()],
        relation(a, Gt, &n(0)),
        relation(a, Lt, &limit),
    ];
    let (poly, tail) = difference(a)?;
    if *tail != common {
        return None;
    }
    rows.push(relation(poly, Lt, &n(8)));
    if let Some((terms, c)) = sum(poly)
        && let Some((square, linear)) = sum(terms)
        && let Some((k, x)) = product(linear)
        && *square == pow(x, 2)
        && *k == n(4)
    {
        let shifted = pow(&add(x, &n(2)), 2);
        let bound = 12_i64.checked_sub(integer(c)?)?;
        rows.push(relation(&shifted, Lt, &n(bound)));
    }
    Some(rows)
}

fn radical(left: &Expr, right: &Expr) -> Option<Rows> {
    let (s, log4) = sum(left)?;
    let (c, log2) = difference(arg(Sqrt, s)?)?;
    let (square, b) = log_parts(log2)?;
    let Expr::Pow(x, degree) = square else {
        return None;
    };
    if *degree.as_ref() != n(2) || integer(b)? <= 1 || *log4 != Expr::log(pow(x, 4), b.clone()) {
        return None;
    }
    let delta = integer(c)?.checked_mul(2)?.checked_sub(integer(right)?)?;
    let mut rows = vec![
        relation(x, Neq, &n(0)),
        relation(log2, Le, c),
        vec![log4.clone(), mul(&n(2), log2)],
        vec![log2.clone(), sub(c, &pow(s, 2))],
        relation(&sub(&mul(&n(2), &pow(s, 2)), s), Lt, &n(delta)),
    ];
    if delta == 10 {
        let twice = mul(&n(2), s);
        rows.push(relation(
            &mul(&sub(&twice, &n(5)), &add(s, &n(2))),
            Lt,
            &n(0),
        ));
        rows.push(relation(s, Lt, &Expr::rat(5, 2)));
        let numerator = integer(c)?.checked_mul(4)?.checked_sub(25)?;
        rows.push(relation(log2, Gt, &Expr::rat(numerator, 4)));
    }
    Some(rows)
}

fn cancel_logs(left: &Expr, right: &Expr) -> Option<Rows> {
    let (first, one) = difference(left)?;
    let (second, square) = difference(right)?;
    let (a, base) = log_parts(first)?;
    let (b, other) = log_parts(second)?;
    let (leading, x) = difference(a)?;
    let (k, xx) = product(leading)?;
    let log = Expr::log(x.clone(), base.clone());
    let coefficient = integer(k)?.checked_mul(integer(base)?)?;
    if *one != n(1)
        || base != other
        || integer(base)? <= 1
        || integer(k)? <= 0
        || *xx != pow(x, 2)
        || *square != pow(&log, 2)
        || *b != sub(&mul(&n(coefficient), x), base)
    {
        return None;
    }
    let factor = sub(&mul(k, x), &n(1));
    Some(vec![
        vec![a.clone(), mul(x, &factor)],
        vec![b.clone(), mul(base, &factor)],
        relation(x, Gt, &Expr::rat(1, integer(k)?)),
        vec![sub(first, second), sub(&log, &n(1))],
        relation(&add(square, &log), Le, &n(2)),
        relation(&mul(&add(&log, &n(2)), &sub(&log, &n(1))), Le, &n(0)),
    ])
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn distance_requires_the_full_gap() {
        let t = pow(&Expr::sym("u"), 2);
        let lhs = add(&call(Abs, &sub(&t, &n(4))), &call(Abs, &sub(&n(9), &t)));
        assert_eq!(
            distances(&lhs, &n(5)).and_then(|r| r.last().cloned()),
            Some(relation(&t, Le, &n(9)))
        );
        assert!(distances(&lhs, &n(6)).is_none());
    }

    #[test]
    fn distance_ratio_keeps_both_poles_before_using_triangle_equality() {
        let x = Expr::sym("u");
        let numerator = sub(&call(Abs, &x), &n(7));
        let input = |d| {
            let denominator = sub(&call(Abs, &sub(&x, &n(d))), &n(2));
            Expr::rel(Eq, mul(&numerator, &pow(&denominator, -1)), n(1))
        };
        let rows = distance_ratio(&input(5)).unwrap_or_default();
        assert!(rows.contains(&relation(&x, Neq, &n(3))));
        assert!(rows.contains(&relation(&x, Neq, &n(7))));
        assert_eq!(rows.last(), Some(&relation(&x, Ge, &n(5))));
        assert!(distance_ratio(&input(4)).is_none());
    }

    #[test]
    fn both_decreasing_bases_reverse_the_comparison() {
        let x = Expr::sym("u");
        let log = Expr::log(x.clone(), Expr::rat(1, 4));
        let lhs = Expr::pow(Expr::rat(1, 3), log);
        assert_eq!(
            exponential(&lhs, &n(9)).and_then(|r| r.last().cloned()),
            Some(relation(&x, Lt, &n(16)))
        );
        assert!(exponential(&lhs, &n(8)).is_none());
    }
}
