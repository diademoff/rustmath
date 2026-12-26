//! Exact intermediate calculations for proved trigonometric conclusions.

use math_core::{Answer, Expr as E, FuncKind, FuncKind::*, MathConst, RelOp, Step, canon};

#[path = "render_school_trig_angles.rs"]
mod angles;
#[path = "render_school_trig_bounds.rs"]
mod bounds;
pub(crate) use angles::pi_ratio;

type Rows = Vec<Vec<E>>;

pub(super) fn rows(step: &Step, answer: &Answer) -> Option<Rows> {
    let rule = step.rule.as_str();
    if let E::System(equations) = &step.before {
        return bounds::system(rule, equations);
    }
    let E::Rel(RelOp::Eq, lhs, rhs) = &step.before else {
        return None;
    };
    let symbols = step.before.free_symbols();
    if symbols.len() != 1 {
        return None;
    }
    let x = E::Symbol(symbols.into_iter().next()?);
    match (rule, step.args.as_slice()) {
        ("kernel_filter_domain_roots", args) => guarded(lhs, rhs, &x, args),
        ("trig_eq_no_solution", []) if matches!(answer, Answer::NoSolution { .. }) => {
            bounds::impossible(lhs, rhs, &x)
        }
        ("trig_eq_basic", []) => angles::nested(lhs, rhs, &x),
        ("trig_eq_basic", [witness]) => exponential(lhs, rhs, &x, witness),
        ("trig_eq_quadratic", [factors]) if **rhs == n(0) => angles::quadratic(lhs, &x, factors),
        _ => None,
    }
}

fn n(value: i64) -> E {
    E::int(value)
}

fn integer(expr: &E) -> Option<i64> {
    let E::Int(i) = expr else { return None };
    i.to_i64()
}

fn pi(num: i64, den: i64) -> E {
    let p = E::constant(MathConst::Pi);
    match num {
        0 => n(0),
        _ if num == den => p,
        _ => mul(E::rat(num, den), p),
    }
}

fn add(a: E, b: E) -> E {
    E::add(vec![a, b])
}

fn sub(a: E, b: E) -> E {
    add(a, mul(n(-1), b))
}

fn mul(a: E, b: E) -> E {
    E::mul(vec![a, b])
}

fn sq(a: E) -> E {
    E::pow(a, n(2))
}

fn f(kind: FuncKind, arg: E) -> E {
    E::func(kind, vec![arg])
}

fn sin(a: &E) -> E {
    f(Sin, a.clone())
}

fn cos(a: &E) -> E {
    f(Cos, a.clone())
}

fn arg(kind: FuncKind, expr: &E) -> Option<&E> {
    let E::Func(k, args) = expr else { return None };
    let [a] = args.as_slice() else { return None };
    (*k == kind).then_some(a)
}

fn relation(a: E, op: RelOp, b: E) -> Vec<E> {
    vec![E::rel(op, a, b)]
}

fn guarded(lhs: &E, rhs: &E, x: &E, args: &[E]) -> Option<Rows> {
    let s = sin(x);
    let double = mul(n(2), x.clone());
    if let [E::Rel(RelOp::Eq, _, _), rejected, period] = args {
        let u = arg(Sin, rhs)?;
        let c = cos(u);
        let rad = arg(Sqrt, lhs)?;
        let E::Mul(parts) = u else { return None };
        let [k, base] = parts.as_slice() else {
            return None;
        };
        let scale = integer(k)?.checked_mul(2)?;
        if *rad != sub(n(1), c.clone())
            || base != x
            || scale <= 0
            || *rejected != pi(3, scale)
            || *period != pi(4, scale)
        {
            return None;
        }
        return Some(vec![
            relation(rhs.clone(), RelOp::Ge, n(0)),
            vec![rad.clone(), sq(rhs.clone()), sub(n(1), sq(c.clone()))],
            vec![mul(c.clone(), sub(n(1), c)), n(0)],
            vec![
                sin(&mul(k.clone(), rejected.clone())),
                sin(&pi(3, 2)),
                n(-1),
            ],
            relation(sin(&pi(3, 2)), RelOp::Lt, n(0)),
        ]);
    }
    let E::Mul(parts) = lhs else { return None };
    let [first, second] = parts.as_slice() else {
        return None;
    };
    if *rhs == n(0) {
        return shifted_product(first, second, x, args);
    }
    if *lhs == sign_ratio(&s) && *rhs == sub(n(1), cos(&double)) {
        return Some(vec![
            relation(s.clone(), RelOp::Neq, n(0)),
            vec![rhs.clone(), mul(n(2), sq(s.clone()))],
            relation(mul(n(2), sq(s.clone())), RelOp::Gt, n(0)),
            vec![lhs.clone(), n(1)],
            relation(s.clone(), RelOp::Gt, n(0)),
            vec![sq(s.clone()), E::rat(1, 2)],
            vec![s, mul(E::rat(1, 2), f(Sqrt, n(2)))],
        ]);
    }
    ratio_product(first, second, rhs, x)
}

fn sign_ratio(a: &E) -> E {
    mul(f(Abs, a.clone()), E::pow(a.clone(), n(-1)))
}

fn ratio_product(first: &E, second: &E, rhs: &E, x: &E) -> Option<Rows> {
    let s = sin(x);
    let d = sub(n(1), cos(x));
    if *first != sign_ratio(&d) || *second != s {
        return None;
    }
    let E::Mul(factors) = rhs else { return None };
    let [E::Mul(left), c] = factors.as_slice() else {
        return None;
    };
    let [k, square] = left.as_slice() else {
        return None;
    };
    if *c != cos(x) || *square != sq(s.clone()) || integer(k)? <= 0 {
        return None;
    }
    let double = sin(&mul(n(2), x.clone()));
    Some(vec![
        relation(d.clone(), RelOp::Neq, n(0)),
        relation(c.clone(), RelOp::Le, n(1)),
        relation(d, RelOp::Gt, n(0)),
        vec![first.clone(), n(1)],
        vec![double.clone(), E::mul(vec![n(2), s.clone(), c.clone()])],
        vec![mul(s, sub(n(1), mul(E::rat(integer(k)?, 2), double))), n(0)],
        vec![sub(n(1), cos(&n(0))), n(0)],
        vec![sub(n(1), cos(&pi(1, 1))), n(2)],
    ])
}

fn shifted_product(first: &E, second: &E, x: &E, args: &[E]) -> Option<Rows> {
    let [excluded, period] = args else {
        return None;
    };
    let rad = arg(Sqrt, second)?;
    let E::Add(angle) = arg(Sin, rad)? else {
        return None;
    };
    let [base, shift] = angle.as_slice() else {
        return None;
    };
    if base != x
        || *first != add(n(1), mul(n(2), cos(x)))
        || *excluded != pi(4, 3)
        || *period != pi(2, 1)
    {
        return None;
    }
    // Both cosine candidates lie strictly inside their respective half-circles.
    let (a, b) = angles::pi_ratio(shift)?;
    if a < 0 || a.checked_mul(3)? >= b {
        return None;
    }
    let good = pi(2, 3);
    let at = |v| sin(&add(v, shift.clone()));
    Some(vec![
        relation(rad.clone(), RelOp::Ge, n(0)),
        vec![mul(first.clone(), rad.clone()), n(0)],
        vec![cos(&good), E::rat(-1, 2)],
        vec![cos(excluded), E::rat(-1, 2)],
        relation(at(good), RelOp::Gt, n(0)),
        relation(at(excluded.clone()), RelOp::Lt, n(0)),
        vec![at(sub(pi(1, 1), shift.clone())), sin(&pi(1, 1)), n(0)],
    ])
}

fn exponential(lhs: &E, rhs: &E, x: &E, witness: &E) -> Option<Rows> {
    let E::Add(terms) = lhs else { return None };
    let [power, reciprocal @ E::Pow(base, exponent)] = terms.as_slice() else {
        return None;
    };
    let E::Add(parts) = exponent.as_ref() else {
        return None;
    };
    let [offset, _] = parts.as_slice() else {
        return None;
    };
    let s = sin(x);
    let twice = mul(n(2), s.clone());
    if *power != E::pow(n(4), s.clone())
        || **base != n(2)
        || **exponent != sub(offset.clone(), twice.clone())
    {
        return None;
    }
    let k = integer(offset)?;
    if !(3..=30).contains(&k) {
        return None;
    }
    let large = 1_i64 << (k - 1);
    let other = E::rat(k - 1, 2);
    let half = E::rat(1, 2);
    let factors = mul(
        add(s.clone(), E::rat(-1, 2)),
        add(s.clone(), E::rat(1 - k, 2)),
    );
    if *rhs != n(large + 2) || *witness != E::rel(RelOp::Eq, factors.clone(), n(0)) {
        return None;
    }
    let p = power.clone();
    let mut result = vec![
        vec![p.clone(), E::pow(n(2), twice)],
        vec![mul(p.clone(), reciprocal.clone()), n(2 * large)],
        vec![
            add(
                sub(sq(p.clone()), mul(rhs.clone(), p.clone())),
                n(2 * large),
            ),
            n(0),
        ],
        vec![mul(sub(p.clone(), n(2)), sub(p, n(large))), n(0)],
        vec![factors, n(0)],
    ];
    if k > 3 {
        result.push(relation(other, RelOp::Gt, n(1)));
        result.push(relation(s.clone(), RelOp::Le, n(1)));
        result.push(vec![s, half]);
    }
    Some(result)
}

#[cfg(test)]
mod tests {
    use super::*;
    use math_core::{BaseSet, Confidence, Obligation, RuleId};

    #[test]
    fn amplitude_requires_strict_excess() {
        let x = E::sym("u");
        let lhs = mul(mul(n(2), f(Sqrt, n(2))), cos(&add(sq(x.clone()), n(1))));
        let before = E::rel(RelOp::Eq, lhs.clone(), n(3));
        let step = Step::conclusion(
            RuleId::new("trig_eq_no_solution"),
            before.clone(),
            before,
            Obligation::NoSolutionProof,
            Confidence::Proved,
            vec![],
        );
        let answer = Answer::NoSolution {
            base_set: BaseSet::Real,
        };
        assert_eq!(
            rows(&step, &answer).and_then(|r| r.last().cloned()),
            Some(relation(n(8), RelOp::Lt, sq(n(3))))
        );
        assert!(bounds::impossible(&lhs, &n(2), &x).is_none());
    }

    #[test]
    fn nested_levels_are_factors_inside_the_principal_range() {
        let x = E::sym("z");
        for (kind, k, rhs, expected) in [
            (Cos, 3, E::rat(1, 2), vec![1, 5]),
            (Acos, 3, E::rat(1, 2), vec![1, 5, 13, 17]),
            (Acot, 5, n(1), vec![3, 15, 27]),
        ] {
            let inner = f(kind, x.clone());
            let lhs = sin(&mul(n(k), inner.clone()));
            let factors = E::mul(
                expected
                    .into_iter()
                    .map(|j| sub(inner.clone(), pi(j, 6 * k)))
                    .collect(),
            );
            assert!(
                angles::nested(&lhs, &rhs, &x).is_some_and(|r| r.contains(&vec![factors, n(0)]))
            );
        }
    }

    #[test]
    fn rejected_radical_angle_must_match_frequency() {
        let x = E::sym("x");
        let angle = mul(n(2), x.clone());
        let rad = sub(n(1), cos(&angle));
        let lhs = f(Sqrt, rad.clone());
        let rhs = sin(&angle);
        let mut args = [E::rel(RelOp::Eq, rad, sq(rhs.clone())), pi(3, 4), pi(1, 1)];
        assert!(guarded(&lhs, &rhs, &x, &args).is_some());
        args[1] = pi(1, 4);
        assert!(guarded(&lhs, &rhs, &x, &args).is_none());
    }
}
