use super::*;

pub(super) fn impossible(lhs: &E, rhs: &E, x: &E) -> Option<Rows> {
    if let Some(rad) = arg(Sqrt, lhs) {
        return radical(rad, rhs, x);
    }
    let E::Mul(terms) = lhs else { return None };
    let [amplitude, wave] = terms.as_slice() else {
        return None;
    };
    if let E::Mul(parts) = amplitude
        && (arg(Cos, wave).is_some() || arg(Sin, wave).is_some())
    {
        let [scale, root] = parts.as_slice() else {
            return None;
        };
        let a = integer(scale)?;
        let b = integer(arg(Sqrt, root)?)?;
        let c = integer(rhs)?;
        let max_square = a.checked_mul(a)?.checked_mul(b)?;
        let target = c.checked_mul(c)?;
        if b <= 0 || max_square >= target {
            return None;
        }
        return Some(vec![
            relation(sq(wave.clone()), RelOp::Le, n(1)),
            vec![sq(amplitude.clone()), n(max_square)],
            relation(sq(lhs.clone()), RelOp::Le, n(max_square)),
            relation(n(max_square), RelOp::Lt, sq(rhs.clone())),
        ]);
    }
    product(amplitude, wave, rhs, x)
}

// (sin x + a cos x)^2 + (a sin x - cos x)^2 = 1 + a^2.
fn complement(linear: &E, x: &E) -> Option<(E, i64)> {
    let E::Add(terms) = linear else { return None };
    let [s, E::Mul(parts)] = terms.as_slice() else {
        return None;
    };
    let [a, c] = parts.as_slice() else {
        return None;
    };
    if *s != sin(x) || *c != cos(x) {
        return None;
    }
    let square = if let Some(rad) = arg(Sqrt, a) {
        integer(rad)?
    } else {
        let value = integer(a)?;
        value.checked_mul(value)?
    };
    (1..=1000)
        .contains(&square)
        .then(|| (sub(mul(a.clone(), s.clone()), c.clone()), square + 1))
}

fn product(linear: &E, wave: &E, rhs: &E, x: &E) -> Option<Rows> {
    let (other, max) = complement(linear, x)?;
    let target = integer(rhs)?;
    let four = mul(n(4), x.clone());
    if target.checked_mul(target)? != max || *wave != sin(&four) {
        return None;
    }
    let twice = cos(&mul(n(2), x.clone()));
    let numerator = max - 2;
    let value = 2 * numerator * numerator - max * max;
    if value == 0 {
        return None;
    }
    Some(vec![
        vec![add(sq(linear.clone()), sq(other.clone())), n(max)],
        relation(sq(wave.clone()), RelOp::Le, n(1)),
        vec![mul(sq(linear.clone()), sq(wave.clone())), n(max)],
        vec![sq(linear.clone()), n(max)],
        vec![sq(wave.clone()), n(1)],
        vec![other, n(0)],
        vec![
            sq(cos(x)),
            mul(n(max - 1), sq(sin(x))),
            E::rat(max - 1, max),
        ],
        vec![
            twice.clone(),
            sub(mul(n(2), sq(cos(x))), n(1)),
            E::rat(numerator, max),
        ],
        vec![
            cos(&four),
            sub(mul(n(2), sq(twice)), n(1)),
            E::rat(value, max * max),
        ],
        relation(sq(wave.clone()), RelOp::Lt, n(1)),
    ])
}

fn radical(rad: &E, rhs: &E, x: &E) -> Option<Rows> {
    let (other, max) = complement(rhs, x)?;
    let triple = sin(&mul(n(3), x.clone()));
    if *rad != add(n(max), sq(triple.clone())) {
        return None;
    }
    let s = sin(x);
    let value = 3 * max - 4;
    Some(vec![
        vec![add(sq(rhs.clone()), sq(other.clone())), n(max)],
        vec![sq(rhs.clone()), rad.clone()],
        vec![add(sq(triple.clone()), sq(other.clone())), n(0)],
        vec![triple.clone(), n(0)],
        vec![other, n(0)],
        vec![
            add(sq(s.clone()), sq(cos(x))),
            mul(n(max), sq(s.clone())),
            n(1),
        ],
        vec![sq(s.clone()), E::rat(1, max)],
        vec![
            triple.clone(),
            mul(s.clone(), sub(n(3), mul(n(4), sq(s.clone())))),
            mul(E::rat(value, max), s),
        ],
        relation(sq(triple), RelOp::Gt, n(0)),
    ])
}

pub(super) fn system(rule: &str, equations: &[E]) -> Option<Rows> {
    let [
        E::Rel(RelOp::Eq, first, zero),
        E::Rel(RelOp::Eq, second, rhs),
    ] = equations
    else {
        return None;
    };
    if **zero != n(0) {
        return None;
    }
    match (rule, first.as_ref()) {
        ("trig_sys_separable", E::Add(terms)) => {
            let [s, t] = terms.as_slice() else {
                return None;
            };
            let x = arg(Sin, s)?;
            let y = arg(Tan, t)?;
            if !independent(x, y) || **second != add(sq(s.clone()), sq(t.clone())) {
                return None;
            }
            let k = integer(rhs)?;
            if !(1..=2).contains(&k) {
                return None;
            }
            Some(vec![
                vec![t.clone(), mul(n(-1), s.clone())],
                vec![second.as_ref().clone(), mul(n(2), sq(s.clone())), n(k)],
                vec![sq(s.clone()), E::rat(k, 2)],
                vec![
                    cos(&mul(n(2), x.clone())),
                    sub(n(1), mul(n(2), sq(s.clone()))),
                    n(1 - k),
                ],
            ])
        }
        ("trig_sys_zero_product", E::Mul(parts)) if **rhs == n(0) => zero_product(parts, second),
        _ => None,
    }
}

fn independent(x: &E, y: &E) -> bool {
    matches!((x, y), (E::Symbol(_), E::Symbol(_))) && x != y
}

fn zero_product(parts: &[E], second: &E) -> Option<Rows> {
    let [root, c] = parts else { return None };
    let s = arg(Sqrt, root)?;
    let x = arg(Sin, s)?;
    let y = arg(Cos, c)?;
    let double = cos(&mul(n(2), y.clone()));
    let twice = mul(n(2), sq(s.clone()));
    if !independent(x, y) || *second != sub(sub(twice.clone(), double.clone()), n(2)) {
        return None;
    }
    Some(vec![
        relation(s.clone(), RelOp::Ge, n(0)),
        vec![double.clone(), sub(mul(n(2), sq(c.clone())), n(1))],
        vec![
            twice.clone(),
            add(n(2), double),
            add(n(1), mul(n(2), sq(c.clone()))),
        ],
        relation(twice, RelOp::Ge, n(1)),
        relation(s.clone(), RelOp::Gt, n(0)),
        vec![c.clone(), n(0)],
        vec![sq(s.clone()), E::rat(1, 2)],
        vec![s.clone(), mul(E::rat(1, 2), f(Sqrt, n(2)))],
    ])
}
