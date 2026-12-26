//! Calculations from verified school-problem witnesses.

use math_core::{Answer, Completeness, Expr as E, FuncKind, RelOp, Step, SymbolId, canon};
use std::collections::BTreeMap;

#[path = "render_school_exact_algebra.rs"]
mod algebra;

type Rows = Vec<Vec<E>>;
type Point = BTreeMap<SymbolId, E>;

pub(super) fn rows(step: &Step, answer: &Answer) -> Option<Rows> {
    let rule = step.rule.as_str();
    match (rule, &step.before, step.args.as_slice(), answer) {
        (
            "sys_v43_sym_cyclic_cubic" | "sys_v43_sym_sos" | "sys_v43_sos_ineq",
            E::System(items),
            _,
            _,
        ) => {
            let point = unique_point(answer)?;
            let mut rows = coordinates(point)?;
            rows.extend(checks(items, point)?);
            Some(rows)
        }
        ("sys_v43_int_box", E::System(items), _, _) => integer_box(items, answer),
        ("sys_v43_gp_monomial" | "sys_v43_ap_sum", E::System(items), [], _) => {
            algebra::progression(items, answer)
        }
        ("kernel_eval_exact_arith", input, [], Answer::Expr(value)) => {
            algebra::evaluate(call(input, "eval_where")?, value)
        }
        (
            "opt_extremum_cert",
            E::FuncCall {
                name,
                order: 0,
                args,
            },
            [w],
            Answer::Expr(value),
        ) => optimum(name.as_str(), args, w, value),
        (
            "opt_trig_periodic_argmin",
            input,
            [minimum],
            Answer::PeriodicSet {
                var,
                families,
                completeness: Completeness::Complete,
            },
        ) => {
            let [domain, objective] = call(input, "opt_argmin")? else {
                return None;
            };
            let [E::Symbol(x), _] = call(domain, "set_in")? else {
                return None;
            };
            (x == var && !families.is_empty() && families.len() <= 4).then_some(())?;
            let mut rows = algebra::trig_square(objective, x, minimum)?;
            for f in families {
                let at = substitute(objective, &Point::from([(x.clone(), f.base.clone())]))?;
                rows.push(vec![at, minimum.clone()]);
            }
            Some(rows)
        }
        _ => None,
    }
}

fn call<'a>(expr: &'a E, expected: &str) -> Option<&'a [E]> {
    match expr {
        E::FuncCall {
            name,
            order: 0,
            args,
        } if name.as_str() == expected => Some(args),
        _ => None,
    }
}

fn unique_point(answer: &Answer) -> Option<&Point> {
    match answer {
        Answer::SystemSolution {
            assignments,
            free_vars,
            completeness: Completeness::Complete,
        } if free_vars.is_empty() => Some(assignments),
        Answer::SolutionTuples {
            tuples,
            completeness: Completeness::Complete,
            ..
        } if tuples.len() == 1 => tuples.first(),
        _ => None,
    }
}

fn coordinates(point: &Point) -> Option<Rows> {
    if point.is_empty() || point.values().any(|e| !e.free_symbols().is_empty()) {
        return None;
    }
    Some(
        point
            .iter()
            .map(|(x, v)| vec![E::Symbol(x.clone()), v.clone()])
            .collect(),
    )
}

fn substitute(expr: &E, point: &Point) -> Option<E> {
    let sub = |e| substitute(e, point);
    Some(match expr {
        E::Symbol(x) => point.get(x)?.clone(),
        E::Int(_) | E::Rat(_) | E::Const(_) => expr.clone(),
        E::Pow(b, p) => E::pow(sub(b.as_ref())?, sub(p.as_ref())?),
        E::Add(ts) => E::add(ts.iter().map(sub).collect::<Option<_>>()?),
        E::Mul(ts) => E::mul(ts.iter().map(sub).collect::<Option<_>>()?),
        E::Func(f, ts) => E::func(*f, ts.iter().map(sub).collect::<Option<_>>()?),
        _ => return None,
    })
}

fn checks(items: &[E], point: &Point) -> Option<Rows> {
    let mut rows = Vec::new();
    for item in items {
        let E::Rel(op, l, r) = item else { return None };
        let (a, b) = (substitute(l, point)?, substitute(r, point)?);
        let (u, v) = (canon(&a).ok()?, canon(&b).ok()?);
        if *op == RelOp::Eq {
            let mut row = Vec::new();
            if point.len() > 2 && **l != a {
                row.push(*l.clone());
            }
            row.extend([a, b]);
            if u == v && !row.contains(&u) {
                row.push(u);
            }
            rows.push(row);
        } else {
            if a != u || b != v {
                rows.push(vec![E::rel(*op, a, b)]);
            }
            rows.push(vec![E::rel(*op, u, v)]);
        }
    }
    Some(rows)
}

// The verifier recomputes the box independently of step.args.
fn range<'a>(x: &SymbolId, values: impl Iterator<Item = &'a E>) -> Option<Rows> {
    let mut ints = values.map(|v| match v {
        E::Int(i) => Some(i),
        _ => None,
    });
    let first = ints.next()??;
    let (lo, hi) = ints.try_fold((first, first), |(lo, hi), i| {
        let i = i?;
        Some((lo.min(i), hi.max(i)))
    })?;
    let x = E::Symbol(x.clone());
    Some(vec![
        vec![E::rel(RelOp::Le, E::Int(lo.clone()), x.clone())],
        vec![E::rel(RelOp::Le, x, E::Int(hi.clone()))],
    ])
}

fn integer_box(items: &[E], answer: &Answer) -> Option<Rows> {
    let [constraint @ E::Rel(..), specs @ ..] = items else {
        return None;
    };
    let mut vars = Vec::new();
    for spec in specs {
        let [E::Symbol(x), set] = call(spec, "set_in")? else {
            return None;
        };
        call(set, "set_Z")?;
        vars.push(x.clone());
    }
    if vars != constraint.free_symbols().into_iter().collect::<Vec<_>>() {
        return None;
    }
    let mut rows = Vec::new();
    match (vars.as_slice(), answer) {
        (
            [x],
            Answer::RootSet {
                roots,
                completeness: Completeness::Complete,
            },
        ) => {
            rows.extend(algebra::root_comparison(constraint)?);
            rows.extend(range(x, roots.iter().map(|r| &r.expr))?);
        }
        (
            [_, _],
            Answer::SolutionTuples {
                vars: names,
                tuples,
                completeness: Completeness::Complete,
            },
        ) if names == &vars && !tuples.is_empty() && tuples.len() <= 8 => {
            for x in names {
                rows.extend(range(x, tuples.iter().filter_map(|point| point.get(x)))?);
            }
            for point in tuples {
                rows.extend(checks(std::slice::from_ref(constraint), point)?);
            }
        }
        _ => return None,
    }
    Some(rows)
}

fn optimum(kind: &str, args: &[E], witness: &E, value: &E) -> Option<Rows> {
    let (point, objective, conditions, result) = match (kind, args, witness) {
        ("opt_min" | "opt_max", [domain, obj], _) => {
            let [E::Symbol(x), _] = call(domain, "set_in")? else {
                return None;
            };
            (
                Point::from([(x.clone(), witness.clone())]),
                obj,
                &[][..],
                value,
            )
        }
        ("opt_min" | "opt_max", [builder], E::System(assignments)) => {
            let [obj, condition @ E::Rel(..)] = call(builder, "set_builder")? else {
                return None;
            };
            let mut point = Point::new();
            for eq in assignments {
                let E::Rel(RelOp::Eq, l, r) = eq else {
                    return None;
                };
                let E::Symbol(x) = l.as_ref() else {
                    return None;
                };
                if point.insert(x.clone(), *r.clone()).is_some() {
                    return None;
                }
            }
            (point, obj, std::slice::from_ref(condition), value)
        }
        ("opt_argmin", [E::System(conditions), obj], _) => {
            let coords = call(value, "tuple_expr")?;
            let vars = obj.free_symbols();
            (vars.len() == coords.len()).then_some(())?;
            let point = vars.into_iter().zip(coords.iter().cloned()).collect();
            (point, obj, conditions.as_slice(), witness)
        }
        _ => return None,
    };
    let mut rows = coordinates(&point)?;
    rows.extend(checks(conditions, &point)?);
    let at = substitute(objective, &point)?;
    if at == *objective || !result.free_symbols().is_empty() {
        return None;
    }
    rows.push(value_row(at, result)?);
    Some(rows)
}

fn value_row(at: E, result: &E) -> Option<Vec<E>> {
    let mut row = vec![at.clone()];
    if let E::Mul(parts) = &at
        && let [num, E::Pow(den, exp)] = parts.as_slice()
        && **exp == E::int(-1)
    {
        let fraction = E::mul(vec![canon(num).ok()?, E::pow(canon(den).ok()?, E::int(-1))]);
        if fraction != at && fraction != *result {
            row.push(fraction);
        }
    }
    row.push(result.clone());
    Some(row)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn argmin_uses_sorted_coordinates_and_separate_objective_value() {
        let (a, b) = (E::sym("u"), E::sym("v"));
        let obj = E::add(vec![
            E::pow(b.clone(), E::int(2)),
            E::pow(a.clone(), E::int(2)),
        ]);
        let conditions = E::system(vec![E::rel(RelOp::Ge, b, E::int(4))]);
        let tuple = E::func_call(SymbolId::new("tuple_expr"), 0, vec![E::int(0), E::int(4)]);
        let rows = optimum("opt_argmin", &[conditions, obj], &E::int(16), &tuple);
        assert_eq!(
            rows.and_then(|rows| rows.last().cloned()),
            Some(vec![
                E::add(vec![
                    E::pow(E::int(4), E::int(2)),
                    E::pow(E::int(0), E::int(2))
                ]),
                E::int(16)
            ])
        );
    }

    #[test]
    fn missing_coordinates_do_not_leave_symbols_in_checks() {
        let point = Point::from([(SymbolId::new("t"), E::int(4))]);
        assert!(checks(&[E::rel(RelOp::Eq, E::sym("t"), E::sym("w"))], &point).is_none());
    }

    #[test]
    fn radical_comparison_uses_common_multiple_and_requires_even_degrees() {
        let constraint = |degree| {
            E::rel(
                RelOp::Lt,
                E::root(E::int(degree), E::sym("t")),
                E::root(E::int(10), E::int(7)),
            )
        };
        let rows = algebra::root_comparison(&constraint(4));
        assert_eq!(
            rows.and_then(|mut rows| rows.pop()),
            Some(vec![E::rel(
                RelOp::Lt,
                E::pow(E::sym("t"), E::int(5)),
                E::pow(E::int(7), E::int(2))
            )])
        );
        assert!(algebra::root_comparison(&constraint(3)).is_none());
    }
}
