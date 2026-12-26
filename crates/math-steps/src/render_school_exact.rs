//! Calculations from verified school-problem witnesses.

use math_core::{Answer, Completeness, Expr as E, FuncKind, RelOp, Step, SymbolId, canon};
use std::collections::BTreeMap;

#[path = "render_school_exact_algebra.rs"]
mod algebra;
#[path = "render_school_exact_opt.rs"]
mod opt;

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
        ("opt_extremum_cert", input, evidence, Answer::Expr(value)) if value == &step.after => {
            opt::rows(input, evidence, value)
        }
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
    let (name, args) = crate::render_parameters::call(expr)?;
    (name == expected).then_some(args)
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
        let input = E::func_call(SymbolId::new("opt_argmin"), 0, vec![conditions, obj]);
        let rows = opt::rows(&input, &[E::int(16)], &tuple);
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
