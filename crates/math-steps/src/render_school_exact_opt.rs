//! Substitution rows for a proved optimum or a comparison involving one.
use super::{E, Point, RelOp, Rows, call, canon, checks, coordinates, substitute};
use crate::{render_parameters, render_school_trig::pi_ratio};

pub(super) fn rows(input: &E, evidence: &[E], answer: &E) -> Option<Rows> {
    let (name, args) = render_parameters::call(input)?;
    if !matches!(name, "compare" | "compare_real") {
        return optimum(input, evidence, answer);
    }
    // Comparison evidence starts with the requested extremum, followed by its witness.
    let ([lhs, rhs], [value, rest @ ..], E::Rel(op, l, r)) = (args, evidence, answer) else {
        return None;
    };
    if lhs != l.as_ref() || rhs != r.as_ref() || !value.free_symbols().is_empty() {
        return None;
    }
    let (term, comparison) = match (is_opt(lhs), is_opt(rhs)) {
        (true, false) => (lhs, E::rel(*op, value.clone(), rhs.clone())),
        (false, true) => (rhs, E::rel(*op, lhs.clone(), value.clone())),
        _ => return None,
    };
    let mut rows = optimum(term, rest, value)?;
    rows.push(vec![term.clone(), value.clone()]);
    rows.push(vec![comparison]);
    Some(rows)
}

fn is_opt(expr: &E) -> bool {
    matches!(
        render_parameters::call(expr),
        Some(("opt_min" | "opt_max" | "opt_argmin" | "opt_argmax", _))
    )
}

fn optimum(input: &E, evidence: &[E], answer: &E) -> Option<Rows> {
    let (kind, args) = render_parameters::call(input)?;
    let (domain, objective) = match args {
        [set] if matches!(kind, "opt_min" | "opt_max") => {
            if evidence.is_empty() && call(set, "set_list")?.len() >= 2 {
                return Some(Vec::new());
            }
            let [obj, cond] = call(set, "set_builder")? else {
                return None;
            };
            (cond, obj)
        }
        [dom, obj] if is_opt(input) => (dom, obj),
        _ => return None,
    };
    let [witness] = evidence else { return None };
    let (location, result) = if kind.starts_with("opt_arg") {
        (answer, witness)
    } else {
        (witness, answer)
    };
    let (point, constraints) = point(domain, objective, location)?;
    let mut rows = coordinates(&point)?;
    rows.extend(checks(constraints, &point)?);
    let at = substitute(objective, &point)?;
    if at == *objective || !result.free_symbols().is_empty() {
        return None;
    }
    if at != *result {
        rows.push(value_row(at, result)?);
    }
    Some(rows)
}

fn point<'a>(domain: &'a E, objective: &E, location: &E) -> Option<(Point, &'a [E])> {
    let conditions = match domain {
        E::System(items) => items.as_slice(),
        E::Rel(..) => std::slice::from_ref(domain),
        _ => &[],
    };
    if let E::System(assignments) = location {
        if conditions.is_empty() {
            return None;
        }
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
        return Some((point, conditions));
    }
    let mut vars = objective.free_symbols();
    if let Some(coords) = call(location, "tuple_expr") {
        vars.extend(domain.free_symbols());
        (vars.len() == coords.len() && !conditions.is_empty()).then_some(())?;
        return Some((
            vars.into_iter().zip(coords.iter().cloned()).collect(),
            conditions,
        ));
    }
    let x = vars.pop_first()?;
    if !vars.is_empty() || !domain.free_symbols().contains(&x) || matches!(domain, E::System(_)) {
        return None;
    }
    if let Some([_, set]) = call(domain, "set_in")
        && let Some(diff) = call(set, "set_diff")
    {
        outside_exclusion(diff, location)?;
    }
    Some((Point::from([(x, location.clone())]), &[]))
}

// The generic trigonometric witness does not encode the spacing of the excluded lattice.
fn outside_exclusion(diff: &[E], location: &E) -> Option<()> {
    let [reals, E::Mul(factors)] = diff else {
        return None;
    };
    let [spacing, integers] = factors.as_slice() else {
        return None;
    };
    if call(reals, "set_R")? != [E::int(0)] || call(integers, "set_Z")? != [E::int(0)] {
        return None;
    }
    let (a, b) = pi_ratio(location)?;
    let (c, d) = pi_ratio(spacing)?;
    let denominator = i128::from(b) * i128::from(c);
    (denominator != 0 && (i128::from(a) * i128::from(d)) % denominator != 0).then_some(())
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
