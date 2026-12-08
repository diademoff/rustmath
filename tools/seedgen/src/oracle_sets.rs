//! Planted-truth set checkers: inequality solution sets and linear systems.

use std::collections::{BTreeMap, BTreeSet};

use math_core::ast::{Answer, Bound, Endpoint, Expr, SymbolId};

use crate::oracle_check::{MismatchCode, OracleMismatch, mismatch};
use crate::oracle_truth::{VALUE_TOL, eval_in, expect_close};
use crate::truth::{PlantedLinEq, PlantedRoot};

/// Free-variable probe values (non-integer so accidental integer identities do not pass).
const FREE_PROBES: [f64; 2] = [1.37, -2.73];
const MAX_FREE_COMBOS_VARS: usize = 3;

/// `(value, inclusive)` for a finite bound, `None` for an infinite one.
type Side = Option<(f64, bool)>;

fn eps(x: f64) -> f64 {
    1e-9 * (1.0 + x.abs())
}

fn side(bound: &Bound, env: &[(&str, f64)]) -> Result<Side, OracleMismatch> {
    match bound.endpoint() {
        Endpoint::Finite(expr) => Ok(Some((
            eval_in(expr, env, "endpoint")?,
            bound.is_inclusive(),
        ))),
        _ => Ok(None),
    }
}

/// Real solution set as `(lower, upper)` spans; `NoSolution` is empty, `Identity` is all reals.
fn spans(answer: &Answer, env: &[(&str, f64)]) -> Result<Vec<(Side, Side)>, OracleMismatch> {
    match answer {
        Answer::IntervalSet { intervals, .. } => intervals
            .iter()
            .map(|i| Ok((side(i.lower(), env)?, side(i.upper(), env)?)))
            .collect(),
        Answer::NoSolution { .. } => Ok(Vec::new()),
        Answer::Identity(_) => Ok(vec![(None, None)]),
        other => Err(mismatch(
            MismatchCode::TruthShape,
            format!("inequality vs {other:?}"),
        )),
    }
}

fn contains(spans: &[(Side, Side)], x: f64) -> bool {
    let above =
        |lo: Side| lo.is_none_or(|(l, inc)| x > l + eps(l) || ((x - l).abs() <= eps(l) && inc));
    let below =
        |hi: Side| hi.is_none_or(|(h, inc)| x < h - eps(h) || ((x - h).abs() <= eps(h) && inc));
    spans.iter().any(|&(lo, hi)| above(lo) && below(hi))
}

/// Checks probes, planted boundaries and endpoint completeness of an inequality answer.
pub(crate) fn check_inequality(
    probes: &[(f64, bool)],
    boundaries: &[(f64, bool)],
    answer: &Answer,
    env: &[(&str, f64)],
) -> Result<(), OracleMismatch> {
    let set = spans(answer, env)?;
    for &(x, want) in probes {
        if contains(&set, x) != want {
            return Err(mismatch(
                MismatchCode::IntervalProbe,
                format!("{x}: want {want}"),
            ));
        }
    }
    for &(r, want) in boundaries {
        if contains(&set, r) != want {
            return Err(mismatch(
                MismatchCode::IntervalBoundary,
                format!("{r}: want {want}"),
            ));
        }
    }
    let endpoints = set.iter().flat_map(|&(lo, hi)| [lo, hi]).flatten();
    for (e, _) in endpoints {
        if !boundaries.iter().any(|&(r, _)| (r - e).abs() <= eps(r)) {
            return Err(mismatch(MismatchCode::UnplantedEndpoint, format!("{e}")));
        }
    }
    Ok(())
}

/// Checks a root set (or `NoSolution` for an empty plant) against planted roots.
pub(crate) fn check_roots(
    planted: &[PlantedRoot],
    answer: &Answer,
    env: &[(&str, f64)],
) -> Result<(), OracleMismatch> {
    let roots = match answer {
        Answer::RootSet { roots, .. } => roots,
        Answer::NoSolution { .. } if planted.is_empty() => return Ok(()),
        Answer::NoSolution { .. } => {
            return Err(mismatch(
                MismatchCode::RootCount,
                "no_solution vs planted roots",
            ));
        }
        other => {
            return Err(mismatch(
                MismatchCode::TruthShape,
                format!("roots vs {other:?}"),
            ));
        }
    };
    let mut got = Vec::with_capacity(roots.len());
    for root in roots {
        got.push((eval_in(&root.expr, env, "root")?, root.multiplicity));
    }
    got.sort_by(|a, b| a.0.total_cmp(&b.0));
    if got.len() != planted.len() {
        return Err(mismatch(
            MismatchCode::RootCount,
            format!("got {} roots, want {}", got.len(), planted.len()),
        ));
    }
    for ((value, mult), want) in got.iter().zip(planted) {
        expect_close(*value, want.value, VALUE_TOL, "root")?;
        if want.multiplicity.is_some_and(|m| m != *mult) {
            return Err(mismatch(
                MismatchCode::Multiplicity,
                format!(
                    "root {value}: multiplicity {mult}, want {:?}",
                    want.multiplicity
                ),
            ));
        }
    }
    Ok(())
}

fn system_parts(
    answer: &Answer,
) -> Result<(&BTreeMap<SymbolId, Expr>, &[SymbolId]), OracleMismatch> {
    match answer {
        Answer::SystemSolution {
            assignments,
            free_vars,
            ..
        } => Ok((assignments, free_vars)),
        other => Err(mismatch(
            MismatchCode::TruthShape,
            format!("system vs {other:?}"),
        )),
    }
}

/// Checks a nonlinear-system tuple set against planted values.
pub(crate) fn check_solution_tuples(
    planted: &[BTreeMap<&'static str, f64>],
    answer: &Answer,
    env: &[(&str, f64)],
) -> Result<(), OracleMismatch> {
    let Answer::SolutionTuples { tuples, .. } = answer else {
        return Err(mismatch(
            MismatchCode::TruthShape,
            format!("solution tuples vs {answer:?}"),
        ));
    };
    if tuples.len() != planted.len() {
        return Err(mismatch(
            MismatchCode::RootCount,
            format!("{} tuples, want {}", tuples.len(), planted.len()),
        ));
    }
    let mut used = vec![false; planted.len()];
    for tuple in tuples {
        let mut matched = false;
        for (index, want) in planted.iter().enumerate() {
            if used[index] || want.len() != tuple.len() {
                continue;
            }
            let mut same = true;
            for (name, value) in want {
                let Some(expr) = tuple.get(&SymbolId::new(*name)) else {
                    same = false;
                    break;
                };
                let got = eval_in(expr, env, "tuple")?;
                if (got - value).abs() > VALUE_TOL * (1.0 + value.abs()) {
                    same = false;
                    break;
                }
            }
            if same {
                used[index] = true;
                matched = true;
                break;
            }
        }
        if !matched {
            return Err(mismatch(
                MismatchCode::SystemValue,
                format!("unexpected tuple {tuple:?}"),
            ));
        }
    }
    Ok(())
}

/// Checks a unique system solution against planted values.
pub(crate) fn check_system_values(
    values: &BTreeMap<&'static str, f64>,
    answer: &Answer,
    env: &[(&str, f64)],
) -> Result<(), OracleMismatch> {
    let (assignments, free_vars) = system_parts(answer)?;
    if !free_vars.is_empty() {
        return Err(mismatch(
            MismatchCode::FreeVarCount,
            format!("{} free", free_vars.len()),
        ));
    }
    let got: BTreeSet<&str> = assignments.keys().map(SymbolId::as_str).collect();
    let want: BTreeSet<&str> = values.keys().copied().collect();
    if got != want {
        return Err(mismatch(
            MismatchCode::SystemValue,
            format!("vars {got:?} vs {want:?}"),
        ));
    }
    for (sym, expr) in assignments {
        let planted = values.get(sym.as_str()).copied().unwrap_or(f64::NAN);
        let value = eval_in(expr, env, sym.as_str())?;
        expect_close(value, planted, VALUE_TOL, sym.as_str())
            .map_err(|m| mismatch(MismatchCode::SystemValue, m.detail))?;
    }
    Ok(())
}

/// Checks free-variable count and planted-equation residuals of an underdetermined system.
pub(crate) fn check_underdetermined(
    free_count: usize,
    equations: &[PlantedLinEq],
    answer: &Answer,
    env: &[(&str, f64)],
) -> Result<(), OracleMismatch> {
    let (assignments, free_vars) = system_parts(answer)?;
    if free_vars.len() != free_count {
        return Err(mismatch(
            MismatchCode::FreeVarCount,
            format!("{} free, want {free_count}", free_vars.len()),
        ));
    }
    let known = |v: &str| assignments.keys().chain(free_vars).any(|s| s.as_str() == v);
    if let Some((v, _)) = equations
        .iter()
        .flat_map(|eq| &eq.coeffs)
        .find(|(v, _)| !known(v))
    {
        return Err(mismatch(
            MismatchCode::SystemValue,
            format!("unknown {v} unaccounted"),
        ));
    }
    for combo in free_combos(free_vars.len()) {
        let mut local: Vec<(&str, f64)> =
            free_vars.iter().map(SymbolId::as_str).zip(combo).collect();
        local.extend_from_slice(env);
        let mut values = local.clone();
        for (sym, expr) in assignments {
            values.push((sym.as_str(), eval_in(expr, &local, sym.as_str())?));
        }
        for eq in equations {
            check_residual(eq, &values)?;
        }
    }
    Ok(())
}

fn free_combos(n: usize) -> Vec<Vec<f64>> {
    if n > MAX_FREE_COMBOS_VARS {
        return FREE_PROBES.iter().map(|&v| vec![v; n]).collect();
    }
    (0..1usize << n)
        .map(|mask| (0..n).map(|bit| FREE_PROBES[(mask >> bit) & 1]).collect())
        .collect()
}

fn check_residual(eq: &PlantedLinEq, values: &[(&str, f64)]) -> Result<(), OracleMismatch> {
    let mut lhs = 0.0;
    for &(var, coeff) in &eq.coeffs {
        let value = values
            .iter()
            .find(|(k, _)| *k == var)
            .map_or(f64::NAN, |(_, v)| *v);
        lhs += coeff as f64 * value;
    }
    let rhs = eq.rhs as f64;
    if (lhs - rhs).abs() <= VALUE_TOL * (1.0 + rhs.abs()) {
        Ok(())
    } else {
        Err(mismatch(
            MismatchCode::Residual,
            format!("{eq:?}: lhs {lhs}, rhs {rhs}"),
        ))
    }
}
