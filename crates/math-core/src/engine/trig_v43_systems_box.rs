//! Interval box enumeration, guard/pole filtering, and verified solution
//! packaging for multivariable trigonometric systems.

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};

use crate::ast::{
    Answer, BaseSet, Completeness, Confidence, Domain, Expr, MethodId, Obligation, RelOp, Report,
    RuleId, Solution, Step, SymbolId, Unsupported, VerifyFailure,
};
use crate::canon::{canon, canon_expand};
use crate::verify::verify;

use super::super::m3_trig_eq_forms::{flatten_add, split_coefficient};
use super::ext::{TrigOutcome, Tuple, eval_f64, point_satisfies_all, sub_map};

const MAX_BOX_STEPS: i64 = 64;
const MAX_BOX_PAIRS: usize = 256;

#[derive(Clone, Debug, Default)]
pub(super) struct VarBounds {
    pub(super) lower: Option<Expr>,
    pub(super) upper: Option<Expr>,
}

impl VarBounds {
    pub(super) fn is_finite(&self) -> bool {
        self.lower.is_some() && self.upper.is_some()
    }
}

pub(super) fn extract_box_bounds(
    ineqs: &[Expr],
    vars: &[SymbolId],
) -> BTreeMap<SymbolId, VarBounds> {
    let mut map: BTreeMap<SymbolId, VarBounds> = BTreeMap::new();
    for ineq in ineqs {
        for var in vars {
            if let Some((is_lo, expr)) = parse_var_bound(ineq, var) {
                let entry = map.entry(var.clone()).or_default();
                if is_lo {
                    entry.lower = Some(expr);
                } else {
                    entry.upper = Some(expr);
                }
            }
        }
    }
    map
}

fn parse_var_bound(ineq: &Expr, var: &SymbolId) -> Option<(bool, Expr)> {
    let Expr::Rel(op, l, r) = ineq else {
        return None;
    };
    if matches!(l.as_ref(), Expr::Symbol(s) if s == var) && r.free_symbols().is_empty() {
        return match op {
            RelOp::Gt | RelOp::Ge => Some((true, r.as_ref().clone())),
            RelOp::Lt | RelOp::Le => Some((false, r.as_ref().clone())),
            _ => None,
        };
    }
    if matches!(r.as_ref(), Expr::Symbol(s) if s == var) && l.free_symbols().is_empty() {
        return match op {
            RelOp::Lt | RelOp::Le => Some((true, l.as_ref().clone())),
            RelOp::Gt | RelOp::Ge => Some((false, l.as_ref().clone())),
            _ => None,
        };
    }
    None
}

pub(super) fn finalize_solution(
    input: &Expr,
    vars: &[SymbolId],
    ineqs: &[Expr],
    bounds: &BTreeMap<SymbolId, VarBounds>,
    extra_guards: &[Expr],
    outcome: TrigOutcome,
) -> Result<Option<(Solution, Report)>, Unsupported> {
    let (answer, rule) = match outcome {
        TrigOutcome::NoSolution(r) => (
            Answer::NoSolution {
                base_set: BaseSet::Real,
            },
            r,
        ),
        TrigOutcome::Tuples(raw, r) => {
            let all_bounded = !vars.is_empty()
                && vars
                    .iter()
                    .all(|v| bounds.get(v).is_some_and(VarBounds::is_finite));
            let filtered = if all_bounded {
                let Some(pts) = enumerate_box(&raw, vars, bounds, ineqs, extra_guards) else {
                    return Ok(None);
                };
                pts
            } else {
                filter_unbounded(&raw, vars, ineqs, extra_guards)
            };
            if filtered.is_empty() {
                (
                    Answer::NoSolution {
                        base_set: BaseSet::Real,
                    },
                    "trig_sys_no_solution",
                )
            } else {
                let mut sorted = filtered;
                sorted.sort_by(|a, b| {
                    vars.iter()
                        .map(|v| a.get(v))
                        .cmp(vars.iter().map(|v| b.get(v)))
                });
                (
                    Answer::SolutionTuples {
                        vars: vars.to_vec(),
                        tuples: sorted,
                        completeness: Completeness::Complete,
                    },
                    r,
                )
            }
        }
    };
    Ok(verify_with_downgrade(input, vars, answer, rule))
}

fn verify_with_downgrade(
    input: &Expr,
    vars: &[SymbolId],
    answer: Answer,
    rule: &str,
) -> Option<(Solution, Report)> {
    let sol = build_solution(input, vars, answer.clone(), rule, Confidence::Proved);
    let report = verify(&sol);
    if report.passed() {
        return Some((sol, report));
    }
    let only_down = report
        .cross_step_failures
        .iter()
        .all(|f| *f == VerifyFailure::FalseProvedDowngrade)
        && report.step_reports.iter().all(|sr| {
            sr.failure.is_none() || sr.failure == Some(VerifyFailure::FalseProvedDowngrade)
        });
    if only_down {
        let num_sol = build_solution(input, vars, answer, rule, Confidence::Numeric);
        let num_rep = verify(&num_sol);
        if num_rep.passed() {
            return Some((num_sol, num_rep));
        }
    }
    None
}

fn build_solution(
    input: &Expr,
    vars: &[SymbolId],
    answer: Answer,
    rule: &str,
    confidence: Confidence,
) -> Solution {
    let after = match &answer {
        Answer::SolutionTuples { tuples, .. } if !tuples.is_empty() => {
            let eqs = tuples[0]
                .iter()
                .map(|(v, val)| Expr::rel(RelOp::Eq, Expr::Symbol(v.clone()), val.clone()))
                .collect();
            Expr::system(eqs)
        }
        _ => input.clone(),
    };
    let step = Step::conclusion(
        RuleId::new(rule),
        input.clone(),
        after,
        Obligation::NonlinearSystemProof,
        confidence,
        Vec::new(),
    );
    Solution {
        problem: input.clone(),
        method: MethodId::SystemNonlinear,
        target_vars: vars.to_vec(),
        steps: vec![step],
        answer,
        domain: Domain::real(),
        confidence,
        alternatives: Vec::new(),
        alternative_eligible_count: 1,
    }
}

fn filter_unbounded(
    tuples: &[Tuple],
    vars: &[SymbolId],
    ineqs: &[Expr],
    extra_guards: &[Expr],
) -> Vec<Tuple> {
    let mut out = Vec::new();
    for t in tuples {
        let params: BTreeSet<SymbolId> = t.values().flat_map(Expr::free_symbols).collect();
        let zero_map: BTreeMap<SymbolId, Expr> =
            params.into_iter().map(|p| (p, Expr::int(0))).collect();
        let pt: Tuple = vars
            .iter()
            .filter_map(|v| Some((v.clone(), canon(&sub_map(t.get(v)?, &zero_map)).ok()?)))
            .collect();
        if pt.len() == vars.len()
            && point_satisfies_all(&pt, ineqs, extra_guards)
            && !out.contains(t)
        {
            out.push(t.clone());
        }
    }
    out
}

fn enumerate_box(
    tuples: &[Tuple],
    vars: &[SymbolId],
    bounds: &BTreeMap<SymbolId, VarBounds>,
    ineqs: &[Expr],
    extra_guards: &[Expr],
) -> Option<Vec<Tuple>> {
    let mut out = Vec::new();
    for tuple in tuples {
        let params: Vec<SymbolId> = tuple
            .values()
            .flat_map(Expr::free_symbols)
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect();
        match params.len() {
            0 => {
                if point_satisfies_all(tuple, ineqs, extra_guards) && !out.contains(tuple) {
                    out.push(tuple.clone());
                }
            }
            1 => enumerate_box_1d(
                tuple,
                vars,
                &params[0],
                bounds,
                ineqs,
                extra_guards,
                &mut out,
            )?,
            2 if vars.len() == 2 => {
                enumerate_box_2d(tuple, vars, &params, bounds, ineqs, extra_guards, &mut out)?;
            }
            _ => return None,
        }
    }
    Some(out)
}

fn enumerate_box_1d(
    tuple: &Tuple,
    vars: &[SymbolId],
    p: &SymbolId,
    bounds: &BTreeMap<SymbolId, VarBounds>,
    ineqs: &[Expr],
    extra_guards: &[Expr],
    out: &mut Vec<Tuple>,
) -> Option<()> {
    let (mut k_lo, mut k_hi) = (i64::MIN, i64::MAX);
    for v in vars {
        let b = bounds.get(v)?;
        let (lo_f, hi_f) = (eval_f64(b.lower.as_ref()?)?, eval_f64(b.upper.as_ref()?)?);
        let (base_f, slope_f) = affine_1d_f64(tuple.get(v)?, p)?;
        if slope_f.abs() < 1e-12 {
            continue;
        }
        let (a, b_end) = ((lo_f - base_f) / slope_f, (hi_f - base_f) / slope_f);
        k_lo = k_lo.max(a.min(b_end).floor() as i64 - 1);
        k_hi = k_hi.min(a.max(b_end).ceil() as i64 + 1);
    }
    if k_lo > k_hi {
        return Some(());
    }
    if k_hi.saturating_sub(k_lo) > MAX_BOX_STEPS {
        return None;
    }
    for k in k_lo..=k_hi {
        let mut pm = BTreeMap::new();
        pm.insert(p.clone(), Expr::int(k));
        let pt: Tuple = vars
            .iter()
            .filter_map(|v| Some((v.clone(), canon(&sub_map(tuple.get(v)?, &pm)).ok()?)))
            .collect();
        if pt.len() == vars.len()
            && point_satisfies_all(&pt, ineqs, extra_guards)
            && !out.contains(&pt)
        {
            out.push(pt);
        }
    }
    Some(())
}

fn enumerate_box_2d(
    tuple: &Tuple,
    vars: &[SymbolId],
    params: &[SymbolId],
    bounds: &BTreeMap<SymbolId, VarBounds>,
    ineqs: &[Expr],
    extra_guards: &[Expr],
    out: &mut Vec<Tuple>,
) -> Option<()> {
    let (kl, kh, ml, mh) = box_2d_ranges(tuple, vars, params, bounds)?;
    let (pk, pm) = (&params[0], &params[1]);
    for k in kl..=kh {
        for m in ml..=mh {
            let mut sub = BTreeMap::new();
            sub.insert(pk.clone(), Expr::int(k));
            sub.insert(pm.clone(), Expr::int(m));
            let pt: Tuple = vars
                .iter()
                .filter_map(|v| Some((v.clone(), canon(&sub_map(tuple.get(v)?, &sub)).ok()?)))
                .collect();
            if pt.len() == vars.len()
                && point_satisfies_all(&pt, ineqs, extra_guards)
                && !out.contains(&pt)
            {
                out.push(pt);
            }
        }
    }
    Some(())
}

fn box_2d_ranges(
    tuple: &Tuple,
    vars: &[SymbolId],
    params: &[SymbolId],
    bounds: &BTreeMap<SymbolId, VarBounds>,
) -> Option<(i64, i64, i64, i64)> {
    let (x, y) = (&vars[0], &vars[1]);
    let (pk, pm) = (&params[0], &params[1]);
    let (bx, by) = (bounds.get(x)?, bounds.get(y)?);
    let (x_lo, x_hi) = (eval_f64(bx.lower.as_ref()?)?, eval_f64(bx.upper.as_ref()?)?);
    let (y_lo, y_hi) = (eval_f64(by.lower.as_ref()?)?, eval_f64(by.upper.as_ref()?)?);
    let (cx, ax, dx) = affine_2d_f64(tuple.get(x)?, pk, pm)?;
    let (cy, ay, dy) = affine_2d_f64(tuple.get(y)?, pk, pm)?;
    let det = ax * dy - ay * dx;
    if det.abs() < 1e-12 {
        return None;
    }
    let (mut k_min, mut k_max) = (f64::INFINITY, f64::NEG_INFINITY);
    let (mut m_min, mut m_max) = (f64::INFINITY, f64::NEG_INFINITY);
    for xv in [x_lo, x_hi] {
        for yv in [y_lo, y_hi] {
            let (rx, ry) = (xv - cx, yv - cy);
            k_min = k_min.min((rx * dy - ry * dx) / det);
            k_max = k_max.max((rx * dy - ry * dx) / det);
            m_min = m_min.min((ax * ry - ay * rx) / det);
            m_max = m_max.max((ax * ry - ay * rx) / det);
        }
    }
    let (kl, kh) = (k_min.floor() as i64 - 1, k_max.ceil() as i64 + 1);
    let (ml, mh) = (m_min.floor() as i64 - 1, m_max.ceil() as i64 + 1);
    let count = usize::try_from(kh.saturating_sub(kl).saturating_add(1))
        .ok()?
        .checked_mul(usize::try_from(mh.saturating_sub(ml).saturating_add(1)).ok()?)?;
    (count <= MAX_BOX_PAIRS).then_some((kl, kh, ml, mh))
}

fn affine_1d_f64(expr: &Expr, p: &SymbolId) -> Option<(f64, f64)> {
    let expanded = canon_expand(expr).ok()?;
    let (mut base, mut slope) = (0.0, 0.0);
    for term in flatten_add(&expanded) {
        if !term.free_symbols().contains(p) {
            base += eval_f64(&term)?;
        } else {
            let (c, core) = split_coefficient(&term);
            if core == Expr::Symbol(p.clone()) {
                slope += eval_f64(&c.to_expr())?;
            } else {
                let mut m1 = BTreeMap::new();
                m1.insert(p.clone(), Expr::int(1));
                slope += eval_f64(&sub_map(&term, &m1))?;
            }
        }
    }
    Some((base, slope))
}

fn affine_2d_f64(expr: &Expr, pk: &SymbolId, pm: &SymbolId) -> Option<(f64, f64, f64)> {
    let eval_at = |kv: i64, mv: i64| -> Option<f64> {
        let mut m = BTreeMap::new();
        m.insert(pk.clone(), Expr::int(kv));
        m.insert(pm.clone(), Expr::int(mv));
        eval_f64(&sub_map(expr, &m))
    };
    let c = eval_at(0, 0)?;
    Some((c, eval_at(1, 0)? - c, eval_at(0, 1)? - c))
}
