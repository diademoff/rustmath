//! Diophantine equations/systems, finite conditional sums (`sum_cond`),
//! and extended exact real comparisons (`compare_real`) for `v4.3.0`.
#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use crate::ast::{
    Answer, BaseSet, Completeness, Confidence, Domain, Expr, MethodId, Obligation, Opts, RelOp,
    Report, RuleId, Solution, Step, StepKind, SymbolId, Unsupported,
};
use crate::verify::verify;

#[path = "diophantine_v43_bilinear.rs"]
mod bilinear;
#[path = "diophantine_v43_box.rs"]
mod box_solver;
#[path = "diophantine_v43_compare.rs"]
mod compare;
#[path = "diophantine_v43_cubic.rs"]
mod cubic;
#[path = "diophantine_v43_parse.rs"]
mod parse;
#[path = "diophantine_v43_sum.rs"]
mod sum_cond;

use parse::{DiophProblem, IntKind};

/// Attempts to solve extended `compare_real` or `sum_cond` before general dispatch.
pub(crate) fn try_solve_pre(
    input: &Expr,
    opts: &Opts,
) -> Result<Option<(Solution, Report)>, Unsupported> {
    if opts.area_mode() {
        return Ok(None);
    }
    if let Some(res) = compare::try_solve_compare_ext(input)? {
        return Ok(Some(res));
    }
    sum_cond::try_solve_sum_cond(input)
}

/// Attempts to solve a Diophantine equation or system after `sys_v43_trans`.
pub(crate) fn try_solve(
    input: &Expr,
    opts: &Opts,
) -> Result<Option<(Solution, Report)>, Unsupported> {
    if opts.area_mode() {
        return Ok(None);
    }
    let Some(prob) = parse::parse_dioph_problem(input) else {
        return Ok(None);
    };
    let Some(tuples) = solve_dioph_problem(&prob)? else {
        return Ok(None);
    };
    let sol = build_dioph_solution(input, &prob, tuples);
    let report = verify(&sol);
    if report.passed() {
        Ok(Some((sol, report)))
    } else {
        Ok(None)
    }
}

fn solve_dioph_problem(
    prob: &DiophProblem,
) -> Result<Option<Vec<BTreeMap<SymbolId, Expr>>>, Unsupported> {
    if let Some(tuples) = cubic::try_solve_cubic_squeeze(prob)? {
        return Ok(Some(tuples));
    }
    if let Some(tuples) = bilinear::try_solve_bilinear_or_factor(prob)? {
        return Ok(Some(tuples));
    }
    box_solver::try_solve_bounded(prob)
}

fn build_dioph_solution(
    input: &Expr,
    prob: &DiophProblem,
    mut tuples: Vec<BTreeMap<SymbolId, Expr>>,
) -> Solution {
    sort_and_dedup_tuples(&prob.vars, &mut tuples);
    let all_int = prob.vars.iter().all(|v| prob.var_kind(v) != IntKind::Real);
    let base_set = if all_int {
        BaseSet::Integer
    } else {
        BaseSet::Real
    };
    let mut domain = Domain::real();
    domain.base_set = base_set;
    let answer = if tuples.is_empty() {
        Answer::NoSolution { base_set }
    } else {
        Answer::SolutionTuples {
            vars: prob.vars.clone(),
            tuples,
            completeness: Completeness::Complete,
        }
    };
    let (rule, after) = match &answer {
        Answer::NoSolution { .. } => (RuleId::new("dioph_no_solution"), input.clone()),
        Answer::SolutionTuples { tuples, .. } => (
            RuleId::new("dioph_finite_enumeration"),
            format_first_tuple(&prob.vars, &tuples[0]),
        ),
        _ => (RuleId::new("dioph_finite_enumeration"), Expr::int(0)),
    };
    let step = Step {
        rule,
        before: input.clone(),
        after,
        kind: StepKind::Conclusion,
        obligation: Obligation::NonlinearSystemProof,
        confidence: Confidence::Proved,
        args: Vec::new(),
        detail: None,
        substeps: Vec::new(),
    };
    Solution {
        problem: input.clone(),
        method: MethodId::ArithmeticStandard,
        target_vars: prob.vars.clone(),
        steps: vec![step],
        answer,
        alternatives: Vec::new(),
        domain,
        confidence: Confidence::Proved,
        alternative_eligible_count: 1,
    }
}

fn format_first_tuple(vars: &[SymbolId], tuple: &BTreeMap<SymbolId, Expr>) -> Expr {
    let eqs: Vec<Expr> = vars
        .iter()
        .filter_map(|v| {
            tuple
                .get(v)
                .map(|val| Expr::rel(RelOp::Eq, Expr::Symbol(v.clone()), val.clone()))
        })
        .collect();
    if eqs.len() == 1 {
        eqs[0].clone()
    } else {
        Expr::system(eqs)
    }
}

fn sort_and_dedup_tuples(vars: &[SymbolId], tuples: &mut Vec<BTreeMap<SymbolId, Expr>>) {
    tuples.sort_by(|a, b| {
        for v in vars {
            let ka = a.get(v).and_then(parse::const_rat);
            let kb = b.get(v).and_then(parse::const_rat);
            let ord = match (ka, kb) {
                (Some(ra), Some(rb)) => ra.cmp(&rb),
                _ => a.get(v).cmp(&b.get(v)),
            };
            if ord != core::cmp::Ordering::Equal {
                return ord;
            }
        }
        core::cmp::Ordering::Equal
    });
    tuples.dedup();
}
