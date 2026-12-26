//! Parametric quadratic, polynomial, rational, and 1D quantifier/cardinality
//! solver (`v4.3.0`).
//!
//! Covers:
//! - Part A: 1D quantifiers (`forall_rel`, `exists_rel`, `exists_uniq_rel`,
//!   `nexists_rel`), cardinality (`card_set`), set/range inclusion (`set_subset`,
//!   `implies_rel`), substitution-to-quadratic, 2-variable quadratic QE, and
//!   quadratic root-location systems solved for one parameter `a`/`m`/`p`.
//! - Part B: Factored polynomial, split-quadratic, and rational parametric
//!   equations and inequalities solved for `x` via exact critical-point cell
//!   decomposition into `Answer::Conditional`.
#![forbid(unsafe_code)]

#[path = "param_v43_quad_alg.rs"]
mod alg;
#[path = "param_v43_quad_alg_chart.rs"]
mod alg_chart;
#[path = "param_v43_quad_alg_set.rs"]
mod alg_set;
#[path = "param_v43_quad_cases.rs"]
mod cases;
#[path = "param_v43_quad_cases_build.rs"]
mod cases_build;
#[path = "param_v43_quad_cases_dom.rs"]
mod cases_dom;
#[path = "param_v43_quad_cases_extract.rs"]
mod cases_extract;
#[path = "param_v43_quad_cases_multi.rs"]
mod cases_multi;
#[path = "param_v43_quad_eval.rs"]
mod eval;
#[path = "param_v43_quad_eval_crit.rs"]
mod eval_crit;
#[path = "param_v43_quad_eval_extra.rs"]
mod eval_extra;
#[path = "param_v43_quad_eval_range.rs"]
mod eval_range;
#[path = "param_v43_quad_ir.rs"]
mod ir;
#[path = "param_v43_quad_parse.rs"]
mod parse;
#[path = "param_v43_quad_parse_2var.rs"]
mod parse_2var;
#[path = "param_v43_quad_parse_body.rs"]
mod parse_body;
#[path = "param_v43_quad_parse_dom.rs"]
mod parse_dom;
#[path = "param_v43_quad_parse_sets.rs"]
mod parse_sets;
#[path = "param_v43_quad_subst.rs"]
mod subst;
#[path = "param_v43_quad_subst_qe.rs"]
mod subst_qe;
#[path = "param_v43_quad_subst_trans.rs"]
mod subst_trans;
#[path = "param_v43_quad_subst_trig.rs"]
mod subst_trig;

use crate::ast::{
    Answer, BaseSet, Completeness, Confidence, Domain, Endpoint, Expr, Interval, MethodId,
    Obligation, Opts, Report, Root, RuleId, Solution, Step, SymbolId, Unsupported,
};
use crate::verify::verify;

/// Attempts to solve a Part A parametric quantifier/cardinality/set query or a
/// Part B factored/rational parametric equation/inequality.
#[allow(dead_code)]
pub(crate) fn try_solve(
    input: &Expr,
    opts: &Opts,
) -> Result<Option<(Solution, Report)>, Unsupported> {
    if let Some(res) = try_solve_quantifier(input, opts)? {
        return Ok(Some(res));
    }
    try_solve_parametric(input, opts)
}

/// Attempts Part A: solves a 1-parameter quantifier/cardinality/inclusion query for its parameter.
pub(crate) fn try_solve_quantifier(
    input: &Expr,
    opts: &Opts,
) -> Result<Option<(Solution, Report)>, Unsupported> {
    if opts_block(opts) || !parse::is_part_a_candidate(input) {
        return Ok(None);
    }
    let Some(task) = parse::parse_query_task(input, opts.target_var()) else {
        return Ok(None);
    };
    let Some(intervals) = eval::solve_query_task(&task) else {
        return Ok(None);
    };
    Ok(finalize_part_a(input, &task.param, intervals))
}

/// Attempts Part B: solves a factored polynomial or rational parametric relation for `x`.
pub(crate) fn try_solve_parametric(
    input: &Expr,
    opts: &Opts,
) -> Result<Option<(Solution, Report)>, Unsupported> {
    if opts_block(opts) || parse::is_part_a_candidate(input) {
        return Ok(None);
    }
    Ok(cases::try_solve_parametric(input, opts))
}

fn opts_block(opts: &Opts) -> bool {
    opts.deriv_order().is_some()
        || opts.area_mode()
        || opts.analysis_mode().is_some()
        || opts.method().is_some()
        || opts.allow_complex()
}

fn finalize_part_a(
    input: &Expr,
    param: &SymbolId,
    intervals: Vec<Interval>,
) -> Option<(Solution, Report)> {
    let (answer, obligation) = build_part_a_answer(param, intervals);
    let step = Step::conclusion(
        RuleId::new("param_v43_quad_solve"),
        input.clone(),
        input.clone(),
        obligation,
        Confidence::Proved,
        Vec::new(),
    );
    let solution = Solution {
        problem: input.clone(),
        method: MethodId::InequalityParametric,
        target_vars: vec![param.clone()],
        steps: vec![step],
        answer,
        alternatives: Vec::new(),
        domain: Domain::real(),
        confidence: Confidence::Proved,
        alternative_eligible_count: 0,
    };
    let report = verify(&solution);
    report.passed().then_some((solution, report))
}

fn build_part_a_answer(param: &SymbolId, intervals: Vec<Interval>) -> (Answer, Obligation) {
    if intervals.is_empty() {
        return (
            Answer::NoSolution {
                base_set: BaseSet::Real,
            },
            Obligation::NoSolutionProof,
        );
    }
    let all_points = intervals.iter().all(is_point_interval);
    if all_points {
        let roots = intervals
            .into_iter()
            .filter_map(|iv| match iv.lower().endpoint() {
                Endpoint::Finite(e) => Some(Root {
                    expr: e.clone(),
                    multiplicity: 1,
                }),
                _ => None,
            })
            .collect();
        return (
            Answer::RootSet {
                roots,
                completeness: Completeness::Complete,
            },
            Obligation::DomainFilter {
                discarded: Vec::new(),
            },
        );
    }
    (
        Answer::IntervalSet {
            var: param.clone(),
            intervals,
        },
        Obligation::IntervalSignProof,
    )
}

fn is_point_interval(iv: &Interval) -> bool {
    iv.lower().is_inclusive()
        && iv.upper().is_inclusive()
        && matches!(
            (iv.lower().endpoint(), iv.upper().endpoint()),
            (Endpoint::Finite(l), Endpoint::Finite(r)) if l == r
        )
}
