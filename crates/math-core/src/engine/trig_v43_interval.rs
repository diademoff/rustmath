//! 1-variable interval-restricted, side-guarded, and 2-equation trig systems
//! plus trig `set_builder` value projections.
//!
//! Independently verified by `verify::trig_v43_interval_verify` using
//! `SubProofRole::SystemEliminated` witnesses.

#![forbid(unsafe_code)]

#[path = "trig_v43_interval_build.rs"]
mod build;

use std::collections::BTreeSet;

use crate::ast::{
    Answer, BaseSet, Completeness, Confidence, Domain, Expr, Obligation, Opts, RelOp, Report,
    RuleId, Solution, Step, StepDetail, SubProof, SubProofRole, SymbolId, Unsupported,
};
use crate::canon::canon;
use crate::verify::trig_v43_interval_verify::{
    Bounds, const_eq, expand_fams, extract_bound, parse_fams, simplify_const, trig_period_pi,
};
use crate::verify::{domain_check_const, domain_check_substitute, verify};

use build::{
    build_box_root_answer, build_interval_answer, build_periodic_guard_answer, build_root_answer,
    roots_or_empty, sort_const_exprs,
};

/// Attempts to solve 1-variable restricted trig systems or trig `set_builder` expressions.
pub(crate) fn try_solve(
    input: &Expr,
    opts: &Opts,
) -> Result<Option<(Solution, Report)>, Unsupported> {
    if opts.allow_complex() {
        return Ok(None);
    }
    match input {
        Expr::FuncCall {
            name,
            order: 0,
            args,
        } if name.as_str() == "set_builder" && args.len() == 2 => {
            solve_set_builder(input, &args[0], &args[1], opts)
        }
        Expr::System(items) if items.len() >= 2 => solve_system(input, items, opts),
        _ => Ok(None),
    }
}

fn solve_system(
    input: &Expr,
    items: &[Expr],
    opts: &Opts,
) -> Result<Option<(Solution, Report)>, Unsupported> {
    if !items.iter().all(|e| matches!(e, Expr::Rel(..))) {
        return Ok(None);
    }
    let syms: BTreeSet<SymbolId> = items.iter().flat_map(Expr::free_symbols).collect();
    if syms.len() != 1 {
        return Ok(None);
    }
    let Some(var) = syms.into_iter().next() else {
        return Ok(None);
    };
    if opts.target_var().is_some_and(|t| t != &var) {
        return Ok(None);
    }
    let eq_indices: Vec<usize> = items
        .iter()
        .enumerate()
        .filter_map(|(i, e)| {
            let is_eq = matches!(e, Expr::Rel(RelOp::Eq, _, _)) && e.free_symbols().contains(&var);
            is_eq.then_some(i)
        })
        .collect();
    let order: Vec<usize> = if eq_indices.is_empty() {
        (0..items.len())
            .filter(|&i| items[i].free_symbols().contains(&var))
            .collect()
    } else {
        eq_indices
    };
    for pos in order {
        if let Some(res) = try_primary_rel(input, items, pos, &var, opts)? {
            return Ok(Some(res));
        }
    }
    Ok(None)
}

fn try_primary_rel(
    input: &Expr,
    items: &[Expr],
    pos: usize,
    var: &SymbolId,
    opts: &Opts,
) -> Result<Option<(Solution, Report)>, Unsupported> {
    let (mut bnd, mut others): (Bounds, Vec<&Expr>) = ((None, None), Vec::new());
    for (idx, item) in items.iter().enumerate() {
        if idx != pos && !extract_bound(item, var, &mut bnd) {
            others.push(item);
        }
    }
    let has_box = bnd.0.is_some() && bnd.1.is_some();
    let is_ineq = !matches!(items[pos], Expr::Rel(RelOp::Eq, _, _));
    if is_ineq && (!has_box || !others.is_empty()) {
        return Ok(None);
    }
    let Ok((sub_sol, _)) = super::api::solve_with_report(&items[pos], opts) else {
        return Ok(None);
    };
    if sub_sol.domain.base_set != BaseSet::Real {
        return Ok(None);
    }
    let Some((answer, rule, ob)) = dispatch_sub_answer(&sub_sol.answer, &bnd, &others, var) else {
        return Ok(None);
    };
    Ok(finalize(input, var, &sub_sol, answer, rule, ob))
}

fn dispatch_sub_answer(
    sub_ans: &Answer,
    bnd: &Bounds,
    others: &[&Expr],
    var: &SymbolId,
) -> Option<(Answer, &'static str, Obligation)> {
    let has_box = bnd.0.is_some() && bnd.1.is_some();
    let no_box = bnd.0.is_none() && bnd.1.is_none();
    match sub_ans {
        Answer::NoSolution {
            base_set: BaseSet::Real,
        } => Some((
            Answer::NoSolution {
                base_set: BaseSet::Real,
            },
            "trig_eq_no_solution",
            Obligation::NoSolutionProof,
        )),
        Answer::RootSet {
            roots,
            completeness: Completeness::Complete,
        } => build_root_answer(
            roots.iter().map(|r| r.expr.clone()).collect(),
            bnd,
            others,
            var,
        ),
        Answer::PeriodicSet {
            families,
            completeness: Completeness::Complete,
            ..
        } if has_box => build_box_root_answer(families, bnd, others, var),
        Answer::PeriodicSet {
            families,
            completeness: Completeness::Complete,
            ..
        } if no_box && !others.is_empty() => build_periodic_guard_answer(families, others, var),
        Answer::PeriodicIntervalSet { .. } | Answer::IntervalSet { .. }
            if has_box && others.is_empty() =>
        {
            build_interval_answer(sub_ans, bnd.0.as_ref()?, bnd.1.as_ref()?, var)
        }
        _ => None,
    }
}

fn solve_set_builder(
    input: &Expr,
    target: &Expr,
    cond: &Expr,
    opts: &Opts,
) -> Result<Option<(Solution, Report)>, Unsupported> {
    if matches!(
        target,
        Expr::FuncCall { .. } | Expr::Rel(..) | Expr::System(_)
    ) || !matches!(cond, Expr::Rel(..) | Expr::System(_))
    {
        return Ok(None);
    }
    let (t_syms, c_syms) = (target.free_symbols(), cond.free_symbols());
    if t_syms.len() != 1 || t_syms != c_syms {
        return Ok(None);
    }
    let Some(var) = t_syms.into_iter().next() else {
        return Ok(None);
    };
    if opts.target_var().is_some_and(|t| t != &var) {
        return Ok(None);
    }
    let Ok((sub_sol, _)) = super::api::solve_with_report(cond, opts) else {
        return Ok(None);
    };
    let Some(pts) = set_builder_pts(&sub_sol.answer, target, &var) else {
        return Ok(None);
    };
    let mut vals = Vec::new();
    for pt in pts {
        let raw = simplify_const(&domain_check_substitute(target, &var, &pt), 0);
        let val = canon(&raw).unwrap_or(raw);
        if !val.free_symbols().is_empty()
            || domain_check_const::reject_unsatisfiable_const(&val, BaseSet::Real).is_err()
        {
            return Ok(None);
        }
        if !vals.iter().any(|prev| const_eq(prev, &val)) {
            vals.push(val);
        }
    }
    sort_const_exprs(&mut vals);
    let (answer, rule, ob) = roots_or_empty(vals);
    Ok(finalize(input, &var, &sub_sol, answer, rule, ob))
}

fn set_builder_pts(sub_ans: &Answer, target: &Expr, var: &SymbolId) -> Option<Vec<Expr>> {
    match sub_ans {
        Answer::NoSolution {
            base_set: BaseSet::Real,
        } => Some(Vec::new()),
        Answer::RootSet {
            roots,
            completeness: Completeness::Complete,
        } => Some(roots.iter().map(|r| r.expr.clone()).collect()),
        Answer::PeriodicSet {
            families,
            completeness: Completeness::Complete,
            ..
        } => {
            let mut lcm = trig_period_pi(target, var)?;
            let src = parse_fams(families, var, false, &mut lcm)?;
            expand_fams(&src, &lcm, false)
        }
        _ => None,
    }
}

fn finalize(
    input: &Expr,
    var: &SymbolId,
    sub_sol: &Solution,
    answer: Answer,
    rule: &'static str,
    obligation: Obligation,
) -> Option<(Solution, Report)> {
    let sub = SubProof {
        role: SubProofRole::SystemEliminated,
        problem: sub_sol.problem.clone(),
        method: sub_sol.method,
        target_vars: vec![var.clone()],
        domain: sub_sol.domain.clone(),
        steps: sub_sol.steps.clone(),
        answer: sub_sol.answer.clone(),
        confidence: sub_sol.confidence,
    };
    let build = |conf: Confidence| {
        let step = Step::conclusion(
            RuleId::new(rule),
            input.clone(),
            input.clone(),
            obligation.clone(),
            conf,
            Vec::new(),
        )
        .with_detail(StepDetail::SubProof(Box::new(sub.clone())));
        Solution {
            problem: input.clone(),
            method: sub_sol.method,
            target_vars: vec![var.clone()],
            steps: vec![step],
            answer: answer.clone(),
            alternatives: Vec::new(),
            domain: Domain::real(),
            confidence: conf,
            alternative_eligible_count: 1,
        }
    };
    let first = build(sub_sol.confidence);
    let report = verify(&first);
    if report.passed() {
        return Some((first, report));
    }
    if sub_sol.confidence == Confidence::Proved {
        let fallback = build(Confidence::Numeric);
        let fallback_report = verify(&fallback);
        if fallback_report.passed() {
            return Some((fallback, fallback_report));
        }
    }
    None
}
