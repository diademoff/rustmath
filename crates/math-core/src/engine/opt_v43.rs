//! Optimization and extrema solver entry point for v4.3.0.
//!
//! Handles 1-variable interval/global extrema, piecewise-`abs`, trigonometric,
//! transcendental, discrete-`N`, root-set, multivariable, constrained elimination,
//! `compare_real` with embedded extrema, and `min`/`max` inequalities.
//! Every produced `Solution` is independently verified via `crate::verify::verify`.

#![forbid(unsafe_code)]

#[path = "opt_v43_elim.rs"]
mod elim;
#[path = "opt_v43_eval_where.rs"]
mod eval_where;
#[path = "opt_v43_helpers.rs"]
mod helpers;
#[path = "opt_v43_multivar.rs"]
mod multivar;
#[path = "opt_v43_multivar_ext.rs"]
mod multivar_ext;
#[path = "opt_v43_multivar_rad.rs"]
mod multivar_rad;
#[path = "opt_v43_parse.rs"]
mod parse;
#[path = "opt_v43_parse_mv.rs"]
mod parse_mv;
#[path = "opt_v43_trans.rs"]
mod trans;
#[path = "opt_v43_trans_ext.rs"]
mod trans_ext;
#[path = "opt_v43_trig.rs"]
mod trig;
#[path = "opt_v43_trig_roots.rs"]
mod trig_roots;
#[path = "opt_v43_univar.rs"]
mod univar;

use core::cmp::Ordering;

use crate::ast::{
    Answer, BaseSet, Completeness, Confidence, Domain, Expr, MethodId, Obligation, Opts, RelOp,
    Report, Root, RuleId, Solution, Step, StepDetail, SubProof, SubProofRole, SymbolId,
    Unsupported,
};
use crate::verify::{domain_check_const, trig_v43_interval_verify, verify};

use helpers::{UnivarSolve, collect_opt_domain, eval_clean};
use parse::{is_opt_expr, parse_minmax_rel, parse_set_list_opt, parse_univar_opt};
use parse_mv::parse_multivar_opt;

/// Attempts to solve any supported optimization or extrema problem over `R`.
pub(crate) fn try_solve(
    input: &Expr,
    opts: &Opts,
) -> Result<Option<(Solution, Report)>, Unsupported> {
    if opts.allow_complex()
        || opts.deriv_order().is_some()
        || opts.area_mode()
        || opts.analysis_mode().is_some()
        || opts.method().is_some()
        || !is_opt_expr(input)
    {
        return Ok(None);
    }
    if let Some(res) = solve_minmax_ineq(input, opts)? {
        return Ok(Some(res));
    }
    if let Some(res) = solve_compare_with_opt(input, opts)? {
        return Ok(Some(res));
    }
    if let Some(opt) = parse_univar_opt(input)
        && opt.kind.is_arg()
        && let Some(solved) = univar::solve_univar(&opt)
    {
        return Ok(finalize_univar_arg(input, &opt.var, solved));
    }
    if let Some((claimed, args, sub)) = solve_expr_inner(input, opts)? {
        return Ok(finalize_expr(input, claimed, args, sub));
    }
    Ok(None)
}

fn solve_minmax_ineq(input: &Expr, opts: &Opts) -> Result<Option<(Solution, Report)>, Unsupported> {
    let Some(reduced) = build_minmax_reduced(input) else {
        return Ok(None);
    };
    let Ok((sub_sol, _)) = super::api::solve_with_report(&reduced, opts) else {
        return Ok(None);
    };
    if sub_sol.confidence != Confidence::Proved || sub_sol.domain.base_set != BaseSet::Real {
        return Ok(None);
    }
    let ob = match &sub_sol.answer {
        Answer::IntervalSet { .. } => Obligation::IntervalSignProof,
        Answer::NoSolution { .. } => Obligation::NoSolutionProof,
        Answer::Identity(_) => Obligation::IdentityProof,
        _ => return Ok(None),
    };
    let sub = SubProof {
        role: SubProofRole::SystemEliminated,
        problem: reduced,
        method: sub_sol.method,
        target_vars: sub_sol.target_vars.clone(),
        domain: sub_sol.domain.clone(),
        steps: sub_sol.steps,
        answer: sub_sol.answer.clone(),
        confidence: Confidence::Proved,
    };
    let mut domain = Domain::real();
    collect_opt_domain(input, &mut domain);
    let step = Step::conclusion(
        RuleId::new("opt_minmax_ineq_reduce"),
        input.clone(),
        input.clone(),
        ob,
        Confidence::Proved,
        Vec::new(),
    )
    .with_detail(StepDetail::SubProof(Box::new(sub)));
    let sol = Solution {
        problem: input.clone(),
        method: MethodId::InequalitySystem,
        target_vars: sub_sol.target_vars,
        steps: vec![step],
        answer: sub_sol.answer,
        alternatives: Vec::new(),
        domain,
        confidence: Confidence::Proved,
        alternative_eligible_count: 0,
    };
    let report = verify(&sol);
    Ok(report.passed().then_some((sol, report)))
}

fn build_minmax_reduced(input: &Expr) -> Option<Expr> {
    let (is_min, op, items, rhs) = parse_minmax_rel(input)?;
    if matches!(op, RelOp::Eq | RelOp::Neq) {
        return None;
    }
    let rels: Vec<Expr> = items
        .iter()
        .map(|it| Expr::rel(op, it.clone(), rhs.clone()))
        .collect();
    let is_and = matches!(
        (is_min, op),
        (true, RelOp::Gt | RelOp::Ge) | (false, RelOp::Lt | RelOp::Le)
    );
    Some(if is_and {
        Expr::system(rels)
    } else {
        Expr::func_call(SymbolId::new("union_ineq"), 0, rels)
    })
}

fn solve_compare_with_opt(
    input: &Expr,
    opts: &Opts,
) -> Result<Option<(Solution, Report)>, Unsupported> {
    let Expr::FuncCall {
        name,
        order: 0,
        args,
    } = input
    else {
        return Ok(None);
    };
    if !matches!(name.as_str(), "compare" | "compare_real") || args.len() != 2 {
        return Ok(None);
    }
    let (lhs_is_opt, opt_side, other_side) = if is_opt_expr(&args[1]) && !is_opt_expr(&args[0]) {
        (false, &args[1], &args[0])
    } else if is_opt_expr(&args[0]) && !is_opt_expr(&args[1]) {
        (true, &args[0], &args[1])
    } else {
        return Ok(None);
    };
    let Some((opt_val, opt_args, opt_sub)) = solve_expr_inner(opt_side, opts)? else {
        return Ok(None);
    };
    let (l_cmp, r_cmp) = if lhs_is_opt {
        (&opt_val, other_side)
    } else {
        (other_side, &opt_val)
    };
    let Some(ord) = trig_v43_interval_verify::cmp_const_real(l_cmp, r_cmp) else {
        return Ok(None);
    };
    let op = match ord {
        Ordering::Less => RelOp::Lt,
        Ordering::Equal => RelOp::Eq,
        Ordering::Greater => RelOp::Gt,
    };
    let after = Expr::rel(op, args[0].clone(), args[1].clone());
    let mut step_args = Vec::with_capacity(1 + opt_args.len());
    step_args.push(opt_val);
    step_args.extend(opt_args);
    Ok(finalize_expr(input, after, step_args, opt_sub))
}

pub(super) type ExprOptOut = (Expr, Vec<Expr>, Option<SubProof>);

/// Solves any expression-valued optimization subproblem, returning `(claimed, step_args, subproof)`.
pub(super) fn solve_expr_inner(
    problem: &Expr,
    opts: &Opts,
) -> Result<Option<ExprOptOut>, Unsupported> {
    if let Expr::FuncCall {
        name,
        order: 0,
        args,
    } = problem
    {
        if (name.as_str() == "tuple_expr"
            || (name.as_str() == "eval_where" && args.len() == 2 && is_opt_expr(&args[1])))
            && args.len() >= 2
        {
            return solve_tuple_opt(args, opts);
        }
        if name.as_str() == "eval_where" && args.len() == 2 {
            return Ok(
                eval_where::solve_eval_where_opt(&args[0], &args[1]).map(|(v, a)| (v, a, None))
            );
        }
    }
    if let Some((val, sub)) = trig_roots::solve_root_set_opt(problem, opts)? {
        return Ok(Some((val, Vec::new(), Some(sub))));
    }
    if let Some((kind, items)) = parse_set_list_opt(problem) {
        return Ok(solve_set_list_const(kind, &items).map(|v| (v, Vec::new(), None)));
    }
    if let Some(opt) = parse_univar_opt(problem) {
        return Ok(solve_univar_as_expr(&opt));
    }
    if let Some(mv) = parse_multivar_opt(problem) {
        return Ok(multivar::solve_multivar(&mv)
            .or_else(|| elim::solve_multivar_elim(&mv))
            .map(|(v, a)| (v, a, None)));
    }
    Ok(None)
}

fn solve_tuple_opt(items: &[Expr], opts: &Opts) -> Result<Option<ExprOptOut>, Unsupported> {
    let mut vals = Vec::with_capacity(items.len());
    let mut witnesses = Vec::with_capacity(items.len());
    for item in items {
        let Some((v, a, sub)) = solve_expr_inner(item, opts)? else {
            return Ok(None);
        };
        if sub.is_some() || a.len() != 1 {
            return Ok(None);
        }
        vals.push(v);
        witnesses.push(a.into_iter().next().unwrap_or_else(|| Expr::int(0)));
    }
    let tup = Expr::func_call(SymbolId::new("tuple_expr"), 0, vals);
    Ok(Some((tup, witnesses, None)))
}

fn solve_set_list_const(kind: parse::OptKind, items: &[Expr]) -> Option<Expr> {
    for e in items {
        if !e.free_symbols().is_empty()
            || domain_check_const::reject_unsatisfiable_const(e, BaseSet::Real).is_err()
        {
            return None;
        }
    }
    let mut best = &items[0];
    for item in &items[1..] {
        let ord = trig_v43_interval_verify::cmp_const_real(item, best)?;
        if (kind.is_min() && ord == Ordering::Less) || (!kind.is_min() && ord == Ordering::Greater)
        {
            best = item;
        }
    }
    Some(eval_clean(best))
}

fn solve_univar_as_expr(opt: &parse::UnivarOpt) -> Option<(Expr, Vec<Expr>, Option<SubProof>)> {
    let solved = univar::solve_univar(opt)?;
    if opt.kind.is_arg() {
        if solved.periodic.is_some() || solved.pts.len() != 1 {
            return None;
        }
        Some((solved.pts[0].clone(), vec![solved.val], None))
    } else {
        let w = solved.pts.first()?.clone();
        Some((solved.val, vec![w], None))
    }
}

fn finalize_univar_arg(
    input: &Expr,
    var: &SymbolId,
    solved: UnivarSolve,
) -> Option<(Solution, Report)> {
    if let Some(fams) = solved.periodic {
        return finalize_periodic(input, var, fams, solved.val);
    }
    if solved.pts.len() == 1 {
        return finalize_expr(input, solved.pts[0].clone(), vec![solved.val], None);
    }
    finalize_rootset(input, var, solved.pts, solved.val)
}

fn finalize_expr(
    input: &Expr,
    claimed: Expr,
    step_args: Vec<Expr>,
    sub: Option<SubProof>,
) -> Option<(Solution, Report)> {
    let mut domain = Domain::real();
    collect_opt_domain(input, &mut domain);
    collect_opt_domain(&claimed, &mut domain);
    let mut step = Step::transform(
        RuleId::new("opt_extremum_cert"),
        input.clone(),
        claimed.clone(),
        Obligation::ExprIdentity,
        Confidence::Proved,
        step_args,
    );
    if let Some(proof) = sub {
        step = step.with_detail(StepDetail::SubProof(Box::new(proof)));
    }
    let sol = Solution {
        problem: input.clone(),
        method: MethodId::FunctionAnalyze,
        target_vars: Vec::new(),
        steps: vec![step],
        answer: Answer::Expr(claimed),
        alternatives: Vec::new(),
        domain,
        confidence: Confidence::Proved,
        alternative_eligible_count: 0,
    };
    let report = verify(&sol);
    report.passed().then_some((sol, report))
}

fn finalize_periodic(
    input: &Expr,
    var: &SymbolId,
    families: Vec<crate::ast::PeriodicFamily>,
    opt_val: Expr,
) -> Option<(Solution, Report)> {
    let mut domain = Domain::real();
    collect_opt_domain(input, &mut domain);
    let step = Step::conclusion(
        RuleId::new("opt_trig_periodic_argmin"),
        input.clone(),
        input.clone(),
        Obligation::TrigEquationProof,
        Confidence::Proved,
        vec![opt_val],
    );
    let sol = Solution {
        problem: input.clone(),
        method: MethodId::TrigEquation,
        target_vars: vec![var.clone()],
        steps: vec![step],
        answer: Answer::PeriodicSet {
            var: var.clone(),
            families,
            completeness: Completeness::Complete,
        },
        alternatives: Vec::new(),
        domain,
        confidence: Confidence::Proved,
        alternative_eligible_count: 0,
    };
    let report = verify(&sol);
    report.passed().then_some((sol, report))
}

fn finalize_rootset(
    input: &Expr,
    var: &SymbolId,
    pts: Vec<Expr>,
    opt_val: Expr,
) -> Option<(Solution, Report)> {
    if pts.is_empty() {
        return None;
    }
    let mut domain = Domain::real();
    collect_opt_domain(input, &mut domain);
    let step = Step::conclusion(
        RuleId::new("opt_univar_argmin_set"),
        input.clone(),
        input.clone(),
        Obligation::DomainFilter {
            discarded: Vec::new(),
        },
        Confidence::Proved,
        vec![opt_val],
    );
    let roots = pts
        .into_iter()
        .map(|expr| Root {
            expr,
            multiplicity: 1,
        })
        .collect();
    let sol = Solution {
        problem: input.clone(),
        method: MethodId::FunctionAnalyze,
        target_vars: vec![var.clone()],
        steps: vec![step],
        answer: Answer::RootSet {
            roots,
            completeness: Completeness::Complete,
        },
        alternatives: Vec::new(),
        domain,
        confidence: Confidence::Proved,
        alternative_eligible_count: 0,
    };
    let report = verify(&sol);
    report.passed().then_some((sol, report))
}
