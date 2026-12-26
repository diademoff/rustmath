//! Independent TCB verifier for Part A parametric radical & absolute-value
//! case splits (`Answer::Conditional`), individual branches, and odd-root equalities.
#![forbid(unsafe_code)]

use crate::ast::{
    Answer, Completeness, Confidence, Expr, FuncKind, Obligation, RelOp, Step, SymbolId,
    VerifyFailure,
};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;

use super::crit::extract_rel_critical;
use super::eval_x::eval_rel_atom;
use super::ir::{RadNum, RealSet, SplitTask};
use super::num::cell_samples_rat;
use super::parse::{has_forbidden_ops, math_free_symbols};
use super::query::eval_var_dom;
use super::split_eval::{
    collect_guard_points, condition_holds_at, eval_answer_at, extract_branch_param_region,
    parse_concrete_task, parse_split_task,
};

use super::super::eval::eval_diff_is_zero;
use super::super::interval_roots::sorted_critical;
use super::super::obligations::VerificationContext;
use super::super::param_partition::check_partition_ctx;

/// Independently verifies `Obligation::ParametricCaseSplit` for Part A radical/abs splits.
pub(super) fn verify_part_a_case_split(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Result<Confidence, VerifyFailure> {
    if !matches!(step.obligation, Obligation::ParametricCaseSplit) {
        return Err(VerifyFailure::ParametricPartitionIncomplete);
    }
    if let Some(fail) = check_partition_ctx(ctx) {
        return Err(fail);
    }
    let Some(Answer::Conditional { branches }) = ctx.answer else {
        return Err(VerifyFailure::ParametricPartitionIncomplete);
    };
    let var = ctx
        .target_var
        .ok_or(VerifyFailure::ParametricPartitionIncomplete)?;
    let task = parse_split_task(ctx.original_problem, var)
        .ok_or(VerifyFailure::ParametricPartitionIncomplete)?;
    let mut pts = extract_rel_critical(&task.rel, &task.param_dom, &task.x_dom)
        .ok_or(VerifyFailure::ParametricPartitionIncomplete)?;
    pts.extend(
        collect_guard_points(branches, &task.param)
            .ok_or(VerifyFailure::ParametricPartitionIncomplete)?,
    );
    let grid = sorted_critical(pts).ok_or(VerifyFailure::ParametricPartitionIncomplete)?;
    if grid.len() > 64 {
        return Err(VerifyFailure::BudgetExceeded("param_rad_abs_split_grid"));
    }
    let pdom = eval_var_dom(&task.param_dom, &QuadSurd::from_rat(&Rat::zero()))
        .ok_or(VerifyFailure::ParametricPartitionIncomplete)?;
    verify_split_grid(&task, &pdom, branches, &grid)?;
    Ok(Confidence::Proved)
}

fn verify_split_grid(
    task: &SplitTask,
    pdom: &RealSet,
    branches: &[crate::ast::ConditionalBranch],
    grid: &[QuadSurd],
) -> Result<(), VerifyFailure> {
    let samples = cell_samples_rat(grid).ok_or(VerifyFailure::ParametricPartitionIncomplete)?;
    for pt in grid {
        verify_split_point(task, pdom, branches, pt)?;
    }
    for s in &samples {
        verify_split_point(task, pdom, branches, &QuadSurd::from_rat(s))?;
    }
    Ok(())
}

fn verify_split_point(
    task: &SplitTask,
    pdom: &RealSet,
    branches: &[crate::ast::ConditionalBranch],
    p_val: &QuadSurd,
) -> Result<(), VerifyFailure> {
    let in_dom = pdom
        .contains(&RadNum::from_surd(p_val.clone()))
        .ok_or(VerifyFailure::ParametricPartitionIncomplete)?;
    if !in_dom {
        return Ok(());
    }
    let mut active: Option<(usize, &crate::ast::ConditionalBranch)> = None;
    for (idx, b) in branches.iter().enumerate() {
        let holds = condition_holds_at(&b.condition, &task.param, p_val)
            .ok_or(VerifyFailure::ParametricBranchInvalid { branch_index: idx })?;
        if holds {
            if active.is_some() {
                return Err(VerifyFailure::ParametricPartitionIncomplete);
            }
            active = Some((idx, b));
        }
    }
    let (idx, branch) = active.ok_or(VerifyFailure::ParametricPartitionIncomplete)?;
    let expected = eval_task_set(task, p_val)
        .ok_or(VerifyFailure::ParametricBranchInvalid { branch_index: idx })?;
    let claimed = eval_answer_at(&branch.answer, &task.var, Some(&task.param), p_val)
        .ok_or(VerifyFailure::ParametricBranchInvalid { branch_index: idx })?;
    if claimed.equals(&expected) != Some(true) {
        return Err(VerifyFailure::ParametricBranchInvalid { branch_index: idx });
    }
    Ok(())
}

/// Independently verifies one Part A branch step (`param_rad_abs_branch`).
pub(super) fn verify_part_a_branch_step(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Result<Confidence, VerifyFailure> {
    if !matches!(
        step.obligation,
        Obligation::NoSolutionProof
            | Obligation::RootIsolation { .. }
            | Obligation::IntervalSignProof
    ) {
        return Err(VerifyFailure::InvalidConclusion);
    }
    verify_part_a_branch_answer(ctx)?;
    Ok(Confidence::Proved)
}

/// Independently verifies a Part A branch answer (concrete 1-var OR parametric 2-var).
pub(super) fn verify_part_a_branch_answer(
    ctx: &VerificationContext<'_>,
) -> Result<(), VerifyFailure> {
    let answer = ctx.answer.ok_or(VerifyFailure::NonZeroResidual)?;
    let fail = match answer {
        Answer::NoSolution { .. } => VerifyFailure::NoSolutionUnproved,
        Answer::IntervalSet { .. } => VerifyFailure::IntervalSignMismatch,
        _ => VerifyFailure::NonZeroResidual,
    };
    let var = ctx.target_var.ok_or(fail.clone())?;
    if has_forbidden_ops(ctx.original_problem) {
        return Err(fail);
    }
    let syms = math_free_symbols(ctx.original_problem);
    if syms.len() <= 1 {
        return verify_concrete_branch(ctx.original_problem, var, answer, &fail);
    }
    if syms.len() != 2 || !syms.contains(var) {
        return Err(fail);
    }
    let task = parse_split_task(ctx.original_problem, var).ok_or(fail.clone())?;
    verify_parametric_branch(ctx, &task, answer, &fail)
}

fn verify_concrete_branch(
    problem: &Expr,
    var: &SymbolId,
    answer: &Answer,
    fail: &VerifyFailure,
) -> Result<(), VerifyFailure> {
    let dummy = SymbolId::new("__v_const_param__");
    let task = parse_concrete_task(problem, var, &dummy).ok_or(fail.clone())?;
    let zero = QuadSurd::from_rat(&Rat::zero());
    let expected = eval_task_set(&task, &zero).ok_or(fail.clone())?;
    let claimed = eval_answer_at(answer, var, None, &zero).ok_or(fail.clone())?;
    if claimed.equals(&expected) != Some(true) {
        return Err(fail.clone());
    }
    Ok(())
}

fn verify_parametric_branch(
    ctx: &VerificationContext<'_>,
    task: &SplitTask,
    answer: &Answer,
    fail: &VerifyFailure,
) -> Result<(), VerifyFailure> {
    let (dom_reg, mut pts) =
        extract_branch_param_region(ctx.active_domain, &task.param).ok_or(fail.clone())?;
    let pdom =
        eval_var_dom(&task.param_dom, &QuadSurd::from_rat(&Rat::zero())).ok_or(fail.clone())?;
    let region = dom_reg.intersect(&pdom).ok_or(fail.clone())?;
    if region.is_empty() {
        return Err(fail.clone());
    }
    pts.extend(extract_rel_critical(&task.rel, &task.param_dom, &task.x_dom).ok_or(fail.clone())?);
    let grid = sorted_critical(pts).ok_or(fail.clone())?;
    if grid.len() > 64 {
        return Err(VerifyFailure::BudgetExceeded("param_rad_abs_branch_grid"));
    }
    let samples = cell_samples_rat(&grid).ok_or(fail.clone())?;
    for pt in &grid {
        check_branch_pt(task, &region, answer, pt, fail)?;
    }
    for s in &samples {
        check_branch_pt(task, &region, answer, &QuadSurd::from_rat(s), fail)?;
    }
    Ok(())
}

fn check_branch_pt(
    task: &SplitTask,
    region: &RealSet,
    answer: &Answer,
    p_val: &QuadSurd,
    fail: &VerifyFailure,
) -> Result<(), VerifyFailure> {
    if !region
        .contains(&RadNum::from_surd(p_val.clone()))
        .ok_or(fail.clone())?
    {
        return Ok(());
    }
    let expected = eval_task_set(task, p_val).ok_or(fail.clone())?;
    let claimed =
        eval_answer_at(answer, &task.var, Some(&task.param), p_val).ok_or(fail.clone())?;
    if claimed.equals(&expected) != Some(true) {
        return Err(fail.clone());
    }
    Ok(())
}

fn eval_task_set(task: &SplitTask, p_val: &QuadSurd) -> Option<RealSet> {
    let x_dom = eval_var_dom(&task.x_dom, p_val)?;
    eval_rel_atom(&task.rel, p_val)?.intersect(&x_dom)
}

/// Independently verifies `root(2k+1, x) = root(2k+1, rhs)` -> `x = rhs`.
pub(super) fn verify_odd_root(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Result<Confidence, VerifyFailure> {
    let var = ctx.target_var.ok_or(VerifyFailure::NonZeroResidual)?;
    let rhs =
        extract_odd_root_rhs(ctx.original_problem, var).ok_or(VerifyFailure::NonZeroResidual)?;
    let Expr::Rel(RelOp::Eq, al, ar) = &step.after else {
        return Err(VerifyFailure::NonZeroResidual);
    };
    let after_ok = (al.as_ref() == &Expr::Symbol(var.clone()) && eval_diff_is_zero(ar, &rhs))
        || (ar.as_ref() == &Expr::Symbol(var.clone()) && eval_diff_is_zero(al, &rhs));
    if !after_ok {
        return Err(VerifyFailure::NonZeroResidual);
    }
    let Some(Answer::RootSet {
        roots,
        completeness: Completeness::Complete,
    }) = ctx.answer
    else {
        return Err(VerifyFailure::NonZeroResidual);
    };
    if roots.len() != 1 || roots[0].multiplicity != 1 || !eval_diff_is_zero(&roots[0].expr, &rhs) {
        return Err(VerifyFailure::NonZeroResidual);
    }
    Ok(Confidence::Proved)
}

fn extract_odd_root_rhs(input: &Expr, var: &SymbolId) -> Option<Expr> {
    let Expr::Rel(RelOp::Eq, l, r) = input else {
        return None;
    };
    let (d1, a1) = odd_root_inner(l)?;
    let (d2, a2) = odd_root_inner(r)?;
    if d1 != d2 {
        return None;
    }
    if a1 == Expr::Symbol(var.clone()) && !a2.free_symbols().contains(var) {
        Some(a2)
    } else if a2 == Expr::Symbol(var.clone()) && !a1.free_symbols().contains(var) {
        Some(a1)
    } else {
        None
    }
}

fn odd_root_inner(expr: &Expr) -> Option<(i64, Expr)> {
    match expr {
        Expr::Func(FuncKind::Root, args) if args.len() == 2 => {
            let Expr::Int(d) = &args[0] else {
                return None;
            };
            let k = d.to_i64()?;
            (k >= 3 && k % 2 == 1).then(|| (k, args[1].clone()))
        }
        Expr::Pow(b, e) => {
            let Expr::Rat(r) = e.as_ref() else {
                return None;
            };
            let k = r.denom().to_i64()?;
            (r.numer().is_one() && k >= 3 && k % 2 == 1).then(|| (k, b.as_ref().clone()))
        }
        _ => None,
    }
}
