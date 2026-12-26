//! General piecewise-rational and nested-`Abs` equation solver.
#![forbid(unsafe_code)]

use crate::ast::{
    Answer, CaseItem, Condition, Confidence, Expr, FuncKind, Interval, RelOp, Root, SubProof,
    SubProofRole, SymbolId, Unsupported,
};
use crate::canon::interval::coalesce_intervals;
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::rational::extract_rational;

#[path = "abs_eq_general_helpers.rs"]
mod helpers;

use super::alg_eq::{self, difference, equation_parts};
use super::ineq_extra::{roots_of, sorted_roots};
use super::transcendental_eq::TransSolution;
use helpers::{
    BreakCell, breakpoint_cells, collect_all_breakpoints, collect_raw_denom_roots, eval_zero,
    has_var_abs, in_open_cell, is_abs_rational_expr, push_open_cell_split, unwrap_one_layer,
};

/// Collects up to `max_count` distinct non-nested `Abs` arguments containing `var`.
pub(crate) fn collect_abs_list(expr: &Expr, var: &SymbolId, max_count: usize) -> Option<Vec<Expr>> {
    let mut found = Vec::new();
    if !collect_abs_args_multi(expr, var, max_count, &mut found) || found.is_empty() {
        return None;
    }
    (!found.iter().any(contains_any_abs)).then_some(found)
}

/// Returns the unique `Abs(arg)` argument containing `var` when `expr` has
/// exactly one distinct non-nested absolute value depending on `var`.
pub(crate) fn single_abs_arg(expr: &Expr, var: &SymbolId) -> Option<Expr> {
    let mut list = collect_abs_list(expr, var, 1)?;
    (list.len() == 1).then(|| list.remove(0))
}

fn collect_abs_args_multi(
    expr: &Expr,
    var: &SymbolId,
    max_count: usize,
    found: &mut Vec<Expr>,
) -> bool {
    match expr {
        Expr::Func(FuncKind::Abs, args) if args.len() == 1 => {
            if !args[0].free_symbols().contains(var) || found.contains(&args[0]) {
                return true;
            }
            if found.len() >= max_count {
                return false;
            }
            found.push(args[0].clone());
            true
        }
        Expr::Add(v) | Expr::Mul(v) | Expr::Func(_, v) | Expr::System(v) => v
            .iter()
            .all(|c| collect_abs_args_multi(c, var, max_count, found)),
        Expr::Pow(a, b) | Expr::Rel(_, a, b) => {
            collect_abs_args_multi(a, var, max_count, found)
                && collect_abs_args_multi(b, var, max_count, found)
        }
        _ => true,
    }
}

fn contains_any_abs(expr: &Expr) -> bool {
    matches!(expr, Expr::Func(FuncKind::Abs, _)) || expr.any_child(contains_any_abs)
}

/// Replaces every `Abs(target)` with `replacement`.
pub(crate) fn replace_abs(expr: &Expr, target: &Expr, replacement: &Expr) -> Expr {
    match expr {
        Expr::Func(FuncKind::Abs, a) if a.len() == 1 && &a[0] == target => replacement.clone(),
        Expr::Add(v) => Expr::add(
            v.iter()
                .map(|c| replace_abs(c, target, replacement))
                .collect(),
        ),
        Expr::Mul(v) => Expr::mul(
            v.iter()
                .map(|c| replace_abs(c, target, replacement))
                .collect(),
        ),
        Expr::Pow(a, b) => Expr::pow(
            replace_abs(a, target, replacement),
            replace_abs(b, target, replacement),
        ),
        Expr::Rel(op, a, b) => Expr::rel(
            *op,
            replace_abs(a, target, replacement),
            replace_abs(b, target, replacement),
        ),
        Expr::Func(k, v) => Expr::func(
            *k,
            v.iter()
                .map(|c| replace_abs(c, target, replacement))
                .collect(),
        ),
        other => other.clone(),
    }
}

struct CellAcc {
    raw: Vec<Interval>,
    has_interval: bool,
    candidates: Vec<Expr>,
    guards: Vec<Expr>,
}

fn solve_abs_cell(
    residual: &Expr,
    var: &SymbolId,
    (lo, hi, sample): &BreakCell,
    acc: &mut CellAcc,
) -> Result<bool, Unsupported> {
    let mut cell = residual.clone();
    while contains_any_abs(&cell) {
        let Some(next) = unwrap_one_layer(&cell, var, sample) else {
            return Ok(true);
        };
        cell = next;
    }
    let mut raw_poles = Vec::new();
    if !collect_raw_denom_roots(&cell, var, &mut raw_poles)? {
        return Ok(true);
    }
    let form = match extract_rational(&cell, var) {
        Ok(Some(f)) => f,
        Err(Unsupported::OutOfScope("division_by_zero")) => return Ok(true),
        Ok(None) => return Ok(false),
        Err(err) => return Err(err),
    };
    raw_poles.extend(roots_of(&form.denom)?);
    let poles = sorted_roots(
        raw_poles
            .into_iter()
            .filter(|p| in_open_cell(p, lo.as_ref(), hi.as_ref()))
            .collect(),
    )?;
    for g in form.guards {
        if !acc.guards.contains(&g) {
            acc.guards.push(g);
        }
    }
    collect_cell_solutions(
        residual,
        var,
        lo.as_ref(),
        hi.as_ref(),
        &poles,
        &form.numer,
        acc,
    )
}

fn collect_cell_solutions(
    residual: &Expr,
    var: &SymbolId,
    lo: Option<&QuadSurd>,
    hi: Option<&QuadSurd>,
    poles: &[QuadSurd],
    numer: &crate::poly::unipoly::UniPoly,
    acc: &mut CellAcc,
) -> Result<bool, Unsupported> {
    if numer.is_zero() {
        acc.has_interval |= push_open_cell_split(residual, var, lo, hi, poles, &mut acc.raw)?;
        return Ok(true);
    }
    let ext = alg_eq::real_roots(numer)?;
    if ext.unresolved_real {
        return Err(Unsupported::OutOfScope("irreducible_high_degree_poly"));
    }
    for (root_expr, _) in ext.roots {
        acc.candidates.push(root_expr.clone());
        if let Some(s) = QuadSurd::try_from_expr(&root_expr)?
            && in_open_cell(&s, lo, hi)
            && eval_zero(residual, var, &s)
        {
            acc.raw.push(Interval::point(s.to_expr()));
        }
    }
    Ok(true)
}

/// Solves piecewise-linear, piecewise-quadratic, piecewise-rational, and nested
/// absolute-value equations, returning `Interval` when any cell holds identically.
pub(super) fn solve_general_single_abs(
    problem: &Expr,
    var: &SymbolId,
) -> Result<Option<TransSolution>, Unsupported> {
    let Some((left, right)) = equation_parts(problem) else {
        return Ok(None);
    };
    if !has_var_abs(problem, var)
        || !is_abs_rational_expr(left, var)
        || !is_abs_rational_expr(right, var)
    {
        return Ok(None);
    }
    let residual = difference(left, right);
    let Some(breaks) = collect_all_breakpoints(&residual, var)? else {
        return Ok(None);
    };
    let mut acc = CellAcc {
        raw: Vec::new(),
        has_interval: false,
        candidates: Vec::new(),
        guards: Vec::new(),
    };
    for cell in &breakpoint_cells(&breaks)? {
        if !solve_abs_cell(&residual, var, cell, &mut acc)? {
            return Ok(None);
        }
    }
    for bp in &breaks {
        if eval_zero(&residual, var, bp) {
            acc.raw.push(Interval::point(bp.to_expr()));
            acc.candidates.push(bp.to_expr());
        }
    }
    if acc.has_interval {
        let intervals = coalesce_intervals(acc.raw, &Condition::empty())?;
        return Ok(Some(if intervals.is_empty() {
            TransSolution::NoSolution
        } else {
            TransSolution::Interval {
                var: var.clone(),
                intervals,
            }
        }));
    }
    finish_root_candidates(problem, &residual, var, acc)
}

fn finish_root_candidates(
    problem: &Expr,
    residual: &Expr,
    var: &SymbolId,
    mut acc: CellAcc,
) -> Result<Option<TransSolution>, Unsupported> {
    acc.candidates.sort();
    acc.candidates.dedup();
    let (mut kept, mut discarded) = (Vec::new(), Vec::new());
    for cand in acc.candidates {
        let ok = if let Some(s) = QuadSurd::try_from_expr(&cand)? {
            eval_zero(residual, var, &s)
        } else {
            alg_eq::guards_hold(&acc.guards, var, &cand)?
                && alg_eq::residual_is_zero(problem, var, &cand)?
        };
        if ok {
            kept.push(Root {
                expr: cand,
                multiplicity: 1,
            });
        } else {
            discarded.push(cand);
        }
    }
    Ok(Some(if kept.is_empty() && discarded.is_empty() {
        TransSolution::NoSolution
    } else {
        TransSolution::Roots { kept, discarded }
    }))
}

/// Builds a verified 2-branch `CaseSplit` for general single-`Abs` equations.
pub(super) fn general_split_items(problem: &Expr, var: &SymbolId) -> Option<Vec<CaseItem>> {
    let arg = single_abs_arg(problem, var)?;
    let neg_arg = Expr::mul(vec![Expr::int(-1), arg.clone()]);
    Some(vec![
        build_branch(&replace_abs(problem, &arg, &arg), &arg, RelOp::Ge, var)?,
        build_branch(&replace_abs(problem, &arg, &neg_arg), &arg, RelOp::Lt, var)?,
    ])
}

fn build_branch(branch_eq: &Expr, arg: &Expr, sign: RelOp, var: &SymbolId) -> Option<CaseItem> {
    let opts = crate::ast::Opts::new().with_target_var(var.clone());
    let solved = super::solve(branch_eq, &opts).ok()?;
    if solved.confidence != Confidence::Proved
        || !matches!(
            &solved.answer,
            Answer::RootSet { .. } | Answer::NoSolution { .. }
        )
        || solved.steps.is_empty()
    {
        return None;
    }
    Some(CaseItem::Branch {
        guard: Some(Expr::rel(sign, arg.clone(), Expr::int(0))),
        subproof: Box::new(SubProof {
            role: SubProofRole::ReducedEquation,
            problem: solved.problem,
            method: solved.method,
            target_vars: vec![var.clone()],
            domain: solved.domain,
            steps: solved.steps,
            answer: solved.answer,
            confidence: solved.confidence,
        }),
    })
}

/// Solves a linear interval equation `lhs = rhs` or marks a constant contradiction `lhs != rhs`.
pub(super) fn abs_case_outcome(lhs: &Expr, rhs: &Expr, var: &SymbolId) -> Option<Expr> {
    let diff = Expr::add(vec![
        lhs.clone(),
        Expr::mul(vec![Expr::int(-1), rhs.clone()]),
    ]);
    let coeffs = super::poly_extract::expression_coefficients(&diff, var).ok()??;
    if coeffs.keys().any(|d| *d > 1) {
        return None;
    }
    let constant = coeffs.get(&0).cloned().unwrap_or_else(Rat::zero);
    match coeffs.get(&1) {
        Some(s) if !s.is_zero() => Some(Expr::rel(
            RelOp::Eq,
            Expr::Symbol(var.clone()),
            super::limits_helpers::rat_expr(&constant.neg_val().checked_div(s).ok()?),
        )),
        _ if !constant.is_zero() => Some(Expr::rel(RelOp::Neq, lhs.clone(), rhs.clone())),
        _ => None,
    }
}
