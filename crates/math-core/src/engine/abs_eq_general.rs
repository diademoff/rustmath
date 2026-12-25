//! General single-`Abs` polynomial/rational equation solver via 2-case sign split.

use crate::ast::{
    Answer, CaseItem, Confidence, Expr, FuncKind, RelOp, Root, SubProof, SubProofRole, SymbolId,
    Unsupported,
};
use crate::poly::rational::extract_rational;

use super::alg_eq::{self, difference, equation_parts};
use super::transcendental_eq::TransSolution;

/// Collects up to `max_count` distinct non-nested `Abs` arguments containing `var`.
pub(crate) fn collect_abs_list(expr: &Expr, var: &SymbolId, max_count: usize) -> Option<Vec<Expr>> {
    let mut found = Vec::new();
    if !collect_abs_args_multi(expr, var, max_count, &mut found) || found.is_empty() {
        return None;
    }
    if found.iter().any(contains_any_abs) {
        return None;
    }
    Some(found)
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
            if !args[0].free_symbols().contains(var) {
                return true;
            }
            if !found.contains(&args[0]) {
                if found.len() >= max_count {
                    return false;
                }
                found.push(args[0].clone());
            }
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
        Expr::Func(FuncKind::Abs, args) if args.len() == 1 && &args[0] == target => {
            replacement.clone()
        }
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

/// Solves a 1- or 2-`Abs` equation where `|g(x)|` may appear inside products or quotients.
pub(super) fn solve_general_single_abs(
    problem: &Expr,
    var: &SymbolId,
) -> Result<Option<TransSolution>, Unsupported> {
    let Some(args) = collect_abs_list(problem, var, 2) else {
        return Ok(None);
    };
    let Some((left, right)) = equation_parts(problem) else {
        return Ok(None);
    };
    let residual = difference(left, right);
    let count = 1usize << args.len();
    let mut candidates = Vec::new();
    let mut guards = Vec::new();
    for mask in 0..count {
        let mut branch_res = residual.clone();
        for (i, arg) in args.iter().enumerate() {
            let rep = if (mask >> i) & 1 == 0 {
                arg.clone()
            } else {
                Expr::mul(vec![Expr::int(-1), arg.clone()])
            };
            branch_res = replace_abs(&branch_res, arg, &rep);
        }
        let Some(form) = extract_rational(&branch_res, var)? else {
            return Ok(None);
        };
        if form.numer.is_zero() {
            return Err(Unsupported::OutOfScope("abs_interval_solution"));
        }
        let extraction = alg_eq::real_roots(&form.numer)?;
        if extraction.unresolved_real {
            return Err(Unsupported::OutOfScope("irreducible_high_degree_poly"));
        }
        candidates.extend(extraction.roots.into_iter().map(|(e, _)| e));
        for g in form.guards {
            if !guards.contains(&g) {
                guards.push(g);
            }
        }
    }
    candidates.sort();
    candidates.dedup();
    let mut kept = Vec::new();
    let mut discarded = Vec::new();
    for cand in candidates {
        let ok = alg_eq::guards_hold(&guards, var, &cand)?
            && alg_eq::residual_is_zero(problem, var, &cand)?;
        if ok {
            kept.push(Root {
                expr: cand,
                multiplicity: 1,
            });
        } else {
            discarded.push(cand);
        }
    }
    if kept.is_empty() && discarded.is_empty() {
        return Ok(Some(TransSolution::NoSolution));
    }
    Ok(Some(TransSolution::Roots { kept, discarded }))
}

/// Builds a verified 2-branch `CaseSplit` for general single-`Abs` equations.
pub(super) fn general_split_items(problem: &Expr, var: &SymbolId) -> Option<Vec<CaseItem>> {
    let arg = single_abs_arg(problem, var)?;
    let neg_arg = Expr::mul(vec![Expr::int(-1), arg.clone()]);
    let pos_eq = replace_abs(problem, &arg, &arg);
    let neg_eq = replace_abs(problem, &arg, &neg_arg);
    let pos_branch = build_branch(&pos_eq, &arg, RelOp::Ge, var)?;
    let neg_branch = build_branch(&neg_eq, &arg, RelOp::Lt, var)?;
    Some(vec![pos_branch, neg_branch])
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
    if coeffs.keys().any(|degree| *degree > 1) {
        return None;
    }
    let constant = coeffs
        .get(&0)
        .cloned()
        .unwrap_or_else(crate::num::Rat::zero);
    match coeffs.get(&1) {
        Some(slope) if !slope.is_zero() => {
            let root = constant.neg_val().checked_div(slope).ok()?;
            Some(Expr::rel(
                RelOp::Eq,
                Expr::Symbol(var.clone()),
                super::limits_helpers::rat_expr(&root),
            ))
        }
        _ if !constant.is_zero() => Some(Expr::rel(RelOp::Neq, lhs.clone(), rhs.clone())),
        _ => None,
    }
}
