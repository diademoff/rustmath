//! Independent TCB verifier for 2D planar region area problems (`v4.3.0`).
//!
//! Re-derives breakpoints, certified polynomial roots, differentiated
//! antiderivatives, disk square-completions, lens areas, and affine Jacobians
//! directly from `ctx.original_problem` with zero engine or canonicalizer calls.
#![forbid(unsafe_code)]

use crate::ast::{Answer, Confidence, Expr, Obligation, RelOp, Step, SymbolId, VerifyFailure};

use super::obligations::VerificationContext;
use super::{eval, trig_equiv, trig_equiv_identities};

#[path = "area_v43_region_verify_affine.rs"]
mod affine;
#[path = "area_v43_region_verify_disk.rs"]
mod disk;
#[path = "area_v43_region_verify_geom.rs"]
mod geom;
#[path = "area_v43_region_verify_strip.rs"]
mod strip;
#[path = "area_v43_region_verify_surd.rs"]
mod surd;

/// Verifies a planar-region area step or parameterized `area_of(...) = A` step.
pub(super) fn check(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Option<Result<Confidence, VerifyFailure>> {
    if let Some((region, target)) = match_area_eq(ctx.original_problem)
        && matches!(
            step.obligation,
            Obligation::RootIsolation { .. } | Obligation::NoSolutionProof
        )
    {
        return Some(affine::verify_area_equation(ctx, step, region, target));
    }
    if !matches!(step.obligation, Obligation::AreaCheck) {
        return None;
    }
    if let Some(region) = match_area_of(ctx.original_problem) {
        return Some(verify_region_area_expr(ctx, step, region));
    }
    if let Expr::System(items) = ctx.original_problem {
        return Some(verify_system_area(ctx, step, items));
    }
    if let Expr::FuncCall {
        name,
        order: 0,
        args,
    } = ctx.original_problem
        && name.as_str() == "eval_where"
        && args.len() == 2
        && let Expr::System(items) = &args[1]
    {
        return Some(verify_eval_where_area(ctx, step, &args[0], items));
    }
    None
}

fn match_area_of(expr: &Expr) -> Option<&Expr> {
    let Expr::FuncCall {
        name,
        order: 0,
        args,
    } = expr
    else {
        return None;
    };
    (name.as_str() == "area_of" && args.len() == 1).then_some(&args[0])
}

fn match_area_eq(expr: &Expr) -> Option<(&Expr, &Expr)> {
    let Expr::Rel(RelOp::Eq, lhs, rhs) = expr else {
        return None;
    };
    if let Some(region) = match_area_of(lhs) {
        return Some((region, rhs));
    }
    if let Some(region) = match_area_of(rhs) {
        return Some((region, lhs));
    }
    None
}

fn verify_region_area_expr(
    ctx: &VerificationContext<'_>,
    step: &Step,
    region: &Expr,
) -> Result<Confidence, VerifyFailure> {
    let (raw_rels, bound_vars) = unwrap_set_builder(region);
    let mut rels = Vec::new();
    for item in &raw_rels {
        if !flatten_rel(item, &mut rels) {
            return Err(VerifyFailure::AreaPartitionIncomplete);
        }
    }
    let vars =
        collect_two_vars(&rels, &bound_vars).ok_or(VerifyFailure::AreaPartitionIncomplete)?;
    let expected = recompute_region_area(&rels, &vars[0], &vars[1])
        .ok_or(VerifyFailure::AreaPartitionIncomplete)?;
    verify_claimed_area(ctx, step, &expected)
}

fn verify_system_area(
    ctx: &VerificationContext<'_>,
    step: &Step,
    items: &[Expr],
) -> Result<Confidence, VerifyFailure> {
    let mut rels = Vec::new();
    for item in items {
        if !flatten_rel(item, &mut rels) {
            return Err(VerifyFailure::AreaPartitionIncomplete);
        }
    }
    if let Some(expected) = geom::recompute_altitude_area(&rels) {
        return verify_claimed_area(ctx, step, &expected);
    }
    let vars = collect_two_vars(&rels, &[]).ok_or(VerifyFailure::AreaPartitionIncomplete)?;
    let expected = recompute_region_area(&rels, &vars[0], &vars[1])
        .ok_or(VerifyFailure::AreaPartitionIncomplete)?;
    verify_claimed_area(ctx, step, &expected)
}

fn verify_eval_where_area(
    ctx: &VerificationContext<'_>,
    step: &Step,
    target: &Expr,
    items: &[Expr],
) -> Result<Confidence, VerifyFailure> {
    let expected = geom::recompute_vector_heron(target, items)
        .ok_or(VerifyFailure::AreaPartitionIncomplete)?;
    verify_claimed_area(ctx, step, &expected)
}

fn recompute_region_area(rels: &[Expr], x_var: &SymbolId, y_var: &SymbolId) -> Option<Expr> {
    if let Some(area) = affine::recompute_affine_diamond(rels, x_var, y_var) {
        return Some(area);
    }
    if let Some(area) = affine::verify_disk_and_nested_abs(rels, x_var, y_var) {
        return Some(area);
    }
    if let Some(area) = disk::recompute_disk_region(rels, x_var, y_var) {
        return Some(area);
    }
    strip::recompute_strip_region(rels, x_var, y_var)
}

pub(super) fn flatten_rel(expr: &Expr, out: &mut Vec<Expr>) -> bool {
    match expr {
        Expr::System(items) => items.iter().all(|it| flatten_rel(it, out)),
        Expr::Rel(op, lhs, rhs) => {
            if let Expr::Rel(inner_op, ll, lr) = lhs.as_ref() {
                return flatten_rel(&Expr::rel(*inner_op, (**ll).clone(), (**lr).clone()), out)
                    && flatten_rel(&Expr::rel(*op, (**lr).clone(), (**rhs).clone()), out);
            }
            if let Expr::Rel(inner_op, rl, rr) = rhs.as_ref() {
                return flatten_rel(&Expr::rel(*op, (**lhs).clone(), (**rl).clone()), out)
                    && flatten_rel(&Expr::rel(*inner_op, (**rl).clone(), (**rr).clone()), out);
            }
            out.push(expr.clone());
            true
        }
        _ => false,
    }
}

pub(super) fn unwrap_set_builder(expr: &Expr) -> (Vec<Expr>, Vec<SymbolId>) {
    if let Expr::FuncCall {
        name,
        order: 0,
        args,
    } = expr
        && name.as_str() == "set_builder"
        && args.len() == 2
    {
        let vars = extract_bound_vars(&args[0]);
        let conds = match &args[1] {
            Expr::System(items) => items.clone(),
            other => vec![other.clone()],
        };
        return (conds, vars);
    }
    match expr {
        Expr::System(items) => (items.clone(), Vec::new()),
        other => (vec![other.clone()], Vec::new()),
    }
}

fn extract_bound_vars(expr: &Expr) -> Vec<SymbolId> {
    match expr {
        Expr::Symbol(s) => vec![s.clone()],
        Expr::FuncCall {
            name,
            order: 0,
            args,
        } if name.as_str() == "set_in" && args.len() == 2 => extract_bound_vars(&args[0]),
        Expr::FuncCall {
            name,
            order: 0,
            args,
        } if name.as_str() == "tuple_expr" => args
            .iter()
            .filter_map(|a| match a {
                Expr::Symbol(s) => Some(s.clone()),
                _ => None,
            })
            .collect(),
        _ => Vec::new(),
    }
}

fn collect_two_vars(rels: &[Expr], bound: &[SymbolId]) -> Option<[SymbolId; 2]> {
    if bound.len() == 2 && bound[0] != bound[1] {
        return Some([bound[0].clone(), bound[1].clone()]);
    }
    let mut syms = std::collections::BTreeSet::new();
    for rel in rels {
        syms.extend(rel.free_symbols());
    }
    if syms.len() != 2 {
        return None;
    }
    let mut iter = syms.into_iter();
    Some([iter.next()?, iter.next()?])
}

fn verify_claimed_area(
    ctx: &VerificationContext<'_>,
    step: &Step,
    expected: &Expr,
) -> Result<Confidence, VerifyFailure> {
    if !area_expr_eq(expected, &step.after) {
        return Err(VerifyFailure::AreaPartitionIncomplete);
    }
    if let Some(Answer::Expr(ans)) = ctx.answer
        && !area_expr_eq(expected, ans)
    {
        return Err(VerifyFailure::AreaPartitionIncomplete);
    }
    Ok(Confidence::Proved)
}

pub(super) fn area_expr_eq(expected: &Expr, claimed: &Expr) -> bool {
    if expected == claimed
        || eval::eval_diff_is_zero(expected, claimed)
        || trig_equiv::equivalent(expected, claimed)
    {
        return true;
    }
    let e_fold = trig_equiv_identities::exact_values(expected, 0);
    let c_fold = trig_equiv_identities::exact_values(claimed, 0);
    e_fold == c_fold
        || eval::eval_diff_is_zero(&e_fold, &c_fold)
        || trig_equiv::equivalent(&e_fold, &c_fold)
}
