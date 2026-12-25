//! A constant nonzero pivot gives exactly one pair per admissible real root.
use super::{VerificationContext, check_tuple_lines, equations, isolate, residual, substitute_one};
use crate::ast::{
    Answer, BaseSet, CalcKind, Completeness, Confidence, Constraint, Expr, RelOp, Step, StepDetail,
    SubProofRole, SymbolId,
};
use crate::poly::unipoly::UniPoly;
use crate::verify::{domain_check, rational_eval, sturm};

pub(super) fn check(ctx: &VerificationContext<'_>, step: &Step) -> Option<()> {
    let rows = equations(ctx.original_problem).ok()?;
    let rule = step.rule.as_str();
    if ctx.active_domain.base_set != BaseSet::Real {
        return None;
    }
    if let Some(pair) = super::symmetric::Circle::parse(rows, ctx.target_vars) {
        return pair.check(ctx, step);
    }
    if let Some(ext) = super::symmetric::ExtSymmetric::parse(rows, ctx.target_vars) {
        return ext.check(ctx, step);
    }
    let free = step.after.free_symbols();
    let pivots: Vec<_> = ctx
        .target_vars
        .iter()
        .filter(|v| !free.contains(*v))
        .cloned()
        .collect();
    let (target, pivot, value) = find_pivot_binding(rows, ctx.target_vars, &pivots)?;
    let var = ctx.target_vars.iter().find(|x| **x != pivot)?;
    let replaced = substitute_one(&rows[target], &pivot, &value);
    domain_check::check_domain(ctx.active_domain, &replaced, &step.after).ok()?;
    let Some(allowed) = admissible_polynomial(&replaced, &step.after, var) else {
        return check_const_linear(ctx, step, &pivot, &value, &replaced, var);
    };
    check_count(ctx, sturm::real_root_count(&allowed).ok()?)?;
    match rule {
        "sys_nonlinear_subst"
        | "sys_nonlinear_no_solution"
        | "sys_nonlinear_symmetric"
        | "sys_nonlinear_elim"
            if crate::verify::is_no_op(&step.before, ctx.original_problem)
                && step.args.is_empty() =>
        {
            check_lines(step, &pivot, &value, &replaced)
        }
        "system_nonlinear_solve_reduced" => check_roots(step, var, &allowed),
        "system_nonlinear_back_sub" if step.before == step.after && step.args.is_empty() => {
            let Some(Answer::SolutionTuples { tuples, .. }) = ctx.answer else {
                return None;
            };
            check_tuple_lines(step, tuples, Some((&pivot, &value)))
        }
        _ => None,
    }
}

fn find_pivot_binding(
    rows: &[Expr],
    target_vars: &[SymbolId],
    pivots: &[SymbolId],
) -> Option<(usize, SymbolId, Expr)> {
    let binding = rows
        .iter()
        .enumerate()
        .filter_map(|(i, row)| isolate(&residual(row), pivots).map(|(p, v)| (i, p, v)))
        .min_by_key(|(i, _, _)| !super::linear(&residual(&rows[*i]), target_vars));
    if let Some((i, pivot, value)) = binding {
        return Some((1 - i, pivot, value));
    }
    let diff = Expr::add(vec![
        residual(&rows[0]),
        Expr::mul(vec![Expr::int(-1), residual(&rows[1])]),
    ]);
    if !super::linear(&diff, target_vars) {
        return None;
    }
    let (pivot, value) = isolate(&diff, pivots)?;
    Some((0, pivot, value))
}

pub(super) fn check_roots(step: &Step, var: &SymbolId, allowed: &UniPoly) -> Option<()> {
    let Some(StepDetail::SubProof(proof)) = &step.detail else {
        return None;
    };
    if step.before != step.after
        || step.args != [Expr::Symbol(var.clone())]
        || proof.problem != step.after
        || proof.role != SubProofRole::ReducedEquation
        || proof.target_vars != std::slice::from_ref(var)
        || proof.confidence != Confidence::Proved
        || !domain_check::intrinsic_only(&proof.domain, &proof.problem)
    {
        return None;
    }
    domain_check::check_domain(&proof.domain, &proof.problem, &proof.problem).ok()?;
    super::projection::check_roots(&proof.answer, allowed)
}

pub(super) fn check_count(ctx: &VerificationContext<'_>, count: usize) -> Option<()> {
    match ctx.answer {
        None => Some(()),
        Some(Answer::NoSolution {
            base_set: BaseSet::Real,
        }) if count == 0 => Some(()),
        Some(Answer::SolutionTuples {
            vars,
            tuples,
            completeness: Completeness::Complete,
        }) if vars == ctx.target_vars && tuples.len() == count => Some(()),
        _ => None,
    }
}

fn check_lines(step: &Step, pivot: &SymbolId, value: &Expr, replaced: &Expr) -> Option<()> {
    let Some(StepDetail::Calculations(lines)) = &step.detail else {
        return None;
    };
    let [isolated, target] = lines.as_slice() else {
        return None;
    };
    (lines
        .iter()
        .all(|l| l.kind == CalcKind::ExprChain && l.formula.is_none() && l.var.is_none())
        && isolated.lhs == Some(Expr::Symbol(pivot.clone()))
        && isolated.chain == std::slice::from_ref(value)
        && target.lhs.is_none()
        && target.chain == std::slice::from_ref(replaced))
    .then_some(())
}

fn admissible_polynomial(replaced: &Expr, reduced: &Expr, var: &SymbolId) -> Option<UniPoly> {
    let Expr::Rel(RelOp::Eq, l, r) = replaced else {
        return None;
    };
    let Expr::Rel(RelOp::Eq, p, zero) = reduced else {
        return None;
    };
    let (n, d) = rational_eval::univariate_fraction(l, r, var)?;
    let gcd = n.checked_gcd(&d).ok()?;
    let numer = n.checked_div_rem(&gcd).ok()?.0;
    if **zero != Expr::int(0) || numer.is_zero() {
        return None;
    }
    if **p != residual(replaced) {
        let shown = UniPoly::from_expr(p, var).ok()??;
        if shown.is_zero() || numer.monic().ok()? != shown.monic().ok()? {
            return None;
        }
    }
    // Cancelled denominators still exclude points from the original equation.
    let mut allowed = sturm::square_free_part(&numer).ok()?;
    let mut guards = std::collections::BTreeSet::new();
    domain_check::collect_required(replaced, BaseSet::Real, &mut guards);
    for guard in guards {
        let Constraint::NonZero(expr) = guard else {
            return None;
        };
        let (factor, _) = rational_eval::univariate_fraction(&expr, &Expr::int(0), var)?;
        let excluded = allowed.checked_gcd(&factor).ok()?;
        allowed = allowed.checked_div_rem(&excluded).ok()?.0;
    }
    Some(allowed)
}

/// Handles triangular/linear reduced equations `var = const` whose RHS involves
/// exact transcendental or surd constants (`pi`, `sqrt(3)`, degree constants).
fn check_const_linear(
    ctx: &VerificationContext<'_>,
    step: &Step,
    pivot: &SymbolId,
    value: &Expr,
    replaced: &Expr,
    var: &SymbolId,
) -> Option<()> {
    let target_val = isolate_const_linear_eq(replaced, var)?;
    let shown_val = isolate_const_linear_eq(&step.after, var)?;
    if !crate::verify::trans_const_eq_holds(&target_val, &shown_val) {
        return None;
    }
    let mut guards = std::collections::BTreeSet::new();
    domain_check::collect_required(replaced, BaseSet::Real, &mut guards);
    if !guards.is_empty() {
        return None;
    }
    check_count(ctx, 1)?;
    match step.rule.as_str() {
        "sys_nonlinear_subst"
        | "sys_nonlinear_no_solution"
        | "sys_nonlinear_symmetric"
        | "sys_nonlinear_elim"
            if crate::verify::is_no_op(&step.before, ctx.original_problem)
                && step.args.is_empty() =>
        {
            check_lines(step, pivot, value, replaced)
        }
        "system_nonlinear_solve_reduced" => {
            let Some(StepDetail::SubProof(proof)) = &step.detail else {
                return None;
            };
            if step.before != step.after
                || step.args != [Expr::Symbol(var.clone())]
                || proof.problem != step.after
                || proof.role != SubProofRole::ReducedEquation
                || proof.target_vars != std::slice::from_ref(var)
                || proof.confidence != Confidence::Proved
            {
                return None;
            }
            match &proof.answer {
                Answer::RootSet {
                    roots,
                    completeness: Completeness::Complete,
                } if roots.len() == 1
                    && crate::verify::trans_const_eq_holds(&roots[0].expr, &target_val) =>
                {
                    Some(())
                }
                _ => None,
            }
        }
        "system_nonlinear_back_sub" if step.before == step.after && step.args.is_empty() => {
            let Some(Answer::SolutionTuples { tuples, .. }) = ctx.answer else {
                return None;
            };
            check_tuple_lines(step, tuples, Some((pivot, value)))
        }
        _ => None,
    }
}

/// Extracts `val` when `eq` is `c * var + rest = 0` (or `lhs = rhs`) with nonzero
/// rational `c` and `var`-free `rest`, returning `val = -rest / c`.
fn isolate_const_linear_eq(eq: &Expr, var: &SymbolId) -> Option<Expr> {
    let Expr::Rel(RelOp::Eq, lhs, rhs) = eq else {
        return None;
    };
    let mut coeff = crate::num::Rat::zero();
    let mut rest = Vec::new();
    collect_linear_terms(lhs, var, 1, &mut coeff, &mut rest)?;
    collect_linear_terms(rhs, var, -1, &mut coeff, &mut rest)?;
    if coeff.is_zero() {
        return None;
    }
    let neg_inv = crate::num::Rat::one().checked_div(&coeff).ok()?.neg_val();
    let const_sum = match rest.len() {
        0 => Expr::int(0),
        1 => rest.remove(0),
        _ => Expr::add(rest),
    };
    let factor = if neg_inv.is_integer() {
        Expr::Int(neg_inv.numer())
    } else {
        Expr::Rat(neg_inv)
    };
    Some(Expr::mul(vec![factor, const_sum]))
}

fn collect_linear_terms(
    expr: &Expr,
    var: &SymbolId,
    sign: i64,
    coeff: &mut crate::num::Rat,
    rest: &mut Vec<Expr>,
) -> Option<()> {
    match expr {
        Expr::Add(items) => {
            for item in items {
                collect_linear_terms(item, var, sign, coeff, rest)?;
            }
            Some(())
        }
        Expr::Symbol(s) if s == var => {
            *coeff = coeff.checked_add(&crate::num::Rat::from_i64(sign)).ok()?;
            Some(())
        }
        Expr::Mul(items) if expr.free_symbols().contains(var) => {
            let mut factor = crate::num::Rat::from_i64(sign);
            let mut var_count = 0usize;
            for item in items {
                if matches!(item, Expr::Symbol(s) if s == var) {
                    var_count += 1;
                } else {
                    let r = crate::verify::exact_eval::constant_rational(item)?;
                    factor = factor.checked_mul(&r).ok()?;
                }
            }
            if var_count != 1 {
                return None;
            }
            *coeff = coeff.checked_add(&factor).ok()?;
            Some(())
        }
        other => {
            if !other.free_symbols().is_empty() {
                return None;
            }
            rest.push(if sign == 1 {
                other.clone()
            } else {
                Expr::mul(vec![Expr::int(-1), other.clone()])
            });
            Some(())
        }
    }
}
