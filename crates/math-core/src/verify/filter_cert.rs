//! Certificate helpers shared by the domain filter and implication checks.

use core::cmp::Ordering;

use crate::ast::{Completeness, Constraint, Expr, RelOp, Root, Step, SymbolId, VerifyFailure};
use crate::canon::surd::QuadSurd;
use crate::poly::unipoly::UniPoly;

use super::domain_filter::rel_parts;
use super::obligations::VerificationContext;
use super::solution::difference_expr;
use super::{domain_check, eval, exact_eval, rational_eval, sturm};

/// Returns true when `expr` is provably non-negative in the active domain.
pub(crate) fn provably_non_negative(ctx: &VerificationContext<'_>, expr: &Expr) -> bool {
    if let Some(value) = exact_eval::constant_expr_value(expr) {
        return value
            .sign_real()
            .ok()
            .is_some_and(|sign| sign != Ordering::Less);
    }
    ctx.active_domain.constraints.iter().any(|constraint| {
        matches!(
            constraint,
            Constraint::NonNegative(inner) | Constraint::Positive(inner)
                if eval::equivalent(inner, expr)
        )
    })
}

/// Returns true when an absolute-value case split clears the residual.
pub(crate) fn abs_reduction(left: &Expr, right: &Expr, target: &Expr) -> bool {
    let Expr::Func(crate::ast::FuncKind::Abs, args) = left else {
        return false;
    };
    let Some(inner) = args.first() else {
        return false;
    };
    let other = match right {
        Expr::Func(crate::ast::FuncKind::Abs, args) => args.first().unwrap_or(inner),
        _ => right,
    };
    let difference = Expr::add(vec![
        inner.clone(),
        Expr::mul(vec![Expr::int(-1), other.clone()]),
    ]);
    let sum = Expr::add(vec![inner.clone(), other.clone()]);
    let expected = difference_expr(&Expr::mul(vec![difference, sum]), &Expr::int(0));
    matches_expected(target, &expected)
}

pub(crate) fn matches_expected(target: &Expr, expected: &Expr) -> bool {
    eval::eval_diff_is_zero(target, expected)
        || rational_eval::numerators_equal((expected, &Expr::int(0)), (target, &Expr::int(0)))
}

/// Rejects a `Complete` root set whose candidates miss roots of the residual.
pub(crate) fn completeness_failure(
    ctx: &VerificationContext<'_>,
    step: &Step,
    var: &SymbolId,
    roots: &[Root],
    discarded: &[Expr],
    completeness: Completeness,
) -> Option<VerifyFailure> {
    if completeness != Completeness::Complete {
        return None;
    }
    if let Some(numer) = completeness_numerator(ctx, step, var) {
        let Ok(count) = sturm::real_root_count(&numer) else {
            return Some(VerifyFailure::VietaMismatch);
        };
        if domain_check::has_no_domain_guards(ctx.active_domain, ctx.original_problem)
            && roots
                .iter()
                .any(|r| super::root_check::radical_zero(ctx, var, &r.expr))
            && (roots.len() != count
                || roots
                    .iter()
                    .any(|r| super::root_check::valid_multiplicity(&numer, r) != Some(true)))
        {
            return Some(VerifyFailure::VietaMismatch);
        }
        let matched = distinct_root_count(
            ctx,
            var,
            &numer,
            roots.iter().map(|root| &root.expr).chain(discarded.iter()),
        );
        return (matched < count).then_some(VerifyFailure::VietaMismatch);
    }
    if non_rational_complete(ctx, step, var, roots, discarded)
        || super::filter_cert_ext::factored_surd_linear_complete(step, var, roots, discarded)
        || super::filter_cert_ext::factored_const_linear_complete(step, var, roots, discarded)
    {
        None
    } else {
        Some(VerifyFailure::VietaMismatch)
    }
}

fn non_rational_complete(
    ctx: &VerificationContext<'_>,
    step: &Step,
    var: &SymbolId,
    roots: &[Root],
    discarded: &[Expr],
) -> bool {
    let Some((RelOp::Eq, left, right)) = rel_parts(&step.before) else {
        return false;
    };
    let diff = Expr::add(vec![
        left.clone(),
        Expr::mul(vec![Expr::int(-1), right.clone()]),
    ]);
    let Some((c2, c1, c0)) = poly_coeffs_in_var(&diff, var) else {
        return false;
    };
    let expected = if !eval::eval_diff_is_zero(&c2, &Expr::int(0)) {
        if !const_nonzero(&c2) {
            return false;
        }
        let disc = Expr::add(vec![
            Expr::pow(c1, Expr::int(2)),
            Expr::mul(vec![Expr::int(-4), c2, c0]),
        ]);
        match super::m4_support::sign_of(&disc) {
            Some(Ordering::Greater) => 2,
            Some(Ordering::Equal) => 1,
            Some(Ordering::Less) => 0,
            None => return false,
        }
    } else if const_nonzero(&c1) {
        1
    } else {
        return false;
    };
    let mut distinct: Vec<&Expr> = Vec::new();
    for candidate in roots.iter().map(|r| &r.expr).chain(discarded.iter()) {
        if !distinct
            .iter()
            .any(|seen| eval::equivalent(seen, candidate))
            && domain_check::substituted_residual_is_zero(&step.before, var, candidate)
        {
            distinct.push(candidate);
        }
    }
    let _ = ctx;
    distinct.len() >= expected
}

fn const_nonzero(expr: &Expr) -> bool {
    super::m4_support::sign_of(expr).is_some_and(|s| s != Ordering::Equal)
        || super::domain_filter_log_ext::is_interval_nonzero(expr)
}

fn poly_coeffs_in_var(expr: &Expr, var: &SymbolId) -> Option<(Expr, Expr, Expr)> {
    let mut c = [Vec::new(), Vec::new(), Vec::new()];
    collect_poly_terms(expr, var, &mut c, 0)?;
    let sum = |terms: Vec<Expr>| match terms.len() {
        0 => Expr::int(0),
        1 => terms.into_iter().next().unwrap_or_else(|| Expr::int(0)),
        _ => Expr::add(terms),
    };
    Some((sum(c[2].clone()), sum(c[1].clone()), sum(c[0].clone())))
}

fn collect_poly_terms(
    expr: &Expr,
    var: &SymbolId,
    out: &mut [Vec<Expr>; 3],
    depth: usize,
) -> Option<()> {
    if depth > 32 {
        return None;
    }
    if !expr.free_symbols().contains(var) {
        out[0].push(expr.clone());
        return Some(());
    }
    match expr {
        Expr::Symbol(s) if s == var => {
            out[1].push(Expr::int(1));
            Some(())
        }
        Expr::Add(items) => {
            for item in items {
                collect_poly_terms(item, var, out, depth + 1)?;
            }
            Some(())
        }
        Expr::Mul(items) => {
            let mut deg = 0usize;
            let mut coeff = Vec::new();
            for item in items {
                if !item.free_symbols().contains(var) {
                    coeff.push(item.clone());
                } else if matches!(item, Expr::Symbol(s) if s == var) {
                    deg += 1;
                } else if let Expr::Pow(b, e) = item
                    && matches!(b.as_ref(), Expr::Symbol(s) if s == var)
                    && matches!(e.as_ref(), Expr::Int(v) if *v == crate::num::Int::from_i64(2))
                {
                    deg += 2;
                } else {
                    return None;
                }
            }
            if deg > 2 {
                return None;
            }
            let factor = match coeff.len() {
                0 => Expr::int(1),
                1 => coeff.into_iter().next()?,
                _ => Expr::mul(coeff),
            };
            out[deg].push(factor);
            Some(())
        }
        Expr::Pow(b, e)
            if matches!(b.as_ref(), Expr::Symbol(s) if s == var)
                && matches!(e.as_ref(), Expr::Int(v) if *v == crate::num::Int::from_i64(2)) =>
        {
            out[2].push(Expr::int(1));
            Some(())
        }
        _ => None,
    }
}

fn completeness_numerator(
    ctx: &VerificationContext<'_>,
    step: &Step,
    var: &SymbolId,
) -> Option<UniPoly> {
    for problem in [ctx.original_problem, &step.before] {
        if let Some((RelOp::Eq, left, right)) = rel_parts(problem) {
            if let Some((numer, denom)) = rational_eval::univariate_fraction(left, right, var) {
                return Some(reduce_by_denom(numer, &denom));
            }
            if let Some((a, b)) = injective_log_args(left, right, var)
                && let Some((numer, denom)) = rational_eval::univariate_fraction(&a, &b, var)
            {
                return Some(reduce_by_denom(numer, &denom));
            }
            if let Some((a, b)) = single_sqrt_square_args(left, right, var)
                && let Some((numer, denom)) = rational_eval::univariate_fraction(&a, &b, var)
            {
                return Some(reduce_by_denom(numer, &denom));
            }
            if let Some(numer) = super::interval_roots::single_abs_branch_product(left, right, var)
            {
                return Some(numer);
            }
            if let Some(numer) =
                super::exp_subst_common::factored_sqrt_branch_product(left, right, var)
            {
                return Some(numer);
            }
            if let Some(numer) =
                super::exp_subst_common::factored_log_branch_product(left, right, var)
            {
                return Some(numer);
            }
        }
    }
    None
}

// Cancel shared denominator factors so removable poles cannot inflate Sturm root counts.
fn reduce_by_denom(numer: UniPoly, denom: &UniPoly) -> UniPoly {
    if numer.is_zero() || denom.degree().is_none_or(|d| d == 0) {
        return numer;
    }
    let Ok(g) = numer.checked_gcd(denom) else {
        return numer;
    };
    if g.degree().is_none_or(|d| d == 0) {
        return numer;
    }
    match numer.checked_div_rem(&g) {
        Ok((q, r)) if r.is_zero() => q,
        _ => numer,
    }
}

fn single_sqrt_square_args(left: &Expr, right: &Expr, var: &SymbolId) -> Option<(Expr, Expr)> {
    use crate::ast::FuncKind;
    match (left, right) {
        (Expr::Func(FuncKind::Sqrt, a), other) | (other, Expr::Func(FuncKind::Sqrt, a))
            if a.len() == 1 && a[0].free_symbols().contains(var) =>
        {
            Some((a[0].clone(), Expr::pow(other.clone(), Expr::int(2))))
        }
        _ => None,
    }
}

fn injective_log_args(left: &Expr, right: &Expr, var: &SymbolId) -> Option<(Expr, Expr)> {
    let mut base: Option<Option<Expr>> = None;
    let mut lhs_pos = Vec::new();
    let mut lhs_neg = Vec::new();
    collect_log_terms(left, 1, var, &mut base, &mut lhs_pos, &mut lhs_neg)?;
    collect_log_terms(right, -1, var, &mut base, &mut lhs_pos, &mut lhs_neg)?;
    base?;
    let prod = |mut items: Vec<Expr>| match items.len() {
        0 => Expr::int(1),
        1 => items.remove(0),
        _ => Expr::mul(items),
    };
    Some((prod(lhs_pos), prod(lhs_neg)))
}

fn collect_log_terms(
    expr: &Expr,
    sign: i32,
    var: &SymbolId,
    base: &mut Option<Option<Expr>>,
    pos: &mut Vec<Expr>,
    neg: &mut Vec<Expr>,
) -> Option<()> {
    use crate::ast::FuncKind;
    match expr {
        Expr::Add(items) => {
            for item in items {
                collect_log_terms(item, sign, var, base, pos, neg)?;
            }
            Some(())
        }
        Expr::Mul(items)
            if items.len() == 2
                && matches!(&items[0], Expr::Int(v) if *v == crate::num::Int::from_i64(-1)) =>
        {
            collect_log_terms(&items[1], -sign, var, base, pos, neg)
        }
        Expr::Func(FuncKind::Ln, a) if a.len() == 1 => {
            match base {
                None => *base = Some(None),
                Some(None) => {}
                _ => return None,
            }
            if sign > 0 {
                pos.push(a[0].clone());
            } else {
                neg.push(a[0].clone());
            }
            Some(())
        }
        Expr::Func(FuncKind::Log10, a) if a.len() == 1 => {
            let ten = Expr::int(10);
            match base {
                None => *base = Some(Some(ten)),
                Some(Some(b)) if eval::equivalent(b, &ten) => {}
                _ => return None,
            }
            if sign > 0 {
                pos.push(a[0].clone());
            } else {
                neg.push(a[0].clone());
            }
            Some(())
        }
        Expr::Func(FuncKind::Log, a) if a.len() == 2 && !a[1].free_symbols().contains(var) => {
            match base {
                None => *base = Some(Some(a[1].clone())),
                Some(Some(b)) if eval::equivalent(b, &a[1]) => {}
                _ => return None,
            }
            if sign > 0 {
                pos.push(a[0].clone());
            } else {
                neg.push(a[0].clone());
            }
            Some(())
        }
        _ => None,
    }
}

fn distinct_root_count<'a>(
    ctx: &VerificationContext<'_>,
    var: &SymbolId,
    numer: &UniPoly,
    candidates: impl Iterator<Item = &'a Expr>,
) -> usize {
    let candidates: Vec<_> = candidates.collect();
    if candidates
        .iter()
        .any(|e| super::root_check::radical_remainder(numer, e).is_some())
    {
        return isolated_count(numer, &candidates);
    }
    let mut numeric: Vec<QuadSurd> = Vec::new();
    let mut symbolic: Vec<&Expr> = Vec::new();
    for candidate in candidates {
        if let Some(value) = exact_eval::constant_expr_value(candidate) {
            if numer.eval_surd(&value).is_ok_and(|value| value.is_zero())
                && !numeric.contains(&value)
                && !symbolic
                    .iter()
                    .any(|existing| eval::equivalent(existing, &value.to_expr()))
            {
                numeric.push(value);
            }
        } else if domain_check::substituted_residual_is_zero(ctx.original_problem, var, candidate)
            && !numeric
                .iter()
                .any(|existing| eval::equivalent(&existing.to_expr(), candidate))
            && !symbolic
                .iter()
                .any(|existing| eval::equivalent(existing, candidate))
        {
            symbolic.push(candidate);
        }
    }
    numeric.len() + symbolic.len()
}

// Count a higher radical only after certifying a disjoint isolating interval.
fn isolated_count(numer: &UniPoly, candidates: &[&Expr]) -> usize {
    let mut seen = Vec::new();
    for candidate in candidates {
        if !exact_eval::constant_expr_value(candidate)
            .is_some_and(|v| numer.eval_surd(&v).is_ok_and(|r| r.is_zero()))
            && super::root_check::radical_remainder(numer, candidate) != Some(true)
        {
            continue;
        }
        if let Some((lo, hi)) = super::rat_interval::rat_interval(candidate, 0)
            && seen.iter().all(|(a, b)| &lo > b || &hi < a)
        {
            seen.push((lo, hi));
        }
    }
    seen.len()
}
