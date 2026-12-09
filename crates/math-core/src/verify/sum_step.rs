//! Independent finite-sum step verifier.
//!
//! Finite integer bounds are expanded exactly; symbolic bounds are licensed by
//! recursive base-case + finite-difference induction over the full step expressions.

use crate::ast::{Confidence, Expr, MAX_FINITE_SUM_DIRECT, Step, SymbolId, VerifyFailure};

use super::domain_check::substitute_expr;
use super::m4_support::{gate, int_value, same};
use super::obligations::VerificationContext;

type Check = Result<Confidence, VerifyFailure>;

/// Entry point for `Obligation::SumStep`.
pub(super) fn check_sum_step(_ctx: &VerificationContext<'_>, step: &Step) -> Check {
    gate(sum_step(step), step)
}

fn sum_step(step: &Step) -> Check {
    if matches!(step.before, Expr::Rel(..)) || matches!(step.after, Expr::Rel(..)) {
        return Err(VerifyFailure::SeriesMismatch);
    }
    if !contains_sum(&step.before) && !contains_sum(&step.after) {
        return Err(VerifyFailure::SeriesMismatch);
    }
    if let Some(result) = concrete_telescope_step(&step.before, &step.after) {
        return result;
    }
    if let (Some(before), Some(after)) = (
        expand_finite(&step.before, 0),
        expand_finite(&step.after, 0),
    ) {
        return if same(&before, &after) {
            Ok(Confidence::Proved)
        } else {
            Err(VerifyFailure::SeriesMismatch)
        };
    }
    symbolic(&step.before, &step.after)
}

fn concrete_telescope_step(before: &Expr, after: &Expr) -> Option<Check> {
    let Expr::Sum {
        body: b_body,
        var: b_var,
        lower: b_lo,
        upper: b_hi,
    } = before
    else {
        return None;
    };
    let (Some(lo), Some(hi)) = (int_value(b_lo), int_value(b_hi)) else {
        return None;
    };
    if hi < lo {
        return None;
    }
    if let Expr::Sum {
        body: a_body,
        var: a_var,
        lower: a_lo,
        upper: a_hi,
    } = after
        && b_var == a_var
        && int_value(a_lo) == Some(lo)
        && int_value(a_hi) == Some(hi)
        && super::series_sums::summands_equivalent_on_range(b_body, a_body, b_var, lo, hi)
    {
        return Some(Ok(Confidence::Proved));
    }
    if !contains_sum(after)
        && let Some(boundary) =
            super::series_sums::concrete_telescope_boundary(b_body, b_var, lo, hi)
        && super::series_sums::same_with_const_sqrts(&boundary, after)
    {
        return Some(Ok(Confidence::Proved));
    }
    None
}

fn symbolic(before: &Expr, after: &Expr) -> Check {
    let (index, lower) = symbolic_bounds(before, after).ok_or(VerifyFailure::SeriesMismatch)?;
    if let (Some(base_l), Some(base_r), Some(delta_l), Some(delta_r)) = (
        sum_base(before, &index, &lower, 0),
        sum_base(after, &index, &lower, 0),
        sum_delta(before, &index, 0),
        sum_delta(after, &index, 0),
    ) && same(&base_l, &base_r)
        && same(&delta_l, &delta_r)
    {
        return Ok(Confidence::Proved);
    }
    if let Expr::Sum {
        body,
        var,
        lower: lo,
        upper,
    } = before
        && !contains_sum(after)
        && matches!(upper.as_ref(), Expr::Symbol(sym) if sym == &index)
        && let Some(geom) = geometric_claim(body, var, lo, &index)
        && same(&geom, after)
    {
        return Ok(Confidence::Proved);
    }
    Err(VerifyFailure::SeriesMismatch)
}

/// Requires every `Sum` in `before`/`after` to share one symbolic upper bound and lower bound.
fn symbolic_bounds(before: &Expr, after: &Expr) -> Option<(SymbolId, Expr)> {
    let mut bounds: Option<(SymbolId, Expr)> = None;
    collect_bounds(before, &mut bounds)?;
    collect_bounds(after, &mut bounds)?;
    bounds
}

fn collect_bounds(expr: &Expr, acc: &mut Option<(SymbolId, Expr)>) -> Option<()> {
    match expr {
        Expr::Sum {
            body, lower, upper, ..
        } => {
            if contains_sum(body) || contains_sum(lower) || contains_sum(upper) {
                return None;
            }
            let Expr::Symbol(index) = upper.as_ref() else {
                return None;
            };
            int_value(lower)?;
            match acc {
                Some((seen_idx, seen_lo)) if seen_idx == index && same(seen_lo, lower) => {}
                Some(_) => return None,
                None => *acc = Some((index.clone(), lower.as_ref().clone())),
            }
            Some(())
        }
        Expr::Add(items) | Expr::Mul(items) => {
            for item in items {
                collect_bounds(item, acc)?;
            }
            Some(())
        }
        Expr::Pow(base, exp) => {
            collect_bounds(base, acc)?;
            collect_bounds(exp, acc)
        }
        Expr::Func(_, args) => {
            for arg in args {
                collect_bounds(arg, acc)?;
            }
            Some(())
        }
        other if contains_sum(other) => None,
        _ => Some(()),
    }
}

/// Evaluates `expr` at `index = lower`, collapsing each `Sum_{k=lower}^index f(k)` to `f(lower)`.
fn sum_base(expr: &Expr, index: &SymbolId, lower: &Expr, depth: usize) -> Option<Expr> {
    if depth > 64 {
        return None;
    }
    match expr {
        Expr::Sum { body, var, .. } => Some(substitute_expr(body, var, lower)),
        Expr::Add(items) => Some(Expr::Add(
            items
                .iter()
                .map(|i| sum_base(i, index, lower, depth + 1))
                .collect::<Option<Vec<_>>>()?,
        )),
        Expr::Mul(items) => Some(Expr::Mul(
            items
                .iter()
                .map(|i| sum_base(i, index, lower, depth + 1))
                .collect::<Option<Vec<_>>>()?,
        )),
        Expr::Pow(base, exp) => Some(Expr::pow(
            sum_base(base, index, lower, depth + 1)?,
            sum_base(exp, index, lower, depth + 1)?,
        )),
        Expr::Func(kind, args) => Some(Expr::func(
            *kind,
            args.iter()
                .map(|a| sum_base(a, index, lower, depth + 1))
                .collect::<Option<Vec<_>>>()?,
        )),
        other if !contains_sum(other) => Some(substitute_expr(other, index, lower)),
        _ => None,
    }
}

/// Computes exact finite difference `E(index) - E(index - 1)` linearly across sums.
fn sum_delta(expr: &Expr, index: &SymbolId, depth: usize) -> Option<Expr> {
    if depth > 64 {
        return None;
    }
    if !contains_sum(expr) {
        let prev = Expr::add(vec![Expr::Symbol(index.clone()), Expr::int(-1)]);
        let shifted = substitute_expr(expr, index, &prev);
        return Some(Expr::add(vec![
            expr.clone(),
            Expr::mul(vec![Expr::int(-1), shifted]),
        ]));
    }
    match expr {
        Expr::Sum { body, var, .. } => {
            Some(substitute_expr(body, var, &Expr::Symbol(index.clone())))
        }
        Expr::Add(items) => Some(Expr::Add(
            items
                .iter()
                .map(|i| sum_delta(i, index, depth + 1))
                .collect::<Option<Vec<_>>>()?,
        )),
        Expr::Mul(items) => {
            let mut sum_pos = None;
            for (pos, item) in items.iter().enumerate() {
                if contains_sum(item) {
                    if sum_pos.is_some() {
                        return None;
                    }
                    sum_pos = Some(pos);
                } else if item.free_symbols().contains(index) {
                    return None;
                }
            }
            let pos = sum_pos?;
            let mut out = items.clone();
            out[pos] = sum_delta(&items[pos], index, depth + 1)?;
            Some(Expr::Mul(out))
        }
        _ => None,
    }
}

fn geometric_claim(body: &Expr, var: &SymbolId, lower: &Expr, index: &SymbolId) -> Option<Expr> {
    let ratio = super::series_verify::constant_ratio(body, var, &Expr::int(0))?;
    if same(&ratio, &Expr::int(1)) {
        return None;
    }
    let first = substitute_expr(body, var, lower);
    let count = Expr::add(vec![
        Expr::Symbol(index.clone()),
        Expr::int(1),
        Expr::mul(vec![Expr::int(-1), lower.clone()]),
    ]);
    let numer = Expr::add(vec![
        Expr::int(1),
        Expr::mul(vec![Expr::int(-1), Expr::pow(ratio.clone(), count)]),
    ]);
    let denom = Expr::add(vec![Expr::int(1), Expr::mul(vec![Expr::int(-1), ratio])]);
    Some(Expr::mul(vec![
        first,
        numer,
        Expr::pow(denom, Expr::int(-1)),
    ]))
}

fn contains_sum(expr: &Expr) -> bool {
    matches!(expr, Expr::Sum { .. }) || expr.any_child(contains_sum)
}

fn expand_finite(expr: &Expr, depth: usize) -> Option<Expr> {
    if depth > 64 {
        return None;
    }
    match expr {
        Expr::Sum {
            body,
            var,
            lower,
            upper,
        } => {
            let lo = int_value(lower)?;
            let hi = int_value(upper)?;
            if hi < lo || hi.checked_sub(lo)? > MAX_FINITE_SUM_DIRECT {
                return None;
            }
            let mut terms = Vec::new();
            for value in lo..=hi {
                let term = substitute_expr(body, var, &Expr::int(value));
                terms.push(expand_finite(&term, depth + 1)?);
            }
            add_terms(terms)
        }
        Expr::Pow(base, exp) => Some(Expr::pow(
            expand_finite(base, depth + 1)?,
            expand_finite(exp, depth + 1)?,
        )),
        Expr::Mul(items) => Some(Expr::Mul(
            items
                .iter()
                .map(|i| expand_finite(i, depth + 1))
                .collect::<Option<Vec<_>>>()?,
        )),
        Expr::Add(items) => add_terms(
            items
                .iter()
                .map(|i| expand_finite(i, depth + 1))
                .collect::<Option<Vec<_>>>()?,
        ),
        Expr::Func(kind, args) => Some(Expr::func(
            *kind,
            args.iter()
                .map(|a| expand_finite(a, depth + 1))
                .collect::<Option<Vec<_>>>()?,
        )),
        other if !contains_sum(other) => Some(other.clone()),
        _ => None,
    }
}

pub(super) fn add_terms_flat(terms: Vec<Expr>) -> Option<Expr> {
    add_terms(terms)
}

fn add_terms(terms: Vec<Expr>) -> Option<Expr> {
    let mut constant = super::eval::zero_surd();
    let mut rest = Vec::new();
    for term in terms {
        if let Some(value) = super::eval::constant_value(&term) {
            constant = constant.checked_add(&value).ok()?;
        } else {
            rest.push(term);
        }
    }
    if !constant.is_zero() {
        rest.push(constant.to_expr());
    }
    Some(Expr::add(rest))
}
