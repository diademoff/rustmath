//! Verified stepwise arithmetic chains for textual calculation details.

use std::collections::BTreeMap;

use crate::ast::{Expr, FuncKind, SymbolId};
use crate::num::{Int, Rat};

use super::poly_extract::rat_expr;

const MAX_STEPS: usize = 32;

/// Builds a substitution and arithmetic chain ending at `final_value`.
pub(crate) fn subst_eval_chain(
    formula: &Expr,
    bindings: &BTreeMap<SymbolId, Expr>,
    final_value: &Expr,
) -> Vec<Expr> {
    let mut chain = vec![formula.clone()];
    let substituted = substitute(formula, bindings);
    push_if_new(&mut chain, substituted);
    reduce_into(&mut chain, final_value);
    chain
}

/// Builds an arithmetic chain for an expression without named bindings.
pub(crate) fn arith_eval_chain(expr: &Expr, final_value: &Expr) -> Vec<Expr> {
    let mut chain = vec![expr.clone()];
    reduce_into(&mut chain, final_value);
    chain
}

fn reduce_into(chain: &mut Vec<Expr>, final_value: &Expr) {
    for _ in 0..MAX_STEPS {
        let Some(current) = chain.last() else {
            break;
        };
        let next = step_a(current)
            .or_else(|| step_b(current))
            .or_else(|| step_c(current))
            .or_else(|| step_d(current, final_value));
        let Some(next) = next else {
            break;
        };
        if !push_if_new(chain, next) {
            break;
        }
    }
    finish(chain, final_value);
}

fn push_if_new(chain: &mut Vec<Expr>, candidate: Expr) -> bool {
    let Some(last) = chain.last_mut() else {
        chain.push(candidate);
        return true;
    };
    if *last == candidate {
        return false;
    }
    if same_display(last, &candidate) {
        *last = candidate;
        return true;
    }
    if chain
        .iter()
        .any(|existing| same_display(existing, &candidate))
    {
        return false;
    }
    chain.push(candidate);
    true
}

fn finish(chain: &mut Vec<Expr>, final_value: &Expr) {
    let Some(last) = chain.last_mut() else {
        chain.push(final_value.clone());
        return;
    };
    if *last == *final_value {
        return;
    }
    if same_display(last, final_value) {
        *last = final_value.clone();
        return;
    }
    chain.push(final_value.clone());
}

fn same_display(left: &Expr, right: &Expr) -> bool {
    crate::display_ast::expr_to_display(left) == crate::display_ast::expr_to_display(right)
}

/// Level A: powers of closed rationals and perfect square roots.
fn step_a(expr: &Expr) -> Option<Expr> {
    match expr {
        Expr::Pow(base, exponent) => {
            if let (Some(base_value), Some(power)) = (as_rat(base), as_positive_power(exponent))
                && let Ok(value) = base_value.checked_pow(power)
            {
                return Some(rat_expr(&value));
            }
        }
        Expr::Func(FuncKind::Sqrt, args) => {
            if let [radicand] = args.as_slice()
                && let Some(value) = as_rat(radicand)
                && !value.is_negative()
                && let Ok(Some(root)) = value.checked_exact_sqrt()
            {
                return Some(rat_expr(&root));
            }
        }
        _ => {}
    }
    map_expr(expr, step_a)
}

/// Level B: products of closed rationals, including unary minus folding.
fn step_b(expr: &Expr) -> Option<Expr> {
    if let Expr::Mul(items) = expr
        && !items.is_empty()
        && let Some(product) = rational_product(items)
    {
        return Some(rat_expr(&product));
    }
    map_expr(expr, step_b)
}

/// Level C: sums of closed rationals inside numerators or at the top level.
fn step_c(expr: &Expr) -> Option<Expr> {
    if let Expr::Add(items) = expr
        && !items.is_empty()
        && items.iter().all(|item| as_rat(item).is_some())
    {
        return rational_sum(items);
    }
    map_expr(expr, step_c)
}

/// Level D: reduce the remaining form to the exact final value.
fn step_d(expr: &Expr, final_value: &Expr) -> Option<Expr> {
    (!same_display(expr, final_value) && *expr != *final_value).then(|| final_value.clone())
}

fn as_positive_power(exponent: &Expr) -> Option<i32> {
    match exponent {
        Expr::Int(value) if value.is_positive() => {
            value.to_i64().and_then(|power| i32::try_from(power).ok())
        }
        _ => None,
    }
}

fn as_rat(expr: &Expr) -> Option<Rat> {
    match expr {
        Expr::Int(value) => Some(Rat::from_int(value.clone())),
        Expr::Rat(value) => Some(value.clone()),
        _ => None,
    }
}

fn rational_product(items: &[Expr]) -> Option<Rat> {
    items.iter().try_fold(Rat::one(), |total, item| {
        total.checked_mul(&as_rat(item)?).ok()
    })
}

fn rational_sum(items: &[Expr]) -> Option<Expr> {
    let values: Vec<Rat> = items.iter().filter_map(as_rat).collect();
    if values.len() != items.len() {
        return None;
    }
    let denominator = common_denominator(&values)?;
    let denominator_value = Rat::from_int(denominator.clone());
    let numerator = values.iter().try_fold(Rat::zero(), |total, value| {
        let scaled = value.checked_mul(&denominator_value).ok()?;
        total.checked_add(&scaled).ok()
    })?;
    if denominator.is_one() {
        return Some(rat_expr(&numerator));
    }
    Some(Expr::mul(vec![
        rat_expr(&numerator),
        Expr::pow(rat_expr(&denominator_value), Expr::int(-1)),
    ]))
}

fn common_denominator(values: &[Rat]) -> Option<Int> {
    values.iter().try_fold(Int::one(), |total, value| {
        let denom = value.denom();
        let gcd = total.gcd(&denom);
        let reduced = total.checked_div_exact(&gcd).ok().flatten()?;
        reduced.checked_mul(&denom).ok()
    })
}

fn map_expr(expr: &Expr, f: fn(&Expr) -> Option<Expr>) -> Option<Expr> {
    match expr {
        Expr::Pow(base, exponent) => {
            if let Some(next) = f(base) {
                return Some(Expr::pow(next, exponent.as_ref().clone()));
            }
            f(exponent).map(|next| Expr::pow(base.as_ref().clone(), next))
        }
        Expr::Mul(items) => map_sequence(items, f).map(Expr::Mul),
        Expr::Add(items) => map_sequence(items, f).map(Expr::Add),
        Expr::Func(kind, args) => map_sequence(args, f).map(|next| Expr::Func(*kind, next)),
        Expr::Rel(op, left, right) => {
            if let Some(next) = f(left) {
                return Some(Expr::rel(*op, next, right.as_ref().clone()));
            }
            f(right).map(|next| Expr::rel(*op, left.as_ref().clone(), next))
        }
        _ => None,
    }
}

fn map_sequence(items: &[Expr], f: fn(&Expr) -> Option<Expr>) -> Option<Vec<Expr>> {
    items.iter().enumerate().find_map(|(index, item)| {
        f(item).map(|next| {
            let mut updated = items.to_vec();
            updated[index] = next;
            updated
        })
    })
}

fn substitute(expr: &Expr, bindings: &BTreeMap<SymbolId, Expr>) -> Expr {
    match expr {
        Expr::Symbol(symbol) => bindings
            .get(symbol)
            .cloned()
            .unwrap_or_else(|| expr.clone()),
        Expr::Pow(base, exponent) => {
            Expr::pow(substitute(base, bindings), substitute(exponent, bindings))
        }
        Expr::Mul(items) => Expr::mul(substituted_sequence(items, bindings)),
        Expr::Add(items) => Expr::add(substituted_sequence(items, bindings)),
        Expr::Func(kind, args) => Expr::Func(*kind, substituted_sequence(args, bindings)),
        Expr::Rel(op, left, right) => {
            Expr::rel(*op, substitute(left, bindings), substitute(right, bindings))
        }
        _ => expr.clone(),
    }
}

fn substituted_sequence(items: &[Expr], bindings: &BTreeMap<SymbolId, Expr>) -> Vec<Expr> {
    items
        .iter()
        .map(|item| substitute(item, bindings))
        .collect()
}

#[cfg(test)]
#[allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]
mod tests {
    use super::*;

    #[test]
    fn discriminant_chain_reduces_stepwise() {
        let formula = Expr::add(vec![
            Expr::pow(Expr::sym("b"), Expr::int(2)),
            Expr::mul(vec![Expr::int(-4), Expr::sym("a"), Expr::sym("c")]),
        ]);
        let bindings = BTreeMap::from([
            (SymbolId::new("a"), Expr::int(1)),
            (SymbolId::new("b"), Expr::int(-5)),
            (SymbolId::new("c"), Expr::int(6)),
        ]);
        let chain = subst_eval_chain(&formula, &bindings, &Expr::int(1));
        assert!(chain.len() >= 4);
        assert_eq!(chain.last(), Some(&Expr::int(1)));
    }

    #[test]
    fn arithmetic_chain_reduces_half_sum() {
        let expr = Expr::add(vec![
            Expr::rat(5, 2),
            Expr::func(FuncKind::Sqrt, vec![Expr::rat(1, 4)]),
        ]);
        let chain = arith_eval_chain(&expr, &Expr::int(3));
        assert_eq!(chain.last(), Some(&Expr::int(3)));
        assert!(chain.len() >= 3);
    }
}
