//! Bounded algebraic expansion for elementary integrands such as
//! `x^2*(2*x^2 + x)^2`, `sqrt(x)*(x^2 + 1)`, `(x^2 + 1)/sqrt(x)`, and `(x + e^x)^2`.

use crate::ast::{Expr, FuncKind, MathConst, SymbolId, Unsupported};
use crate::canon::canon;

use super::integrate_parts::merge_powers;

const MAX_EXPAND_POWER: i64 = 4;
const MAX_EXPAND_TERMS: usize = 16;
const MAX_EXPAND_NODES: usize = 160;

/// Expands products and small integer powers of sums into a flat sum when the
/// result stays within the integration expansion budget and differs from input.
pub(crate) fn expand_for_integration(
    expr: &Expr,
    var: &SymbolId,
) -> Result<Option<Expr>, Unsupported> {
    if expr.node_count() > MAX_EXPAND_NODES
        || !has_expandable_structure(expr, var)
        || has_direct_power_usub(expr, var)
    {
        return Ok(None);
    }
    let Some(terms) = expand_terms(expr, 0)? else {
        return Ok(None);
    };
    if terms.len() < 2 || terms.len() > MAX_EXPAND_TERMS {
        return Ok(None);
    }
    let mut normalized = Vec::with_capacity(terms.len());
    for term in terms {
        let merged = merge_powers(&canon(&term)?)?;
        normalized.push(canon(&flatten_exp_powers(&merged))?);
    }
    let expanded = canon(&Expr::add(normalized))?;
    if expanded == *expr || expanded.node_count() > MAX_EXPAND_NODES {
        return Ok(None);
    }
    if !matches!(expanded, Expr::Add(_)) {
        return Ok(None);
    }
    Ok(Some(expanded))
}

fn has_direct_power_usub(expr: &Expr, var: &SymbolId) -> bool {
    let Expr::Mul(items) = expr else {
        return false;
    };
    for item in items {
        if let Expr::Pow(base, exp) = item
            && matches!(base.as_ref(), Expr::Add(_))
            && small_expand_power(exp).is_some()
            && let Ok((deriv, _)) = super::deriv_rules::differentiate(base, var)
            && deriv.free_symbols().contains(var)
            && let Ok(d_canon) = canon(&deriv)
            && super::integrate_usub::divide_by_derivative(expr, &d_canon, var).is_some()
        {
            return true;
        }
    }
    false
}

fn has_expandable_structure(expr: &Expr, var: &SymbolId) -> bool {
    match expr {
        Expr::Add(items) => items.iter().any(|item| has_expandable_structure(item, var)),
        Expr::Mul(items) => {
            items.len() >= 2
                && items.iter().any(|item| contains_var_sum_or_pow(item, var))
                && items.iter().any(|item| item.free_symbols().contains(var))
        }
        Expr::Pow(base, exp) => {
            matches!(base.as_ref(), Expr::Add(items) if items.len() >= 2 && items.len() <= 4)
                && base.free_symbols().contains(var)
                && small_expand_power(exp).is_some()
        }
        _ => false,
    }
}

fn contains_var_sum_or_pow(expr: &Expr, var: &SymbolId) -> bool {
    match expr {
        Expr::Add(items) => items.len() >= 2 && expr.free_symbols().contains(var),
        Expr::Pow(base, exp) => {
            matches!(base.as_ref(), Expr::Add(items) if items.len() >= 2 && items.len() <= 4)
                && base.free_symbols().contains(var)
                && small_expand_power(exp).is_some()
        }
        _ => false,
    }
}

fn small_expand_power(exp: &Expr) -> Option<usize> {
    let Expr::Int(v) = exp else {
        return None;
    };
    let n = v.to_i64()?;
    if (2..=MAX_EXPAND_POWER).contains(&n) {
        usize::try_from(n).ok()
    } else {
        None
    }
}

fn expand_terms(expr: &Expr, depth: usize) -> Result<Option<Vec<Expr>>, Unsupported> {
    if depth > 8 {
        return Ok(None);
    }
    match expr {
        Expr::Add(items) => {
            let mut out = Vec::new();
            for item in items {
                let Some(sub) = expand_terms(item, depth + 1)? else {
                    return Ok(None);
                };
                out.extend(sub);
                if out.len() > MAX_EXPAND_TERMS {
                    return Ok(None);
                }
            }
            Ok(Some(out))
        }
        Expr::Mul(items) => {
            let mut acc = vec![Expr::int(1)];
            for item in items {
                let Some(factor_terms) = expand_terms(item, depth + 1)? else {
                    return Ok(None);
                };
                let Some(next) = multiply_term_lists(&acc, &factor_terms)? else {
                    return Ok(None);
                };
                acc = next;
            }
            Ok(Some(acc))
        }
        Expr::Pow(base, exp) => {
            if let Some(power) = small_expand_power(exp)
                && matches!(base.as_ref(), Expr::Add(_))
            {
                let Some(base_terms) = expand_terms(base, depth + 1)? else {
                    return Ok(None);
                };
                let mut acc = base_terms.clone();
                for _ in 1..power {
                    let Some(next) = multiply_term_lists(&acc, &base_terms)? else {
                        return Ok(None);
                    };
                    acc = next;
                }
                return Ok(Some(acc));
            }
            Ok(Some(vec![rewrite_sqrt_power(expr)]))
        }
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => {
            Ok(Some(vec![Expr::pow(args[0].clone(), Expr::rat(1, 2))]))
        }
        other => Ok(Some(vec![other.clone()])),
    }
}

fn flatten_exp_powers(expr: &Expr) -> Expr {
    match expr {
        Expr::Pow(base, exp) => {
            if let Expr::Pow(inner, inner_exp) = base.as_ref()
                && matches!(inner.as_ref(), Expr::Const(MathConst::E))
            {
                return Expr::pow(
                    Expr::Const(MathConst::E),
                    Expr::mul(vec![inner_exp.as_ref().clone(), exp.as_ref().clone()]),
                );
            }
            Expr::pow(flatten_exp_powers(base), flatten_exp_powers(exp))
        }
        Expr::Mul(items) => {
            let mut exps = Vec::new();
            let mut rest = Vec::new();
            for item in items {
                let item = flatten_exp_powers(item);
                if matches!(&item, Expr::Const(MathConst::E)) {
                    exps.push(Expr::int(1));
                } else if let Expr::Pow(base, power) = &item
                    && matches!(base.as_ref(), Expr::Const(MathConst::E))
                {
                    exps.push(power.as_ref().clone());
                } else {
                    rest.push(item);
                }
            }
            if exps.len() >= 2 {
                rest.push(Expr::pow(Expr::Const(MathConst::E), Expr::add(exps)));
            } else if let Some(p) = exps.pop() {
                rest.push(Expr::pow(Expr::Const(MathConst::E), p));
            }
            match rest.len() {
                0 => Expr::int(1),
                1 => rest.remove(0),
                _ => Expr::mul(rest),
            }
        }
        Expr::Add(items) => Expr::add(items.iter().map(flatten_exp_powers).collect()),
        other => other.clone(),
    }
}

fn rewrite_sqrt_power(expr: &Expr) -> Expr {
    if let Expr::Pow(base, exp) = expr
        && let Expr::Func(FuncKind::Sqrt, args) = base.as_ref()
        && args.len() == 1
        && matches!(exp.as_ref(), Expr::Int(v) if v.to_i64() == Some(-1))
    {
        return Expr::pow(args[0].clone(), Expr::rat(-1, 2));
    }
    expr.clone()
}

fn multiply_term_lists(a: &[Expr], b: &[Expr]) -> Result<Option<Vec<Expr>>, Unsupported> {
    if a.len().saturating_mul(b.len()) > MAX_EXPAND_TERMS {
        return Ok(None);
    }
    let mut out = Vec::with_capacity(a.len() * b.len());
    for left in a {
        for right in b {
            let product = if *left == Expr::int(1) {
                right.clone()
            } else if *right == Expr::int(1) {
                left.clone()
            } else {
                Expr::mul(vec![left.clone(), right.clone()])
            };
            out.push(merge_powers(&canon(&product)?)?);
        }
    }
    Ok(Some(out))
}
