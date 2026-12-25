//! Independent TCB completeness polynomial construction for 1- or 2-`Abs`
//! polynomial/rational equations over one variable.
#![forbid(unsafe_code)]

use crate::ast::{Expr, FuncKind, RelOp, SymbolId};
use crate::poly::unipoly::UniPoly;

/// Collects up to `max_count` distinct non-nested `Abs` arguments containing `var` (when set).
pub(super) fn collect_distinct_abs(
    expr: &Expr,
    var: Option<&SymbolId>,
    max_count: usize,
) -> Option<Vec<Expr>> {
    let mut found = Vec::new();
    if !collect_abs_rec(expr, var, max_count, &mut found) || found.is_empty() {
        return None;
    }
    if found.iter().any(has_abs) {
        return None;
    }
    Some(found)
}

fn collect_abs_rec(
    expr: &Expr,
    var: Option<&SymbolId>,
    max_count: usize,
    found: &mut Vec<Expr>,
) -> bool {
    match expr {
        Expr::Func(FuncKind::Abs, args) if args.len() == 1 => {
            if var.is_some_and(|v| !args[0].free_symbols().contains(v)) {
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
        Expr::Add(v) | Expr::Mul(v) | Expr::Func(_, v) | Expr::System(v) => {
            v.iter().all(|c| collect_abs_rec(c, var, max_count, found))
        }
        Expr::Pow(a, b) | Expr::Rel(_, a, b) => {
            collect_abs_rec(a, var, max_count, found) && collect_abs_rec(b, var, max_count, found)
        }
        _ => true,
    }
}

fn has_abs(expr: &Expr) -> bool {
    matches!(expr, Expr::Func(FuncKind::Abs, _)) || expr.any_child(has_abs)
}

pub(super) fn replace_abs(expr: &Expr, target: &Expr, replacement: &Expr) -> Expr {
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

fn normalize_monic(poly: &UniPoly) -> Option<UniPoly> {
    let lead = poly.leading_coeff()?;
    if lead.is_zero() {
        return None;
    }
    let inv = crate::num::Rat::one().checked_div(lead).ok()?;
    poly.checked_scale(&inv).ok()
}

/// Returns the deduplicated product of branch numerators across all `2^k` (`k <= 2`)
/// sign assignments of the `Abs` atoms in `left = right`.
pub(super) fn multi_abs_branch_product(
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Option<UniPoly> {
    let eq = Expr::rel(RelOp::Eq, left.clone(), right.clone());
    let args = collect_distinct_abs(&eq, Some(var), 2)?;
    let count = 1usize << args.len();
    let mut distinct: Vec<UniPoly> = Vec::new();
    for mask in 0..count {
        let mut bl = left.clone();
        let mut br = right.clone();
        for (i, arg) in args.iter().enumerate() {
            let rep = if (mask >> i) & 1 == 0 {
                arg.clone()
            } else {
                Expr::mul(vec![Expr::int(-1), arg.clone()])
            };
            bl = replace_abs(&bl, arg, &rep);
            br = replace_abs(&br, arg, &rep);
        }
        let (num, _) = super::rational_eval::univariate_fraction(&bl, &br, var)?;
        if num.is_zero() {
            return None;
        }
        if num.degree().is_none_or(|d| d == 0) {
            continue;
        }
        let norm = normalize_monic(&num)?;
        if !distinct.contains(&norm) {
            distinct.push(norm);
        }
    }
    let mut prod = UniPoly::from_coeffs(vec![crate::num::Rat::one()]).ok()?;
    for p in distinct {
        prod = prod.checked_mul(&p).ok()?;
    }
    Some(prod)
}
