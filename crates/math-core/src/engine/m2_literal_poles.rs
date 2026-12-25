//! Target-pole branch splitting for 1-root and 2-root parametric rational equations.
#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use crate::ast::{
    Answer, BaseSet, Condition, Constraint, Expr, Obligation, RelOp, Root, SymbolId, Unsupported,
};
use crate::poly::multivar::MultiPoly;

use super::parametric_helpers::Branch;

/// Splits parametric branches on target-dependent denominator guards so no
/// candidate root can silently hit an excluded pole.
pub(super) fn split_target_pole_branches(
    branches: Vec<Branch>,
    var: &SymbolId,
    guards: &[Constraint],
) -> Result<Option<Vec<Branch>>, Unsupported> {
    let target_guards: Vec<&Expr> = guards
        .iter()
        .filter_map(|guard| match guard {
            Constraint::NonZero(expr) if expr.free_symbols().contains(var) => Some(expr),
            _ => None,
        })
        .collect();
    if target_guards.is_empty() {
        return Ok(Some(branches));
    }
    let mut out = Vec::new();
    for branch in branches {
        let Some(split) = split_one_branch(branch, var, guards, &target_guards, 0)? else {
            return Ok(None);
        };
        out.extend(split);
        if out.len() > crate::ast::MAX_CONDITIONAL_BRANCHES {
            return Ok(None);
        }
    }
    Ok(Some(out))
}

fn split_one_branch(
    branch: Branch,
    var: &SymbolId,
    guards: &[Constraint],
    target_guards: &[&Expr],
    depth: usize,
) -> Result<Option<Vec<Branch>>, Unsupported> {
    if depth > 8 {
        return Ok(None);
    }
    let Answer::RootSet {
        ref roots,
        completeness,
    } = branch.answer
    else {
        return Ok(Some(vec![branch]));
    };
    if roots.is_empty() || roots.len() > 2 {
        return Ok(None);
    }
    let branch_constraints = branch_nonzero_constraints(&branch, guards);
    let zeros = branch_zero_polys(&branch);
    let zero_subs = linear_zero_bindings(&zeros);
    let reduced_constraints = specialize_nonzero(&branch_constraints, &zero_subs);
    for (root_idx, root) in roots.iter().enumerate() {
        let mut sub = BTreeMap::new();
        sub.insert(var.clone(), root.expr.clone());
        for guard in target_guards {
            match eval_root_guard(guard, &sub, &zero_subs, &reduced_constraints, &zeros)? {
                GuardVerdict::Ok => {}
                GuardVerdict::Unsupported => return Ok(None),
                GuardVerdict::HitPole => {
                    let dropped = drop_root_branch(&branch, roots, root_idx, completeness);
                    return split_one_branch(dropped, var, guards, target_guards, depth + 1);
                }
                GuardVerdict::Split(num_expr) => {
                    let mut neq_branch = branch.clone();
                    neq_branch.condition =
                        add_guard(&branch.condition, RelOp::Neq, num_expr.clone())?;
                    let mut eq_branch = drop_root_branch(&branch, roots, root_idx, completeness);
                    eq_branch.condition = add_guard(&branch.condition, RelOp::Eq, num_expr)?;
                    let Some(mut out) =
                        split_one_branch(neq_branch, var, guards, target_guards, depth + 1)?
                    else {
                        return Ok(None);
                    };
                    let Some(eq_out) =
                        split_one_branch(eq_branch, var, guards, target_guards, depth + 1)?
                    else {
                        return Ok(None);
                    };
                    out.extend(eq_out);
                    return Ok((out.len() <= crate::ast::MAX_CONDITIONAL_BRANCHES).then_some(out));
                }
            }
        }
    }
    Ok(Some(vec![branch]))
}

enum GuardVerdict {
    Ok,
    HitPole,
    Split(Expr),
    Unsupported,
}

fn eval_root_guard(
    guard: &Expr,
    sub: &BTreeMap<SymbolId, Expr>,
    zero_subs: &BTreeMap<SymbolId, Expr>,
    reduced_constraints: &[Constraint],
    zeros: &[MultiPoly],
) -> Result<GuardVerdict, Unsupported> {
    let substituted = crate::canon::canon(&super::parametric_helpers::substitute_into(guard, sub))?;
    let substituted = if zero_subs.is_empty() {
        substituted
    } else {
        crate::canon::canon(&super::parametric_helpers::substitute_into(
            &substituted,
            zero_subs,
        ))?
    };
    let Some((num, _den)) = super::multivar_rat::extract_fraction(&substituted)? else {
        return Ok(
            if super::parametric_guards::expr_provably_nonzero(&substituted, reduced_constraints) {
                GuardVerdict::Ok
            } else {
                GuardVerdict::Unsupported
            },
        );
    };
    let num = strip_nonzero_factors(num, reduced_constraints);
    let num = super::parametric_guards::perfect_square_poly(&num)
        .map(|(q, _)| q)
        .unwrap_or(num);
    if num.is_zero() || zero_mod(&num, zeros) {
        return Ok(GuardVerdict::HitPole);
    }
    if num.as_constant().is_some()
        || divides_known_nonzero(&num, reduced_constraints)
        || is_definite_nonzero_poly(&num, reduced_constraints)
    {
        return Ok(GuardVerdict::Ok);
    }
    let num_expr = crate::canon::canon(&first_split_factor(&num).to_expr())?;
    if super::parametric_guards::expr_provably_nonzero(&num_expr, reduced_constraints) {
        return Ok(GuardVerdict::Ok);
    }
    Ok(GuardVerdict::Split(num_expr))
}

fn first_split_factor(poly: &MultiPoly) -> MultiPoly {
    let expr = poly.to_expr();
    let syms = expr.free_symbols();
    if syms.len() != 1 {
        return poly.clone();
    }
    let Some(sym) = syms.into_iter().next() else {
        return poly.clone();
    };
    let Ok(Some(uni)) = crate::poly::unipoly::UniPoly::from_expr(&expr, &sym) else {
        return poly.clone();
    };
    if uni.degree().is_none_or(|d| d < 2) {
        return poly.clone();
    }
    let Ok(factored) = crate::poly::factor::factor_unipoly(&uni) else {
        return poly.clone();
    };
    factored
        .factors
        .iter()
        .min_by_key(|f| f.poly.degree().unwrap_or(usize::MAX))
        .and_then(|f| MultiPoly::from_expr(&f.poly.to_expr(&sym)).ok().flatten())
        .filter(|p| !p.is_zero() && p.as_constant().is_none())
        .unwrap_or_else(|| poly.clone())
}

fn drop_root_branch(
    branch: &Branch,
    roots: &[Root],
    drop_idx: usize,
    completeness: crate::ast::Completeness,
) -> Branch {
    let remaining: Vec<Root> = roots
        .iter()
        .enumerate()
        .filter(|&(i, _)| i != drop_idx)
        .map(|(_, r)| r.clone())
        .collect();
    if remaining.is_empty() {
        Branch {
            condition: branch.condition.clone(),
            answer: Answer::NoSolution {
                base_set: BaseSet::Real,
            },
            obligation: Obligation::NoSolutionProof,
        }
    } else {
        Branch {
            condition: branch.condition.clone(),
            answer: Answer::RootSet {
                roots: remaining,
                completeness,
            },
            obligation: branch.obligation.clone(),
        }
    }
}

fn strip_nonzero_factors(mut poly: MultiPoly, constraints: &[Constraint]) -> MultiPoly {
    let knowns: Vec<MultiPoly> = constraints
        .iter()
        .filter_map(|c| match c {
            Constraint::NonZero(e) | Constraint::Positive(e) | Constraint::Negative(e) => {
                MultiPoly::from_expr(e)
                    .ok()
                    .flatten()
                    .filter(|p| !p.is_zero() && p.as_constant().is_none())
            }
            _ => None,
        })
        .collect();
    for _ in 0..16 {
        let Some(next) = knowns
            .iter()
            .find_map(|known| poly.exact_div_by(known).ok().flatten())
        else {
            break;
        };
        poly = next;
    }
    poly
}

fn divides_known_nonzero(poly: &MultiPoly, constraints: &[Constraint]) -> bool {
    constraints.iter().any(|c| match c {
        Constraint::NonZero(e) | Constraint::Positive(e) | Constraint::Negative(e) => {
            MultiPoly::from_expr(e)
                .ok()
                .flatten()
                .is_some_and(|k| !k.is_zero() && k.exact_div_by(poly).ok().flatten().is_some())
        }
        _ => false,
    })
}

fn branch_nonzero_constraints(branch: &Branch, guards: &[Constraint]) -> Vec<Constraint> {
    let mut out = guards.to_vec();
    for guard in branch.condition.guards() {
        if matches!(guard.op(), RelOp::Neq | RelOp::Gt | RelOp::Lt) {
            out.push(Constraint::NonZero(guard.lhs().clone()));
        }
    }
    out
}

fn branch_zero_polys(branch: &Branch) -> Vec<MultiPoly> {
    branch
        .condition
        .guards()
        .iter()
        .filter(|g| g.op() == RelOp::Eq)
        .filter_map(|g| MultiPoly::from_expr(g.lhs()).ok().flatten())
        .filter(|p| !p.is_zero())
        .collect()
}

fn zero_mod(poly: &MultiPoly, zeros: &[MultiPoly]) -> bool {
    zeros
        .iter()
        .any(|z| poly.exact_div_by(z).ok().flatten().is_some())
}

fn add_guard(condition: &Condition, op: RelOp, lhs: Expr) -> Result<Condition, Unsupported> {
    let mut list: Vec<_> = condition.guards().iter().cloned().collect();
    let guard = crate::canon::interval::canonical_guard(op, lhs, Expr::int(0))?;
    list.push(guard);
    Ok(Condition::from_guards(list))
}

fn is_definite_nonzero_poly(poly: &MultiPoly, constraints: &[Constraint]) -> bool {
    let syms = poly.to_expr().free_symbols();
    if syms.len() == 1
        && let Some(sym) = syms.into_iter().next()
        && let Ok(Some(uni)) = crate::poly::unipoly::UniPoly::from_expr(&poly.to_expr(), &sym)
        && uni.degree().is_some_and(|d| d >= 2 && d % 2 == 0)
        && crate::verify::sturm_real_root_count(&uni).ok() == Some(0)
    {
        return true;
    }
    let (mut has_const, mut all_pos, mut all_neg) = (false, true, true);
    let mut even_vars = std::collections::BTreeSet::new();
    for (monomial, coeff) in poly.terms() {
        if coeff.is_zero() {
            continue;
        }
        if monomial.values().any(|exp| *exp % 2 != 0) {
            return false;
        }
        if monomial.is_empty() {
            has_const = true;
        } else if monomial.len() == 1
            && let Some(sym) = monomial.keys().next()
        {
            even_vars.insert(sym.clone());
        }
        if coeff.is_positive() {
            all_neg = false;
        } else {
            all_pos = false;
        }
    }
    if !(all_pos || all_neg) {
        return false;
    }
    if has_const {
        return true;
    }
    if even_vars.is_empty() {
        return false;
    }
    constraints.iter().any(|c| match c {
        Constraint::NonZero(e) | Constraint::Positive(e) | Constraint::Negative(e) => {
            MultiPoly::from_expr(e).ok().flatten().is_some_and(|g| {
                !g.is_zero()
                    && g.terms()
                        .keys()
                        .all(|m| m.keys().any(|s| even_vars.contains(s)))
            })
        }
        _ => false,
    })
}

fn linear_zero_bindings(zeros: &[MultiPoly]) -> BTreeMap<SymbolId, Expr> {
    let mut bindings = BTreeMap::new();
    for z in zeros {
        let syms = z.to_expr().free_symbols();
        if syms.len() != 1 {
            continue;
        }
        let Some(sym) = syms.into_iter().next() else {
            continue;
        };
        let coeffs = z.coeffs_in(&sym);
        if coeffs.keys().next_back().copied() != Some(1) {
            continue;
        }
        let (Some(a), b) = (
            coeffs.get(&1).and_then(MultiPoly::as_constant),
            coeffs
                .get(&0)
                .and_then(MultiPoly::as_constant)
                .cloned()
                .unwrap_or_else(crate::num::Rat::zero),
        ) else {
            continue;
        };
        if !a.is_zero()
            && let Ok(val) = b.neg_val().checked_div(a)
        {
            bindings.insert(sym, super::poly_extract::rat_expr(&val));
        }
    }
    bindings
}

fn specialize_nonzero(
    constraints: &[Constraint],
    subs: &BTreeMap<SymbolId, Expr>,
) -> Vec<Constraint> {
    if subs.is_empty() {
        return constraints.to_vec();
    }
    let mut out = constraints.to_vec();
    for c in constraints {
        if let Constraint::NonZero(e) | Constraint::Positive(e) | Constraint::Negative(e) = c {
            let replaced = super::parametric_helpers::substitute_into(e, subs);
            if let Ok(norm) = crate::canon::canon(&replaced) {
                out.push(Constraint::NonZero(norm));
            }
        }
    }
    out
}
