//! Single-atom exponential substitution `t = B^(f(x))` and two-base side
//! regrouping helpers for `v43_lograd_exp`.
#![forbid(unsafe_code)]

use crate::ast::{Expr, RelOp, SymbolId};
use crate::num::Rat;

use super::super::poly_extract::rat_expr;
use super::dom::{RawSet, build_cells_from_crits};
use super::exp::extract_exp_monomial;
use super::log::collect_endpoints;
use super::norm::{exact_const_log_ratio, expr_same, presimplify};
use super::poly::{diff_expr, exact_rat_ratio, flatten_add, neg_expr, sum_expr};
use super::solve_sub;

/// Regroups additive terms of `left - right` into two compatible-base sides.
pub(super) fn regroup_two_base_sides(
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Option<(Expr, Expr)> {
    let diff = diff_expr(left, right);
    let mut terms = Vec::new();
    flatten_add(&diff, &mut terms);
    if terms.len() < 2 {
        return None;
    }
    let mut groups: Vec<(Option<Expr>, Vec<Expr>)> = Vec::new();
    for t in terms {
        let (_, b_opt, _) = extract_exp_monomial(t, var)?;
        let idx = groups.iter().position(|(gb, _)| match (gb, &b_opt) {
            (None, None) => true,
            (Some(b1), Some(b2)) => exact_const_log_ratio(b2, b1).is_some(),
            _ => false,
        });
        match idx {
            Some(i) => groups[i].1.push(t.clone()),
            None if groups.len() < 2 => groups.push((b_opt, vec![t.clone()])),
            None => return None,
        }
    }
    if groups.len() != 2 {
        return None;
    }
    let g1 = sum_expr(groups.remove(0).1);
    let g2 = neg_expr(sum_expr(groups.remove(0).1));
    Some((g1, g2))
}

/// Single-atom substitution `t = B^(f(x))` turning combinations of `B^(k*f(x) + d)`
/// into a 1-var relation in `t > 0`.
pub(super) fn try_single_base_sub(
    raw_input: &Expr,
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
    depth: usize,
) -> Option<RawSet> {
    let mut atoms = Vec::new();
    collect_exp_atoms(left, var, &mut atoms);
    collect_exp_atoms(right, var, &mut atoms);
    let t_sym = SymbolId::new("__v43_t_exp");
    for (base, exp_f) in atoms {
        let Some(lt) = rewrite_as_exp_t(left, &base, &exp_f, var, &t_sym) else {
            continue;
        };
        let Some(rt) = rewrite_as_exp_t(right, &base, &exp_f, var, &t_sym) else {
            continue;
        };
        if lt.free_symbols().contains(var) || rt.free_symbols().contains(var) {
            continue;
        }
        let (lt, rt) = (presimplify(&lt, &t_sym), presimplify(&rt, &t_sym));
        let t_rel = Expr::rel(op, lt.clone(), rt.clone());
        let Some((t_set, _, _)) = solve_sub(&t_rel, op, &lt, &rt, &t_sym, depth + 1) else {
            continue;
        };
        let mut x_crits = Vec::new();
        for pt in collect_endpoints(&t_set) {
            if pt.approx <= 1e-12 {
                continue;
            }
            let rhs_f = if let Some(r) = exact_const_log_ratio(&pt.expr, &base) {
                rat_expr(&r)
            } else {
                Expr::log(pt.expr.clone(), base.clone())
            };
            if let Some((sub, _, _)) =
                solve_sub(raw_input, RelOp::Eq, &exp_f, &rhs_f, var, depth + 1)
            {
                x_crits.extend(collect_endpoints(&sub));
            }
        }
        if let Some(set) = build_cells_from_crits(raw_input, op, left, right, var, x_crits) {
            return Some(set);
        }
    }
    None
}

fn collect_exp_atoms(expr: &Expr, var: &SymbolId, out: &mut Vec<(Expr, Expr)>) {
    if let Some((_, Some(b), e)) = extract_exp_monomial(expr, var) {
        let stripped = strip_const_offset(&e, var);
        for cand_e in [stripped.clone(), half_expr(&stripped)] {
            if cand_e.free_symbols().contains(var)
                && !out
                    .iter()
                    .any(|(pb, pe)| expr_same(pb, &b, var) && expr_same(pe, &cand_e, var))
            {
                out.push((b.clone(), cand_e));
            }
        }
        return;
    }
    let _ = expr.any_child(|c| {
        collect_exp_atoms(c, var, out);
        false
    });
}

fn strip_const_offset(expr: &Expr, var: &SymbolId) -> Expr {
    let mut terms = Vec::new();
    flatten_add(expr, &mut terms);
    let var_terms: Vec<Expr> = terms
        .into_iter()
        .filter(|t| t.free_symbols().contains(var))
        .cloned()
        .collect();
    presimplify(&sum_expr(var_terms), var)
}

fn half_expr(e: &Expr) -> Expr {
    let half = Rat::new(crate::num::Int::one(), crate::num::Int::from_i64(2))
        .unwrap_or_else(|_| Rat::one());
    Expr::mul(vec![rat_expr(&half), e.clone()])
}

fn rewrite_as_exp_t(
    expr: &Expr,
    base: &Expr,
    exp_f: &Expr,
    var: &SymbolId,
    t_sym: &SymbolId,
) -> Option<Expr> {
    if !expr.free_symbols().contains(var) {
        return Some(expr.clone());
    }
    if let Some((c, Some(b), e)) = extract_exp_monomial(expr, var) {
        let ratio = exact_const_log_ratio(&b, base)?;
        let scaled = presimplify(&Expr::mul(vec![rat_expr(&ratio), e]), var);
        let (k, d) = affine_multiple(&scaled, exp_f, var)?;
        let t_pow = if k.is_one() {
            Expr::Symbol(t_sym.clone())
        } else {
            Expr::pow(Expr::Symbol(t_sym.clone()), rat_expr(&k))
        };
        let shift = if d == Expr::int(0) {
            Expr::int(1)
        } else {
            Expr::pow(base.clone(), d)
        };
        return Some(Expr::mul(vec![c, shift, t_pow]));
    }
    match expr {
        Expr::Add(xs) => Some(Expr::add(
            xs.iter()
                .map(|c| rewrite_as_exp_t(c, base, exp_f, var, t_sym))
                .collect::<Option<Vec<_>>>()?,
        )),
        Expr::Mul(xs) => Some(Expr::mul(
            xs.iter()
                .map(|c| rewrite_as_exp_t(c, base, exp_f, var, t_sym))
                .collect::<Option<Vec<_>>>()?,
        )),
        Expr::Pow(b, e) => Some(Expr::pow(
            rewrite_as_exp_t(b, base, exp_f, var, t_sym)?,
            rewrite_as_exp_t(e, base, exp_f, var, t_sym)?,
        )),
        Expr::Func(k, xs) => Some(Expr::func(
            *k,
            xs.iter()
                .map(|c| rewrite_as_exp_t(c, base, exp_f, var, t_sym))
                .collect::<Option<Vec<_>>>()?,
        )),
        _ => None,
    }
}

fn affine_multiple(expr: &Expr, base_f: &Expr, var: &SymbolId) -> Option<(Rat, Expr)> {
    let e_var = strip_const_offset(expr, var);
    let f_var = strip_const_offset(base_f, var);
    let k = exact_rat_ratio(&e_var, &f_var, var)?;
    let d = presimplify(
        &diff_expr(expr, &Expr::mul(vec![rat_expr(&k), base_f.clone()])),
        var,
    );
    (!d.free_symbols().contains(var)).then_some((k, d))
}
