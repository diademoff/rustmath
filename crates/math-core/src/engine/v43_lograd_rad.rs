//! Core radical equation and inequality solver for `v43_lograd`:
//! direct `sqrt`/`root` comparison, affine-root substitution, and single-sqrt
//! elimination (rational, `QuadSurd`, and nested depth-2).
#![forbid(unsafe_code)]

use crate::ast::{Expr, FuncKind, MethodId, RelOp, SymbolId};
use crate::canon::canon;
use crate::canon::eval::as_rat;
use crate::num::Rat;

use super::super::poly_extract::rat_expr;
use super::dom::{RawSet, build_cells_from_crits, crit_from_expr, eval_const_f64};
use super::log::collect_endpoints;
use super::norm::{expr_same, presimplify};
use super::poly::{
    diff_expr, extract_rat_poly, flatten_add, flatten_mul, flip_op, int_from_expr, mul_expr,
    poly_all_real_crits, substitute, sum_expr, surd_or_vieta_roots,
};
use super::rad_multi::{try_bilinear_two_sqrt, try_multi_sqrt_reduce};
use super::solve_sub;

pub(super) fn has_var_rad(expr: &Expr, var: &SymbolId) -> bool {
    match expr {
        Expr::Func(FuncKind::Sqrt, a) if a.len() == 1 && a[0].free_symbols().contains(var) => true,
        Expr::Func(FuncKind::Root, a) if a.len() == 2 && a[1].free_symbols().contains(var) => true,
        Expr::Pow(b, e)
            if b.free_symbols().contains(var) && as_rat(e).is_some_and(|r| !r.is_integer()) =>
        {
            true
        }
        _ => expr.any_child(|c| has_var_rad(c, var)),
    }
}

/// Attempts radical solving routes on a 1-variable relation.
pub(super) fn try_solve_rad(
    raw_input: &Expr,
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
    depth: usize,
) -> Option<(RawSet, &'static str, MethodId)> {
    if !has_var_rad(left, var) && !has_var_rad(right, var) {
        return None;
    }
    let (rule, method) = if op == RelOp::Eq {
        (
            "ineq_find_critical_points",
            MethodId::RadicalEqIsolateSquare,
        )
    } else {
        ("ineq_radical_domain", MethodId::InequalityTranscendental)
    };
    if let Some(set) = try_direct_root_cmp(raw_input, op, left, right, var, depth) {
        return Some((set, rule, method));
    }
    if let Some(set) = try_affine_root_sub(raw_input, op, left, right, var, depth) {
        return Some((set, rule, method));
    }
    if let Some(set) = try_single_sqrt_elim(raw_input, op, left, right, var, depth) {
        return Some((set, rule, method));
    }
    if let Some(set) = try_bilinear_two_sqrt(raw_input, op, left, right, var) {
        return Some((set, rule, method));
    }
    if let Some(set) = try_multi_sqrt_reduce(raw_input, op, left, right, var, depth) {
        return Some((set, rule, method));
    }
    None
}

fn try_direct_root_cmp(
    raw_input: &Expr,
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
    depth: usize,
) -> Option<RawSet> {
    let (n, a, rhs, cur_op) = if let Some((n, a)) = unwrap_root_node(left, var) {
        (n, a, right, op)
    } else if let Some((n, a)) = unwrap_root_node(right, var) {
        (n, a, left, flip_op(op))
    } else {
        return None;
    };
    let b_pow = if let Some((n2, b)) = unwrap_root_node(rhs, var)
        && n2 == n
    {
        b
    } else if !rhs.free_symbols().contains(var) {
        if n % 2 == 0 && eval_const_f64(rhs)? < 0.0 {
            return build_cells_from_crits(raw_input, op, left, right, var, Vec::new());
        }
        canon(&Expr::pow(rhs.clone(), Expr::int(n))).ok()?
    } else {
        return None;
    };
    let (sub, _, _) = solve_sub(raw_input, cur_op, &a, &b_pow, var, depth + 1)?;
    build_cells_from_crits(raw_input, op, left, right, var, collect_endpoints(&sub))
}

fn unwrap_root_node(expr: &Expr, var: &SymbolId) -> Option<(i64, Expr)> {
    match expr {
        Expr::Func(FuncKind::Sqrt, a) if a.len() == 1 && a[0].free_symbols().contains(var) => {
            Some((2, a[0].clone()))
        }
        Expr::Func(FuncKind::Root, a) if a.len() == 2 && a[1].free_symbols().contains(var) => {
            let n = int_from_expr(&a[0]).filter(|&v| (2..=6).contains(&v))?;
            Some((n, a[1].clone()))
        }
        _ => None,
    }
}

fn try_affine_root_sub(
    raw_input: &Expr,
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
    depth: usize,
) -> Option<RawSet> {
    let mut cands = Vec::new();
    collect_linear_roots(left, var, &mut cands);
    collect_linear_roots(right, var, &mut cands);
    if cands.len() != 1 {
        return None;
    }
    let (deg, a_c, b_c) = cands.remove(0);
    let t_sym = SymbolId::new("__v43_t_rad");
    let t_e = Expr::Symbol(t_sym.clone());
    let x_sub = canon(&Expr::mul(vec![
        diff_expr(&Expr::pow(t_e, Expr::int(deg)), &rat_expr(&b_c)),
        rat_expr(&a_c.checked_recip().ok()?),
    ]))
    .ok()?;
    let lt = presimplify(&substitute(left, var, &x_sub), &t_sym);
    let rt = presimplify(&substitute(right, var, &x_sub), &t_sym);
    if (has_var_rad(&lt, &t_sym) && has_var_rad(&rt, &t_sym)) || (lt == *left && rt == *right) {
        return None;
    }
    let t_rel = Expr::rel(op, lt.clone(), rt.clone());
    let (t_set, _, _) = solve_sub(&t_rel, op, &lt, &rt, &t_sym, depth + 1)?;
    let mut x_crits = Vec::new();
    for pt in collect_endpoints(&t_set) {
        if deg % 2 == 0 && pt.approx < -1e-9 {
            continue;
        }
        if let Some(cp) = crit_from_expr(substitute(&x_sub, &t_sym, &pt.expr)) {
            x_crits.push(cp);
        }
    }
    build_cells_from_crits(raw_input, op, left, right, var, x_crits)
}

fn collect_linear_roots(expr: &Expr, var: &SymbolId, out: &mut Vec<(i64, Rat, Rat)>) {
    match expr {
        Expr::Func(FuncKind::Sqrt, a) if a.len() == 1 && a[0].free_symbols().contains(var) => {
            if let Some((k, b)) = linear_rat(&a[0], var)
                && !out
                    .iter()
                    .any(|&(d, ref ok, ref ob)| d == 2 && *ok == k && *ob == b)
            {
                out.push((2, k, b));
            }
        }
        Expr::Func(FuncKind::Root, a) if a.len() == 2 && a[1].free_symbols().contains(var) => {
            if let Some(n) = int_from_expr(&a[0]).filter(|&v| (2..=5).contains(&v))
                && let Some((k, b)) = linear_rat(&a[1], var)
                && !out
                    .iter()
                    .any(|&(d, ref ok, ref ob)| d == n && *ok == k && *ob == b)
            {
                out.push((n, k, b));
            }
        }
        _ => {}
    }
    let _ = expr.any_child(|c| {
        collect_linear_roots(c, var, out);
        false
    });
}

fn linear_rat(expr: &Expr, var: &SymbolId) -> Option<(Rat, Rat)> {
    let (n, d) = extract_rat_poly(expr, var)?;
    if d.degree() != Some(0) || n.degree() != Some(1) {
        return None;
    }
    let dc = d.coeff(0);
    Some((
        n.coeff(1).checked_div(&dc).ok()?,
        n.coeff(0).checked_div(&dc).ok()?,
    ))
}

fn try_single_sqrt_elim(
    raw_input: &Expr,
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
    depth: usize,
) -> Option<RawSet> {
    let diff = rationalize_sqrt_denoms(&diff_expr(left, right), var);
    let mut rads = Vec::new();
    collect_top_sqrts(&diff, var, &mut rads);
    if rads.len() != 1 {
        return None;
    }
    let rad = rads.remove(0);
    let (a, b) = split_linear_in_sqrt(&diff, &rad, var)?;
    let lhs_sq = Expr::pow(a, Expr::int(2));
    let rhs_sq = Expr::mul(vec![Expr::pow(b, Expr::int(2)), rad]);
    let elim = presimplify(&diff_expr(&lhs_sq, &rhs_sq), var);
    let crits = if let Some((num, den)) = extract_rat_poly(&elim, var) {
        let mut cs = poly_all_real_crits(&num)?;
        cs.extend(poly_all_real_crits(&den)?);
        cs
    } else if let Some(rs) = surd_or_vieta_roots(&elim, var) {
        rs
    } else if has_var_rad(&elim, var) {
        let (sub, _, _) = solve_sub(raw_input, RelOp::Eq, &elim, &Expr::int(0), var, depth + 1)?;
        collect_endpoints(&sub)
    } else {
        return None;
    };
    build_cells_from_crits(raw_input, op, left, right, var, crits)
}

pub(super) fn rationalize_sqrt_denoms(expr: &Expr, var: &SymbolId) -> Expr {
    match expr {
        Expr::Pow(b, e) if int_from_expr(e) == Some(-1) => {
            if let Expr::Func(FuncKind::Sqrt, a) = b.as_ref()
                && a.len() == 1
                && a[0].free_symbols().contains(var)
            {
                return Expr::mul(vec![
                    Expr::func(FuncKind::Sqrt, vec![a[0].clone()]),
                    Expr::pow(a[0].clone(), Expr::int(-1)),
                ]);
            }
            Expr::pow(rationalize_sqrt_denoms(b, var), e.as_ref().clone())
        }
        Expr::Add(xs) => Expr::add(xs.iter().map(|c| rationalize_sqrt_denoms(c, var)).collect()),
        Expr::Mul(xs) => Expr::mul(xs.iter().map(|c| rationalize_sqrt_denoms(c, var)).collect()),
        _ => expr.clone(),
    }
}

pub(super) fn collect_top_sqrts(expr: &Expr, var: &SymbolId, out: &mut Vec<Expr>) {
    if let Expr::Func(FuncKind::Sqrt, a) = expr
        && a.len() == 1
        && a[0].free_symbols().contains(var)
    {
        if !out.iter().any(|prev| expr_same(prev, &a[0], var)) {
            out.push(a[0].clone());
        }
        return;
    }
    let _ = expr.any_child(|c| {
        collect_top_sqrts(c, var, out);
        false
    });
}

fn split_linear_in_sqrt(expr: &Expr, rad: &Expr, var: &SymbolId) -> Option<(Expr, Expr)> {
    let mut terms = Vec::new();
    flatten_add(expr, &mut terms);
    let (mut a_ts, mut b_ts) = (Vec::new(), Vec::new());
    for t in terms {
        let mut fs = Vec::new();
        flatten_mul(t, &mut fs);
        let (mut saw, mut rest) = (false, Vec::new());
        for f in fs {
            if !saw
                && let Expr::Func(FuncKind::Sqrt, a) = f
                && a.len() == 1
                && expr_same(&a[0], rad, var)
            {
                saw = true;
            } else if !has_var_rad(f, var) {
                rest.push(f.clone());
            } else {
                return None;
            }
        }
        if saw {
            b_ts.push(mul_expr(rest));
        } else {
            a_ts.push(mul_expr(rest));
        }
    }
    (!b_ts.is_empty()).then(|| (sum_expr(a_ts), sum_expr(b_ts)))
}
