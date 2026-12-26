//! Multi-radical solvers for `v43_lograd_rad`:
//! bilinear two-sqrt eliminant `P + Q*sqrt(A) + R*sqrt(B) + S*sqrt(A*B)` and
//! 3/4-sqrt equal-sum, proportional-diff, and one-constant squaring reductions.
#![forbid(unsafe_code)]

use crate::ast::{Expr, FuncKind, RelOp, SymbolId};
use crate::canon::canon_expand;

use super::dom::{RawSet, build_cells_from_crits, eval_const_f64};
use super::log::collect_endpoints;
use super::norm::{expr_same, presimplify};
use super::poly::{
    diff_expr, extract_rat_poly, flatten_add, flatten_mul, mul_expr, poly_all_real_crits, sum_expr,
};
use super::rad::{collect_top_sqrts, has_var_rad, rationalize_sqrt_denoms};
use super::solve_sub;

/// Eliminates `P + Q*sqrt(A) + R*sqrt(B) + S*sqrt(A*B) op 0` via
/// `M^2 - N^2*A = 0` (`M = (R^2 + S^2*A)*B - (P^2 + Q^2*A)`, `N = 2*(R*S*B - P*Q)`).
pub(super) fn try_bilinear_two_sqrt(
    raw_input: &Expr,
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Option<RawSet> {
    let diff = rationalize_sqrt_denoms(&diff_expr(left, right), var);
    let mut rads = Vec::new();
    collect_top_sqrts(&diff, var, &mut rads);
    if !(2..=3).contains(&rads.len()) {
        return None;
    }
    let (a, b, ab_opt) = identify_bilinear_pair(&rads, var)?;
    let (p, q, r, s) = split_bilinear_terms(&diff, &a, &b, ab_opt.as_ref(), var)?;
    let p2_q2a = Expr::add(vec![
        Expr::pow(p.clone(), Expr::int(2)),
        Expr::mul(vec![Expr::pow(q.clone(), Expr::int(2)), a.clone()]),
    ]);
    let r2_s2a = Expr::add(vec![
        Expr::pow(r.clone(), Expr::int(2)),
        Expr::mul(vec![Expr::pow(s.clone(), Expr::int(2)), a.clone()]),
    ]);
    let m = diff_expr(&Expr::mul(vec![r2_s2a, b.clone()]), &p2_q2a);
    let n = Expr::mul(vec![
        Expr::int(2),
        diff_expr(&Expr::mul(vec![r, s, b]), &Expr::mul(vec![p, q])),
    ]);
    let elim = diff_expr(
        &Expr::pow(m, Expr::int(2)),
        &Expr::mul(vec![Expr::pow(n, Expr::int(2)), a]),
    );
    let (num, den) = extract_rat_poly(&elim, var)?;
    let mut crits = poly_all_real_crits(&num)?;
    crits.extend(poly_all_real_crits(&den)?);
    build_cells_from_crits(raw_input, op, left, right, var, crits)
}

fn identify_bilinear_pair(rads: &[Expr], var: &SymbolId) -> Option<(Expr, Expr, Option<Expr>)> {
    if rads.len() == 2 {
        return Some((rads[0].clone(), rads[1].clone(), None));
    }
    for (i, j, k) in [(0, 1, 2), (0, 2, 1), (1, 2, 0)] {
        let prod = Expr::mul(vec![rads[i].clone(), rads[j].clone()]);
        if expr_same(&prod, &rads[k], var) {
            return Some((rads[i].clone(), rads[j].clone(), Some(rads[k].clone())));
        }
    }
    None
}

fn split_bilinear_terms(
    expr: &Expr,
    a: &Expr,
    b: &Expr,
    ab: Option<&Expr>,
    var: &SymbolId,
) -> Option<(Expr, Expr, Expr, Expr)> {
    let mut terms = Vec::new();
    flatten_add(expr, &mut terms);
    let (mut p, mut q, mut r, mut s) = (Vec::new(), Vec::new(), Vec::new(), Vec::new());
    for t in terms {
        let (has_a, has_b, rest) = classify_bilinear_term(t, a, b, ab, var)?;
        match (has_a, has_b) {
            (false, false) => p.push(rest),
            (true, false) => q.push(rest),
            (false, true) => r.push(rest),
            (true, true) => s.push(rest),
        }
    }
    Some((sum_expr(p), sum_expr(q), sum_expr(r), sum_expr(s)))
}

fn classify_bilinear_term(
    term: &Expr,
    a: &Expr,
    b: &Expr,
    ab: Option<&Expr>,
    var: &SymbolId,
) -> Option<(bool, bool, Expr)> {
    let mut fs = Vec::new();
    flatten_mul(term, &mut fs);
    let (mut has_a, mut has_b, mut rest) = (false, false, Vec::new());
    for f in fs {
        if let Expr::Func(FuncKind::Sqrt, args) = f
            && args.len() == 1
            && args[0].free_symbols().contains(var)
        {
            if expr_same(&args[0], a, var) && !has_a {
                has_a = true;
            } else if expr_same(&args[0], b, var) && !has_b {
                has_b = true;
            } else if ab.is_some_and(|p| expr_same(&args[0], p, var)) && !has_a && !has_b {
                has_a = true;
                has_b = true;
            } else {
                return None;
            }
        } else if !has_var_rad(f, var) {
            rest.push(f.clone());
        } else {
            return None;
        }
    }
    Some((has_a, has_b, mul_expr(rest)))
}

/// Handles 3/4-sqrt equal-sum, proportional-diff, and one-constant squaring equations.
pub(super) fn try_multi_sqrt_reduce(
    raw_input: &Expr,
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
    depth: usize,
) -> Option<RawSet> {
    if op != RelOp::Eq {
        return None;
    }
    let (a, b, c, d) = extract_four_unit_sqrts(&diff_expr(left, right), var)?;
    if let Some(set) = try_equal_sum_sqrts(raw_input, op, left, right, &a, &b, &c, &d, var) {
        return Some(set);
    }
    if let Some(set) = try_prop_diff_sqrts(raw_input, op, left, right, &a, &b, &c, &d, var) {
        return Some(set);
    }
    try_one_const_three_sqrt(raw_input, op, left, right, &a, &b, &c, &d, var, depth)
}

fn extract_four_unit_sqrts(diff: &Expr, var: &SymbolId) -> Option<(Expr, Expr, Expr, Expr)> {
    let mut terms = Vec::new();
    flatten_add(diff, &mut terms);
    let (mut pos, mut neg) = (Vec::new(), Vec::new());
    for t in terms {
        let (sign, rad) = extract_signed_unit_sqrt(t, var)?;
        if sign > 0 {
            pos.push(rad);
        } else {
            neg.push(rad);
        }
    }
    if pos.len() != 2 || neg.len() != 2 {
        return None;
    }
    let b = pos.remove(1);
    let a = pos.remove(0);
    let d = neg.remove(1);
    let c = neg.remove(0);
    Some((a, b, c, d))
}

#[allow(clippy::too_many_arguments)]
fn try_equal_sum_sqrts(
    raw_input: &Expr,
    op: RelOp,
    left: &Expr,
    right: &Expr,
    a: &Expr,
    b: &Expr,
    c: &Expr,
    d: &Expr,
    var: &SymbolId,
) -> Option<RawSet> {
    let s1 = Expr::add(vec![a.clone(), b.clone()]);
    let s2 = Expr::add(vec![c.clone(), d.clone()]);
    if !expr_same(&s1, &s2, var) {
        return None;
    }
    let prod_eq = diff_expr(
        &Expr::mul(vec![a.clone(), b.clone()]),
        &Expr::mul(vec![c.clone(), d.clone()]),
    );
    let (num, den) = extract_rat_poly(&prod_eq, var)?;
    let mut crits = poly_all_real_crits(&num)?;
    crits.extend(poly_all_real_crits(&den)?);
    build_cells_from_crits(raw_input, op, left, right, var, crits)
}

#[allow(clippy::too_many_arguments)]
fn try_prop_diff_sqrts(
    raw_input: &Expr,
    op: RelOp,
    left: &Expr,
    right: &Expr,
    a: &Expr,
    b: &Expr,
    c: &Expr,
    d: &Expr,
    var: &SymbolId,
) -> Option<RawSet> {
    for (p1, p2) in [(c, d), (d, c)] {
        let d1 = diff_expr(a, p1);
        let d2 = diff_expr(b, p2);
        if super::poly::exact_rat_ratio(&d1, &d2, var).is_some_and(|k| k.is_positive()) {
            let (num, den) = extract_rat_poly(&d1, var)?;
            let mut crits = poly_all_real_crits(&num)?;
            crits.extend(poly_all_real_crits(&den)?);
            return build_cells_from_crits(raw_input, op, left, right, var, crits);
        }
    }
    None
}

#[allow(clippy::too_many_arguments)]
fn try_one_const_three_sqrt(
    raw_input: &Expr,
    op: RelOp,
    left: &Expr,
    right: &Expr,
    a: &Expr,
    b: &Expr,
    c: &Expr,
    d: &Expr,
    var: &SymbolId,
    depth: usize,
) -> Option<RawSet> {
    let has_const = [a, b, c, d].iter().any(|e| !e.free_symbols().contains(var));
    if !has_const {
        return None;
    }
    let sq_side = |u: &Expr, v: &Expr| {
        presimplify(
            &Expr::add(vec![
                u.clone(),
                v.clone(),
                Expr::mul(vec![
                    Expr::int(2),
                    Expr::func(FuncKind::Sqrt, vec![Expr::mul(vec![u.clone(), v.clone()])]),
                ]),
            ]),
            var,
        )
    };
    let (l2, r2) = (sq_side(a, b), sq_side(c, d));
    let (sub, _, _) = solve_sub(raw_input, RelOp::Eq, &l2, &r2, var, depth + 1)?;
    build_cells_from_crits(raw_input, op, left, right, var, collect_endpoints(&sub))
}

fn extract_signed_unit_sqrt(term: &Expr, var: &SymbolId) -> Option<(i32, Expr)> {
    if let Expr::Func(FuncKind::Sqrt, a) = term
        && a.len() == 1
    {
        return Some((1, a[0].clone()));
    }
    if !term.free_symbols().contains(var) {
        let v = eval_const_f64(term)?;
        let sq = canon_expand(&Expr::pow(term.clone(), Expr::int(2))).ok()?;
        return Some((if v >= 0.0 { 1 } else { -1 }, sq));
    }
    let mut fs = Vec::new();
    flatten_mul(term, &mut fs);
    if fs.len() == 2
        && *fs[0] == Expr::int(-1)
        && let Expr::Func(FuncKind::Sqrt, a) = fs[1]
        && a.len() == 1
    {
        return Some((-1, a[0].clone()));
    }
    None
}
