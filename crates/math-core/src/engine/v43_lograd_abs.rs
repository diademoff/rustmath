//! Absolute-value equation and inequality solver for `v43_lograd`:
//! direct `|u| op v` splitting, triangle-inequality lock `|A| + |B| op s1*A + s2*B`,
//! and recursive innermost-`abs` region decomposition.
#![forbid(unsafe_code)]

use crate::ast::{Expr, FuncKind, MethodId, RelOp, SymbolId};
use crate::canon::canon_expand;

use super::abs_bp::{abs_arg_breakpoints, eval_atom_signs, subst_abs_signs};
use super::dom::{
    CritPt, RawSet, Span, build_cells_from_crits, eval_rel_at_crit, sort_dedup_crits,
};
use super::poly::{
    diff_expr, exact_sqrt_unipoly, extract_domain_crits, extract_rat_poly, flatten_add, flip_op,
    neg_expr, poly_all_real_crits,
};
use super::solve_sub;

const MAX_ABS_ATOMS: usize = 4;
const MAX_ABS_BPS: usize = 14;

/// Attempts to solve a relation containing `abs(...)` depending on `var`.
pub(super) fn try_solve_abs(
    raw_input: &Expr,
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
    depth: usize,
) -> Option<(RawSet, &'static str, MethodId)> {
    if !has_var_abs(left, var) && !has_var_abs(right, var) {
        return None;
    }
    let (rule, method) = if op == RelOp::Eq {
        ("abs_eq_split_cases", MethodId::AbsoluteEqSplit)
    } else {
        ("ineq_abs_split", MethodId::InequalityAbsSplit)
    };
    if let Some(set) = try_triangle_lock(raw_input, op, left, right, var, depth) {
        return Some((set, rule, method));
    }
    if let Some(set) = try_direct_top_abs(raw_input, op, left, right, var, depth) {
        return Some((set, rule, method));
    }
    if let Some(set) = try_region_split(raw_input, op, left, right, var, depth) {
        return Some((set, rule, method));
    }
    None
}

fn has_var_abs(expr: &Expr, var: &SymbolId) -> bool {
    match expr {
        Expr::Func(FuncKind::Abs, a) if a.len() == 1 && a[0].free_symbols().contains(var) => true,
        _ => expr.any_child(|c| has_var_abs(c, var)),
    }
}

fn try_direct_top_abs(
    raw_input: &Expr,
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
    depth: usize,
) -> Option<RawSet> {
    let (u, v, cur_op) = match (left, right) {
        (Expr::Func(FuncKind::Abs, a), rhs)
            if a.len() == 1 && a[0].free_symbols().contains(var) =>
        {
            (&a[0], rhs, op)
        }
        (lhs, Expr::Func(FuncKind::Abs, a))
            if a.len() == 1 && a[0].free_symbols().contains(var) =>
        {
            (&a[0], lhs, flip_op(op))
        }
        _ => return None,
    };
    if has_var_abs(u, var)
        || has_var_abs(v, var)
        || (extract_rat_poly(u, var).is_some() && extract_rat_poly(v, var).is_some())
    {
        return None;
    }
    let neg_v = neg_expr(v.clone());
    match cur_op {
        RelOp::Le | RelOp::Lt => {
            let (s1, _, _) = solve_sub(raw_input, cur_op, u, v, var, depth + 1)?;
            let (s2, _, _) = solve_sub(raw_input, flip_op(cur_op), u, &neg_v, var, depth + 1)?;
            s1.intersect(&s2)
        }
        RelOp::Ge | RelOp::Gt => {
            let (s1, _, _) = solve_sub(raw_input, cur_op, u, v, var, depth + 1)?;
            let (s2, _, _) = solve_sub(raw_input, flip_op(cur_op), u, &neg_v, var, depth + 1)?;
            s1.union(&s2)
        }
        RelOp::Eq => {
            let (s_pos, _, _) = solve_sub(raw_input, RelOp::Eq, u, v, var, depth + 1)?;
            let (s_neg, _, _) = solve_sub(raw_input, RelOp::Eq, u, &neg_v, var, depth + 1)?;
            let merged = s_pos.union(&s_neg)?;
            let pts = collect_set_endpoints(&merged);
            build_cells_from_crits(raw_input, op, left, right, var, pts)
        }
        RelOp::Neq => None,
    }
}

fn try_triangle_lock(
    raw_input: &Expr,
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
    depth: usize,
) -> Option<RawSet> {
    let (a, b, rhs, cur_op) = extract_sum_two_abs(left, right, op, var)?;
    if let Some((s1, s2)) = match_signed_sum(&a, &b, &rhs) {
        let sa = if s1 < 0 { neg_expr(a) } else { a };
        let sb = if s2 < 0 { neg_expr(b) } else { b };
        let zero = Expr::int(0);
        return match cur_op {
            RelOp::Lt => Some(RawSet::empty()),
            RelOp::Ge => build_cells_from_crits(raw_input, op, left, right, var, Vec::new()),
            RelOp::Le | RelOp::Eq => {
                let (ra, _, _) = solve_sub(raw_input, RelOp::Ge, &sa, &zero, var, depth + 1)?;
                let (rb, _, _) = solve_sub(raw_input, RelOp::Ge, &sb, &zero, var, depth + 1)?;
                ra.intersect(&rb)
            }
            RelOp::Gt => {
                let (ra, _, _) = solve_sub(raw_input, RelOp::Lt, &sa, &zero, var, depth + 1)?;
                let (rb, _, _) = solve_sub(raw_input, RelOp::Lt, &sb, &zero, var, depth + 1)?;
                ra.union(&rb)
            }
            RelOp::Neq => None,
        };
    }
    // Extended triangle lock: `s1*A + s2*B - rhs == Q(x)^2 >= 0`.
    if matches!(cur_op, RelOp::Eq | RelOp::Le | RelOp::Lt) {
        return try_square_gap_triangle(raw_input, op, left, right, &a, &b, &rhs, cur_op, var);
    }
    None
}

#[allow(clippy::too_many_arguments)]
fn try_square_gap_triangle(
    raw_input: &Expr,
    op: RelOp,
    left: &Expr,
    right: &Expr,
    a: &Expr,
    b: &Expr,
    rhs: &Expr,
    cur_op: RelOp,
    var: &SymbolId,
) -> Option<RawSet> {
    for s1 in [1, -1] {
        for s2 in [1, -1] {
            let ta = if s1 < 0 {
                neg_expr(a.clone())
            } else {
                a.clone()
            };
            let tb = if s2 < 0 {
                neg_expr(b.clone())
            } else {
                b.clone()
            };
            let gap = diff_expr(&Expr::add(vec![ta, tb]), rhs);
            if let Some((gn, gd)) = extract_rat_poly(&gap, var)
                && gd == crate::poly::unipoly::UniPoly::one()
                && let Some(q) = exact_sqrt_unipoly(&gn)
            {
                if cur_op == RelOp::Lt {
                    return Some(RawSet::empty());
                }
                let q_roots = poly_all_real_crits(&q)?;
                return build_cells_from_crits(raw_input, op, left, right, var, q_roots);
            }
        }
    }
    None
}

fn extract_sum_two_abs(
    left: &Expr,
    right: &Expr,
    op: RelOp,
    var: &SymbolId,
) -> Option<(Expr, Expr, Expr, RelOp)> {
    if let Some((a, b)) = two_abs_sum(left, var)
        && !has_var_abs(right, var)
    {
        return Some((a, b, right.clone(), op));
    }
    if let Some((a, b)) = two_abs_sum(right, var)
        && !has_var_abs(left, var)
    {
        return Some((a, b, left.clone(), flip_op(op)));
    }
    None
}

fn two_abs_sum(expr: &Expr, var: &SymbolId) -> Option<(Expr, Expr)> {
    let mut terms = Vec::new();
    flatten_add(expr, &mut terms);
    if terms.len() != 2 {
        return None;
    }
    match (terms[0], terms[1]) {
        (Expr::Func(FuncKind::Abs, a1), Expr::Func(FuncKind::Abs, a2))
            if a1.len() == 1
                && a2.len() == 1
                && a1[0].free_symbols().contains(var)
                && a2[0].free_symbols().contains(var) =>
        {
            Some((a1[0].clone(), a2[0].clone()))
        }
        _ => None,
    }
}

fn match_signed_sum(a: &Expr, b: &Expr, rhs: &Expr) -> Option<(i32, i32)> {
    for s1 in [1, -1] {
        for s2 in [1, -1] {
            let ta = if s1 < 0 {
                neg_expr(a.clone())
            } else {
                a.clone()
            };
            let tb = if s2 < 0 {
                neg_expr(b.clone())
            } else {
                b.clone()
            };
            if canon_expand(&diff_expr(rhs, &Expr::add(vec![ta, tb]))).ok() == Some(Expr::int(0)) {
                return Some((s1, s2));
            }
        }
    }
    None
}

fn try_region_split(
    raw_input: &Expr,
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
    depth: usize,
) -> Option<RawSet> {
    let mut atoms = Vec::new();
    collect_innermost_abs(left, var, &mut atoms);
    collect_innermost_abs(right, var, &mut atoms);
    if atoms.is_empty() || atoms.len() > MAX_ABS_ATOMS {
        return None;
    }
    let mut bps = extract_domain_crits(raw_input, var);
    for a in &atoms {
        bps.extend(abs_arg_breakpoints(a, var)?);
    }
    let bps = sort_dedup_crits(bps)?;
    if bps.len() > MAX_ABS_BPS + 4 {
        return None;
    }
    let mut acc = Vec::new();
    for idx in 0..=bps.len() {
        let (lo, hi, sample) = cell_bounds_and_sample(&bps, idx);
        if !cell_has_domain_point(left, right, var, sample, lo.as_ref(), hi.as_ref()) {
            continue;
        }
        let Some(signs) = eval_atom_signs(&atoms, var, sample, lo.as_ref(), hi.as_ref()) else {
            continue;
        };
        let (l2, r2) = subst_abs_signs(left, right, &atoms, &signs, var);
        let (sub_set, _, _) = solve_sub(raw_input, op, &l2, &r2, var, depth + 1)?;
        let cell = RawSet::single(lo.map(|p| (p, false)), hi.map(|p| (p, false)));
        acc.extend(sub_set.intersect(&cell)?.spans);
    }
    for bp in &bps {
        if eval_rel_at_crit(raw_input, op, left, right, var, bp, true) == Some(true) {
            acc.push(Span {
                lo: Some((bp.clone(), true)),
                hi: Some((bp.clone(), true)),
            });
        }
    }
    RawSet::coalesce(acc)
}

fn collect_innermost_abs(expr: &Expr, var: &SymbolId, out: &mut Vec<Expr>) {
    if let Expr::Func(FuncKind::Abs, a) = expr
        && a.len() == 1
        && a[0].free_symbols().contains(var)
        && !has_var_abs(&a[0], var)
    {
        if !out.contains(&a[0]) {
            out.push(a[0].clone());
        }
        return;
    }
    let _ = expr.any_child(|c| {
        collect_innermost_abs(c, var, out);
        false
    });
}

fn cell_bounds_and_sample(bps: &[CritPt], idx: usize) -> (Option<CritPt>, Option<CritPt>, f64) {
    let n = bps.len();
    if n == 0 {
        return (None, None, 0.5);
    }
    if idx == 0 {
        (None, Some(bps[0].clone()), bps[0].approx - 1.0)
    } else if idx == n {
        (Some(bps[n - 1].clone()), None, bps[n - 1].approx + 1.0)
    } else {
        let mid = 0.5 * (bps[idx - 1].approx + bps[idx].approx);
        (Some(bps[idx - 1].clone()), Some(bps[idx].clone()), mid)
    }
}

fn cell_has_domain_point(
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
    sample: f64,
    lo: Option<&CritPt>,
    hi: Option<&CritPt>,
) -> bool {
    let pts = match (lo, hi) {
        (Some(l), Some(h)) => vec![
            sample,
            l.approx + 0.25 * (h.approx - l.approx),
            l.approx + 0.75 * (h.approx - l.approx),
        ],
        (None, Some(h)) => vec![h.approx - 1.0, h.approx - 0.1, h.approx - 10.0],
        (Some(l), None) => vec![l.approx + 1.0, l.approx + 0.1, l.approx + 10.0],
        (None, None) => vec![0.5, 2.0, -2.0],
    };
    pts.into_iter()
        .any(|x| super::eval_num::rel_defined_at_f64(left, right, var, x))
}

fn collect_set_endpoints(set: &RawSet) -> Vec<CritPt> {
    let mut out = Vec::new();
    for s in &set.spans {
        if let Some((pt, _)) = &s.lo {
            out.push(pt.clone());
        }
        if let Some((pt, _)) = &s.hi {
            out.push(pt.clone());
        }
    }
    out
}
