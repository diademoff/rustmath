//! Exact critical parameter value extractor (`param` roots in `QuadSurd`)
//! via bivariate polynomial projections: leading coefficients, discriminants,
//! pairwise Sylvester resultants, domain endpoints, and pure-parameter boundaries.
#![forbid(unsafe_code)]

use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use super::bipoly::{
    bipoly_disc_quad, bipoly_eval_x, bipoly_resultant_deg2, perfect_square_unipoly,
};
use super::crit_rad::{collect_sum_bipolys, push_bipoly};
use super::ir::{BiPoly, Pred, QueryKind, QueryTask, RadAbsExpr, RelAtom, VarDom};
use super::num::certified_poly_roots;

/// Extracts all sorted, deduplicated critical parameter values for a Part B `QueryTask`.
pub(super) fn extract_query_critical(task: &QueryTask) -> Option<Vec<QuadSurd>> {
    let mut x_polys: Vec<BiPoly> = Vec::new();
    let mut p_polys: Vec<UniPoly> = Vec::new();
    collect_dom_polys(&task.param_dom, &mut p_polys);
    let mut x_ends: Vec<UniPoly> = task.x_dom.finite_polys().into_iter().cloned().collect();
    if let QueryKind::NonEmptySubset(t) | QueryKind::SetEqDom(t) = &task.kind {
        x_ends.extend(t.finite_polys().into_iter().cloned());
    }
    if let QueryKind::WeightedSym2D { c1, d_poly, .. } = &task.kind {
        p_polys.push(d_poly.clone());
        let inv_c1 = c1.checked_recip().ok()?;
        x_ends.push(d_poly.checked_scale(&inv_c1).ok()?);
    }
    collect_pred_polys(&task.body, &mut x_polys, &mut p_polys)?;
    project_critical(&x_polys, &x_ends, &mut p_polys)
}

/// Extracts all sorted, deduplicated critical parameter values for a Part A `RelAtom`.
pub(super) fn extract_rel_critical(
    rel: &RelAtom,
    param_dom: &VarDom,
    x_dom: &VarDom,
) -> Option<(Vec<BiPoly>, Vec<QuadSurd>)> {
    let mut x_polys = Vec::new();
    let mut p_polys = Vec::new();
    collect_dom_polys(param_dom, &mut p_polys);
    let x_ends: Vec<UniPoly> = x_dom.finite_polys().into_iter().cloned().collect();
    collect_rel_polys(rel, &mut x_polys, &mut p_polys)?;
    let expanded = split_perfect_square_quads(&x_polys);
    let crit = project_critical(&expanded, &x_ends, &mut p_polys)?;
    Some((expanded, crit))
}

fn collect_dom_polys(dom: &VarDom, out: &mut Vec<UniPoly>) {
    for p in dom.finite_polys() {
        if p.degree() == Some(0) {
            let r = p.coeff(0);
            if let Ok(lin) = UniPoly::from_coeffs(vec![r.neg_val(), Rat::one()]) {
                out.push(lin);
            }
        }
    }
}

fn collect_pred_polys(
    pred: &Pred,
    x_polys: &mut Vec<BiPoly>,
    p_polys: &mut Vec<UniPoly>,
) -> Option<()> {
    match pred {
        Pred::True | Pred::False => Some(()),
        Pred::Atom(rel) => collect_rel_polys(rel, x_polys, p_polys),
        Pred::Not(p) => collect_pred_polys(p, x_polys, p_polys),
        Pred::And(ps) | Pred::Or(ps) => ps
            .iter()
            .try_for_each(|p| collect_pred_polys(p, x_polys, p_polys)),
        Pred::Implies(a, b) | Pred::Iff(a, b) => {
            collect_pred_polys(a, x_polys, p_polys)?;
            collect_pred_polys(b, x_polys, p_polys)
        }
    }
}

fn collect_rel_polys(
    rel: &RelAtom,
    x_polys: &mut Vec<BiPoly>,
    p_polys: &mut Vec<UniPoly>,
) -> Option<()> {
    let diff = make_ra_diff(&rel.lhs, &rel.rhs);
    let mut abs_atoms = Vec::new();
    collect_expr_abs_atoms(&diff, &mut abs_atoms, p_polys, 0)?;
    for atom in &abs_atoms {
        collect_abs_free_expr_polys(atom, x_polys, p_polys)?;
    }
    if abs_atoms.is_empty() {
        return collect_abs_free_rel_polys(rel, x_polys, p_polys);
    }
    let all_linear_or_const = abs_atoms
        .iter()
        .all(|a| matches!(a, RadAbsExpr::Poly(bp) if bp.deg_x().unwrap_or(0) <= 1));
    if abs_atoms.len() <= 3 || (abs_atoms.len() <= 6 && all_linear_or_const) {
        return expand_abs_signs(rel, &abs_atoms, x_polys, p_polys);
    }
    None
}

fn expand_abs_signs(
    rel: &RelAtom,
    atoms: &[RadAbsExpr],
    x_polys: &mut Vec<BiPoly>,
    p_polys: &mut Vec<UniPoly>,
) -> Option<()> {
    let count = 1usize << atoms.len();
    for mask in 0..count {
        let mut rl = rel.lhs.clone();
        let mut rr = rel.rhs.clone();
        for (i, atom) in atoms.iter().enumerate() {
            let repl = if (mask >> i) & 1 == 0 {
                atom.clone()
            } else {
                neg_ra(atom)
            };
            rl = replace_ra_abs(&rl, atom, &repl);
            rr = replace_ra_abs(&rr, atom, &repl);
        }
        let sub = RelAtom {
            op: rel.op,
            lhs: rl,
            rhs: rr,
        };
        collect_abs_free_rel_polys(&sub, x_polys, p_polys)?;
    }
    Some(())
}

/// Collects distinct `Abs` arguments (both `x`-dependent and pure-parameter),
/// unrolling 1 level of nested `Abs`, and records pure-parameter zeros into `p_polys`.
fn collect_expr_abs_atoms(
    expr: &RadAbsExpr,
    out: &mut Vec<RadAbsExpr>,
    p_polys: &mut Vec<UniPoly>,
    depth: usize,
) -> Option<()> {
    if depth > 16 {
        return None;
    }
    match expr {
        RadAbsExpr::Abs(inner) => collect_one_abs_atom(inner, out, p_polys, depth),
        RadAbsExpr::Sqrt(inner) => collect_expr_abs_atoms(inner, out, p_polys, depth + 1),
        RadAbsExpr::Add(xs) | RadAbsExpr::Mul(xs) => xs
            .iter()
            .try_for_each(|x| collect_expr_abs_atoms(x, out, p_polys, depth + 1)),
        RadAbsExpr::Div(n, d) => {
            collect_expr_abs_atoms(n, out, p_polys, depth + 1)?;
            collect_expr_abs_atoms(d, out, p_polys, depth + 1)
        }
        RadAbsExpr::Poly(_) => Some(()),
    }
}

fn collect_one_abs_atom(
    inner: &RadAbsExpr,
    out: &mut Vec<RadAbsExpr>,
    p_polys: &mut Vec<UniPoly>,
    depth: usize,
) -> Option<()> {
    if let RadAbsExpr::Poly(bp) = inner
        && bp.deg_x().unwrap_or(0) == 0
    {
        if let Some(c) = bp.coeffs.first() {
            p_polys.push(c.clone());
        }
        if !out.contains(inner) {
            out.push(inner.clone());
        }
        return Some(());
    }
    let mut inner_abs = Vec::new();
    collect_expr_abs_atoms(inner, &mut inner_abs, p_polys, depth + 1)?;
    if inner_abs.is_empty() {
        if !out.contains(inner) {
            out.push(inner.clone());
        }
        return Some(());
    }
    if inner_abs.len() > 1 {
        return None;
    }
    let ia = &inner_abs[0];
    if !out.contains(ia) {
        out.push(ia.clone());
    }
    for repl in [ia.clone(), neg_ra(ia)] {
        let unfolded = replace_ra_abs(inner, ia, &repl);
        if !out.contains(&unfolded) {
            out.push(unfolded);
        }
    }
    Some(())
}

fn neg_ra(expr: &RadAbsExpr) -> RadAbsExpr {
    RadAbsExpr::Mul(vec![
        RadAbsExpr::Poly(BiPoly::from_param(UniPoly::constant(Rat::from_i64(-1)))),
        expr.clone(),
    ])
}

fn make_ra_diff(lhs: &RadAbsExpr, rhs: &RadAbsExpr) -> RadAbsExpr {
    RadAbsExpr::Add(vec![lhs.clone(), neg_ra(rhs)])
}

fn replace_ra_abs(expr: &RadAbsExpr, target: &RadAbsExpr, repl: &RadAbsExpr) -> RadAbsExpr {
    match expr {
        RadAbsExpr::Abs(inner) if inner.as_ref() == target => repl.clone(),
        RadAbsExpr::Abs(inner) => {
            let r = replace_ra_abs(inner, target, repl);
            if r == *target {
                repl.clone()
            } else {
                RadAbsExpr::Abs(Box::new(r))
            }
        }
        RadAbsExpr::Sqrt(inner) => RadAbsExpr::Sqrt(Box::new(replace_ra_abs(inner, target, repl))),
        RadAbsExpr::Add(xs) => {
            RadAbsExpr::Add(xs.iter().map(|x| replace_ra_abs(x, target, repl)).collect())
        }
        RadAbsExpr::Mul(xs) => {
            RadAbsExpr::Mul(xs.iter().map(|x| replace_ra_abs(x, target, repl)).collect())
        }
        RadAbsExpr::Div(n, d) => RadAbsExpr::Div(
            Box::new(replace_ra_abs(n, target, repl)),
            Box::new(replace_ra_abs(d, target, repl)),
        ),
        RadAbsExpr::Poly(bp) => RadAbsExpr::Poly(bp.clone()),
    }
}

fn collect_abs_free_rel_polys(
    rel: &RelAtom,
    x_polys: &mut Vec<BiPoly>,
    p_polys: &mut Vec<UniPoly>,
) -> Option<()> {
    if matches!(&rel.rhs, RadAbsExpr::Poly(bp) if bp.is_zero()) {
        return collect_abs_free_expr_polys(&rel.lhs, x_polys, p_polys);
    }
    if matches!(&rel.lhs, RadAbsExpr::Poly(bp) if bp.is_zero()) {
        return collect_abs_free_expr_polys(&rel.rhs, x_polys, p_polys);
    }
    collect_abs_free_expr_polys(&make_ra_diff(&rel.lhs, &rel.rhs), x_polys, p_polys)
}

fn collect_abs_free_expr_polys(
    expr: &RadAbsExpr,
    x_polys: &mut Vec<BiPoly>,
    p_polys: &mut Vec<UniPoly>,
) -> Option<()> {
    match expr {
        RadAbsExpr::Poly(bp) => {
            push_bipoly(bp, x_polys, p_polys);
            Some(())
        }
        RadAbsExpr::Sqrt(inner) | RadAbsExpr::Abs(inner) => {
            collect_abs_free_expr_polys(inner, x_polys, p_polys)
        }
        RadAbsExpr::Mul(xs) => xs
            .iter()
            .try_for_each(|x| collect_abs_free_expr_polys(x, x_polys, p_polys)),
        RadAbsExpr::Div(n, d) => {
            collect_abs_free_expr_polys(n, x_polys, p_polys)?;
            collect_abs_free_expr_polys(d, x_polys, p_polys)
        }
        RadAbsExpr::Add(_) => collect_sum_bipolys(expr, x_polys, p_polys),
    }
}

/// Factors any quadratic `BiPoly` whose discriminant is a perfect square `q(a)^2`
/// into two linear `BiPoly`s (preventing irreducible-cubic false obstructions).
fn split_perfect_square_quads(x_polys: &[BiPoly]) -> Vec<BiPoly> {
    let mut out = Vec::new();
    for bp in x_polys {
        if bp.deg_x() == Some(2)
            && let Some(disc) = bipoly_disc_quad(bp)
            && let Some(q) = perfect_square_unipoly(&disc)
            && let (Ok(a2), Ok(b_plus), Ok(b_minus)) = (
                bp.coeff(2).checked_scale(&Rat::from_i64(2)),
                bp.coeff(1).checked_add(&q),
                bp.coeff(1).checked_sub(&q),
            )
        {
            for fac in [
                BiPoly::from_coeffs(vec![b_plus, a2.clone()]),
                BiPoly::from_coeffs(vec![b_minus, a2]),
            ] {
                if !out.contains(&fac) {
                    out.push(fac);
                }
            }
            continue;
        }
        if !out.contains(bp) {
            out.push(bp.clone());
        }
    }
    out
}

fn project_critical(
    raw_x_polys: &[BiPoly],
    x_ends: &[UniPoly],
    p_polys: &mut Vec<UniPoly>,
) -> Option<Vec<QuadSurd>> {
    let x_polys = split_perfect_square_quads(raw_x_polys);
    collect_bipoly_projections(&x_polys, x_ends, p_polys)?;
    solve_param_polys(p_polys)
}

fn collect_bipoly_projections(
    x_polys: &[BiPoly],
    x_ends: &[UniPoly],
    p_polys: &mut Vec<UniPoly>,
) -> Option<()> {
    for i in 0..x_ends.len() {
        for j in (i + 1)..x_ends.len() {
            if let Ok(d) = x_ends[i].checked_sub(&x_ends[j]) {
                p_polys.push(d);
            }
        }
    }
    for bp in x_polys {
        let Some(deg) = bp.deg_x() else {
            continue;
        };
        if let Some(lead) = bp.lead() {
            p_polys.push(lead.clone());
        }
        if deg == 1 {
            p_polys.push(bp.coeff(0));
        } else if deg == 2 {
            if let Some(disc) = bipoly_disc_quad(bp) {
                p_polys.push(disc);
            }
        } else if deg == 4 && bp.coeff(1).is_zero() && bp.coeff(3).is_zero() {
            let u_quad = BiPoly::from_coeffs(vec![bp.coeff(0), bp.coeff(2), bp.coeff(4)]);
            p_polys.push(bp.coeff(0));
            if let Some(disc) = bipoly_disc_quad(&u_quad) {
                p_polys.push(disc);
            }
        } else {
            return None;
        }
        for e in x_ends {
            if let Some(val) = bipoly_eval_x(bp, e) {
                p_polys.push(val);
            }
        }
    }
    for i in 0..x_polys.len() {
        for j in (i + 1)..x_polys.len() {
            if x_polys[i].deg_x().unwrap_or(0) <= 2
                && x_polys[j].deg_x().unwrap_or(0) <= 2
                && let Some(res) = bipoly_resultant_deg2(&x_polys[i], &x_polys[j])
            {
                p_polys.push(res);
            }
        }
    }
    Some(())
}

fn solve_param_polys(p_polys: &[UniPoly]) -> Option<Vec<QuadSurd>> {
    let mut roots = Vec::new();
    for poly in p_polys {
        if poly.degree().is_none_or(|d| d == 0) {
            continue;
        }
        if let Some(q) = perfect_square_unipoly(poly)
            && q.degree().is_some_and(|d| d >= 1)
            && let Some(rs) = certified_poly_roots(&q)
        {
            roots.extend(rs);
            continue;
        }
        roots.extend(certified_poly_roots(poly)?);
    }
    super::super::ineq_extra::sorted_roots(roots).ok()
}
