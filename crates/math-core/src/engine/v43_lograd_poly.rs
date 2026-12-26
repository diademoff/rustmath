//! Shared AST builders, univariate polynomial/rational extraction, perfect-square
//! polynomial square roots, and domain-boundary root primitives for `v43_lograd`.
#![forbid(unsafe_code)]

use crate::ast::{Expr, FuncKind, RelOp, SymbolId};
use crate::canon::canon_expand;
use crate::canon::eval::as_rat;
use crate::num::Rat;
use crate::poly::factor::factor_unipoly;
use crate::poly::rational::extract_rational;
use crate::poly::unipoly::UniPoly;

use super::super::alg_eq;
use super::dom::{CritPt, RawSet, build_cells_from_crits, crit_from_expr, sort_dedup_crits};
use super::surd::shifted_biquad_roots;
pub(super) use super::surd::{denest_quad_surd, surd_or_vieta_roots};

pub(super) fn flip_op(op: RelOp) -> RelOp {
    match op {
        RelOp::Lt => RelOp::Gt,
        RelOp::Gt => RelOp::Lt,
        RelOp::Le => RelOp::Ge,
        RelOp::Ge => RelOp::Le,
        RelOp::Eq | RelOp::Neq => op,
    }
}

pub(super) fn neg_expr(e: Expr) -> Expr {
    Expr::mul(vec![Expr::int(-1), e])
}

pub(super) fn diff_expr(l: &Expr, r: &Expr) -> Expr {
    let mut out = Vec::new();
    let mut ls = Vec::new();
    flatten_add(l, &mut ls);
    for t in ls {
        if *t != Expr::int(0) {
            out.push(t.clone());
        }
    }
    let mut rs = Vec::new();
    flatten_add(r, &mut rs);
    for t in rs {
        if *t != Expr::int(0) {
            out.push(neg_expr(t.clone()));
        }
    }
    sum_expr(out)
}

pub(super) fn sum_expr(mut xs: Vec<Expr>) -> Expr {
    match xs.len() {
        0 => Expr::int(0),
        1 => xs.remove(0),
        _ => Expr::add(xs),
    }
}

pub(super) fn mul_expr(mut xs: Vec<Expr>) -> Expr {
    match xs.len() {
        0 => Expr::int(1),
        1 => xs.remove(0),
        _ => Expr::mul(xs),
    }
}

pub(super) fn flatten_add<'a>(e: &'a Expr, out: &mut Vec<&'a Expr>) {
    match e {
        Expr::Add(xs) => xs.iter().for_each(|x| flatten_add(x, out)),
        other => out.push(other),
    }
}

pub(super) fn flatten_mul<'a>(e: &'a Expr, out: &mut Vec<&'a Expr>) {
    match e {
        Expr::Mul(xs) => xs.iter().for_each(|x| flatten_mul(x, out)),
        other => out.push(other),
    }
}

pub(super) fn substitute(expr: &Expr, var: &SymbolId, val: &Expr) -> Expr {
    subst_depth(expr, var, val, 0)
}

fn subst_depth(expr: &Expr, var: &SymbolId, val: &Expr, depth: usize) -> Expr {
    if depth > 96 {
        return expr.clone();
    }
    let next = depth + 1;
    match expr {
        Expr::Symbol(s) if s == var => val.clone(),
        Expr::Add(xs) => Expr::add(xs.iter().map(|c| subst_depth(c, var, val, next)).collect()),
        Expr::Mul(xs) => Expr::mul(xs.iter().map(|c| subst_depth(c, var, val, next)).collect()),
        Expr::Pow(b, e) => Expr::pow(
            subst_depth(b, var, val, next),
            subst_depth(e, var, val, next),
        ),
        Expr::Func(k, xs) => Expr::func(
            *k,
            xs.iter().map(|c| subst_depth(c, var, val, next)).collect(),
        ),
        Expr::Rel(op, l, r) => Expr::rel(
            *op,
            subst_depth(l, var, val, next),
            subst_depth(r, var, val, next),
        ),
        _ => expr.clone(),
    }
}

pub(super) fn extract_rat_poly(expr: &Expr, var: &SymbolId) -> Option<(UniPoly, UniPoly)> {
    if let Ok(Some(form)) = extract_rational(expr, var) {
        return Some((form.numer, form.denom));
    }
    let exp = canon_expand(expr).ok()?;
    if let Ok(Some(p)) = UniPoly::from_expr(&exp, var) {
        return Some((p, UniPoly::one()));
    }
    extract_rational(&exp, var)
        .ok()
        .flatten()
        .map(|f| (f.numer, f.denom))
}

/// Extracts all exact real roots of `poly`, including nested-radical roots of
/// shifted biquadratic quartics `a*(x + s)^4 + p*(x + s)^2 + q = 0`.
pub(super) fn poly_all_real_crits(poly: &UniPoly) -> Option<Vec<CritPt>> {
    if poly.is_zero() || poly.degree()? == 0 {
        return Some(Vec::new());
    }
    let ext = alg_eq::real_roots(poly).ok()?;
    if !ext.unresolved_real {
        let mut out = Vec::with_capacity(ext.roots.len());
        for (e, _) in ext.roots {
            out.push(crit_from_expr(e)?);
        }
        return sort_dedup_crits(out);
    }
    let fac = factor_unipoly(poly).ok()?;
    let mut out = Vec::new();
    for f in fac.factors {
        let sub = alg_eq::real_roots(&f.poly).ok()?;
        if !sub.unresolved_real {
            for (e, _) in sub.roots {
                out.push(crit_from_expr(e)?);
            }
            continue;
        }
        out.extend(shifted_biquad_roots(&f.poly)?);
    }
    sort_dedup_crits(out)
}

/// Checks if `poly == q^2` in `Q[x]`, returning `q` with positive leading coefficient.
pub(super) fn exact_sqrt_unipoly(poly: &UniPoly) -> Option<UniPoly> {
    if poly.is_zero() {
        return Some(UniPoly::zero());
    }
    let deg = poly.degree()?;
    if !deg.is_multiple_of(2) {
        return None;
    }
    let lr = poly.leading_coeff()?.checked_exact_sqrt().ok()??;
    if deg == 0 {
        return Some(UniPoly::constant(lr));
    }
    let half = deg / 2;
    let two_l = lr.checked_mul(&Rat::from_i64(2)).ok()?;
    let mut q = vec![Rat::zero(); half + 1];
    q[half] = lr;
    for k in (0..half).rev() {
        let mut s = Rat::zero();
        for j in (k + 1)..=half {
            let o = k + half - j;
            if o < half && o > k {
                s = s.checked_add(&q[j].checked_mul(&q[o]).ok()?).ok()?;
            }
        }
        q[k] = poly
            .coeff(k + half)
            .checked_sub(&s)
            .ok()?
            .checked_div(&two_l)
            .ok()?;
    }
    let cand = UniPoly::from_coeffs(q).ok()?;
    (cand.checked_mul(&cand).ok()? == *poly).then_some(cand)
}

/// Extracts exact polynomial/rational domain boundary points from `expr`.
pub(super) fn extract_domain_crits(expr: &Expr, var: &SymbolId) -> Vec<CritPt> {
    let mut out = Vec::new();
    walk_dom_crits(expr, var, &mut out);
    out
}

fn walk_dom_crits(expr: &Expr, var: &SymbolId, out: &mut Vec<CritPt>) {
    match expr {
        Expr::Func(FuncKind::Sqrt | FuncKind::Abs | FuncKind::Ln | FuncKind::Log10, a)
            if a.len() == 1 =>
        {
            push_expr_roots(&a[0], var, out);
        }
        Expr::Func(FuncKind::Root, a) if a.len() == 2 => push_expr_roots(&a[1], var, out),
        Expr::Func(FuncKind::Log, a) if a.len() == 2 => {
            push_expr_roots(&a[0], var, out);
            push_expr_roots(&a[1], var, out);
            push_expr_roots(&Expr::add(vec![a[1].clone(), Expr::int(-1)]), var, out);
        }
        Expr::Pow(b, e) if as_rat(e).is_none_or(|r| !r.is_positive()) => {
            push_expr_roots(b, var, out);
        }
        _ => {}
    }
    let _ = expr.any_child(|c| {
        walk_dom_crits(c, var, out);
        false
    });
}

fn push_expr_roots(expr: &Expr, var: &SymbolId, out: &mut Vec<CritPt>) {
    if !expr.free_symbols().contains(var) {
        return;
    }
    if let Some((num, den)) = extract_rat_poly(expr, var) {
        if let Some(rs) = poly_all_real_crits(&num) {
            out.extend(rs);
        }
        if let Some(rs) = poly_all_real_crits(&den) {
            out.extend(rs);
        }
    } else if let Some(rs) = surd_or_vieta_roots(expr, var) {
        out.extend(rs);
    }
}

/// Returns exact rational `k` if `a == k * b` (without relying on `canon` to cancel `E / E`).
pub(super) fn exact_rat_ratio(a: &Expr, b: &Expr, var: &SymbolId) -> Option<Rat> {
    if super::norm::expr_same(a, b, var) {
        return Some(Rat::one());
    }
    let (ca, core_a) = split_rat_const_factor(a, var)?;
    let (cb, core_b) = split_rat_const_factor(b, var)?;
    if !cb.is_zero() && super::norm::expr_same(&core_a, &core_b, var) {
        return ca.checked_div(&cb).ok();
    }
    if let (Some((n1, d1)), Some((n2, d2))) = (extract_rat_poly(a, var), extract_rat_poly(b, var)) {
        let lhs = n1.checked_mul(&d2).ok()?;
        let rhs = n2.checked_mul(&d1).ok()?;
        if rhs.is_zero() {
            return None;
        }
        let r = lhs
            .leading_coeff()?
            .checked_div(rhs.leading_coeff()?)
            .ok()?;
        let scaled = rhs.checked_mul(&UniPoly::constant(r.clone())).ok()?;
        return (lhs == scaled).then_some(r);
    }
    None
}

fn split_rat_const_factor(expr: &Expr, var: &SymbolId) -> Option<(Rat, Expr)> {
    let mut fs = Vec::new();
    flatten_mul(expr, &mut fs);
    let (mut coef, mut rest) = (Rat::one(), Vec::new());
    for f in fs {
        if let Some(r) = as_rat(f) {
            coef = coef.checked_mul(&r).ok()?;
        } else {
            rest.push(f.clone());
        }
    }
    let _ = var;
    Some((coef, mul_expr(rest)))
}

/// Solves a pure rational, polynomial, `QuadSurd`, or general constant-coeff
/// linear/quadratic/rational relation.
pub(super) fn solve_poly_or_rat(
    raw_input: &Expr,
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Option<RawSet> {
    let diff = diff_expr(left, right);
    let mut crits = if let Some((num, den)) = extract_rat_poly(&diff, var) {
        let mut cs = poly_all_real_crits(&num)?;
        cs.extend(poly_all_real_crits(&den)?);
        cs
    } else if let Some(cs) = surd_or_vieta_roots(&diff, var) {
        cs
    } else {
        rat_eq_const_crits(left, right, var)?
    };
    crits.extend(extract_domain_crits(left, var));
    crits.extend(extract_domain_crits(right, var));
    build_cells_from_crits(raw_input, op, left, right, var, crits)
}

/// Handles `P(x)/Q(x) op c` where `c` is any real constant (`P - c*Q = 0`).
fn rat_eq_const_crits(left: &Expr, right: &Expr, var: &SymbolId) -> Option<Vec<CritPt>> {
    let ((num, den), c) = if !right.free_symbols().contains(var)
        && let Some(nd) = extract_rat_poly(left, var)
    {
        (nd, right)
    } else if !left.free_symbols().contains(var)
        && let Some(nd) = extract_rat_poly(right, var)
    {
        (nd, left)
    } else {
        return None;
    };
    let cleared = diff_expr(
        &num.to_expr(var),
        &Expr::mul(vec![c.clone(), den.to_expr(var)]),
    );
    let mut cs = surd_or_vieta_roots(&cleared, var)?;
    cs.extend(poly_all_real_crits(&den)?);
    Some(cs)
}

pub(super) fn int_from_expr(e: &Expr) -> Option<i64> {
    as_rat(e).and_then(|r| r.is_integer().then(|| r.numer().to_i64())?)
}
