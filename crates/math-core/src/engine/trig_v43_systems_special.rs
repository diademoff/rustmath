//! Special multivariable trigonometric system routes:
//! 1. 3-variable tangent product with unit angle sum (`tan(x)*tan(z) = A,
//!    tan(y)*tan(z) = B, x + y + z = m*pi`).
//! 2. Coupled `(sin(x) = f(y), cos(x) = g(y))` Pythagorean elimination.

#![forbid(unsafe_code)]

use core::cmp::Ordering;
use std::collections::BTreeMap;

use crate::ast::{Expr, FuncKind, MathConst, RelOp, SymbolId};
use crate::canon::surd::QuadSurd;
use crate::canon::{canon, canon_expand};
use crate::num::Rat;

use super::super::alg_eq::difference;
use super::super::m3_trig_eq_forms::{flatten_add, linear_argument, split_coefficient};
use super::super::m3_trig_eq_values::{self, ValueFamilies};
use super::ext::{
    TrigOutcome, Tuple, atan2_exact, extract_quad_coeffs, fresh_params, pi_expr, pi_multiple,
    replace_expr, solve_quad_expr, sqrt_surd, sub_var,
};

// ---- 3-variable tangent product + angle sum ----------------------------

pub(super) fn try_3var_tan_sum(
    eqs: &[Expr],
    vars: &[SymbolId],
    prob: &Expr,
) -> Option<TrigOutcome> {
    if eqs.len() != 3 || vars.len() != 3 {
        return None;
    }
    let (sum_idx, c_pi) = eqs
        .iter()
        .enumerate()
        .find_map(|(i, e)| parse_3var_unit_sum(e, vars).map(|c| (i, c)))?;
    if !c_pi.is_integer() {
        return None;
    }
    let others: Vec<&Expr> = eqs
        .iter()
        .enumerate()
        .filter(|(i, _)| *i != sum_idx)
        .map(|(_, e)| e)
        .collect();
    let (p0, p1) = (
        parse_tan_prod_2(others[0], vars)?,
        parse_tan_prod_2(others[1], vars)?,
    );
    let (x, y, z, a, b) = align_shared_tan_var(p0, p1)?;
    let disc = a
        .checked_mul(&b)
        .ok()?
        .checked_sub(&a.checked_add(&b).ok()?)
        .ok()?;
    if disc.sign_real().ok()? != Ordering::Greater {
        return Some(TrigOutcome::NoSolution("trig_sys_no_solution"));
    }
    let tuples = build_3var_tan_tuples(&x, &y, &z, &a, &b, &c_pi, &sqrt_surd(&disc)?, prob)?;
    Some(TrigOutcome::Tuples(tuples, "trig_sys_linear_subst"))
}

#[allow(clippy::too_many_arguments)]
fn build_3var_tan_tuples(
    x: &SymbolId,
    y: &SymbolId,
    z: &SymbolId,
    a: &QuadSurd,
    b: &QuadSurd,
    c_pi: &Rat,
    w_pos: &QuadSurd,
    prob: &Expr,
) -> Option<Vec<Tuple>> {
    let w_neg = QuadSurd::from_rat(&Rat::zero()).checked_sub(w_pos).ok()?;
    let params = fresh_params(prob, 2);
    let (pk, pm) = (params.first()?.clone(), params.get(1)?.clone());
    let pi = Expr::constant(MathConst::Pi);
    let c_expr = pi_expr(c_pi);
    let mut out = Vec::new();
    for w in [w_pos.clone(), w_neg] {
        let (u, v) = (a.checked_div(&w).ok()?, b.checked_div(&w).ok()?);
        let xb = m3_trig_eq_values::principal_angle(FuncKind::Tan, &u);
        let yb = m3_trig_eq_values::principal_angle(FuncKind::Tan, &v);
        let xv = canon(&Expr::add(vec![
            xb,
            Expr::mul(vec![pi.clone(), Expr::Symbol(pk.clone())]),
        ]))
        .ok()?;
        let yv = canon(&Expr::add(vec![
            yb,
            Expr::mul(vec![pi.clone(), Expr::Symbol(pm.clone())]),
        ]))
        .ok()?;
        let zv = canon(&Expr::add(vec![
            c_expr.clone(),
            Expr::mul(vec![Expr::int(-1), xv.clone()]),
            Expr::mul(vec![Expr::int(-1), yv.clone()]),
        ]))
        .ok()?;
        let mut t = BTreeMap::new();
        t.insert(x.clone(), xv);
        t.insert(y.clone(), yv);
        t.insert(z.clone(), zv);
        out.push(t);
    }
    Some(out)
}

fn parse_3var_unit_sum(eq: &Expr, vars: &[SymbolId]) -> Option<Rat> {
    let Expr::Rel(RelOp::Eq, l, r) = eq else {
        return None;
    };
    let diff = canon_expand(&difference(l, r)).ok()?;
    let mut coeffs: BTreeMap<SymbolId, Rat> = BTreeMap::new();
    let mut const_terms = Vec::new();
    for term in flatten_add(&diff) {
        if term.free_symbols().is_empty() {
            const_terms.push(term);
            continue;
        }
        let (c, core) = split_coefficient(&term);
        if !c.b().is_zero() {
            return None;
        }
        let Expr::Symbol(s) = core else { return None };
        if !vars.contains(&s) {
            return None;
        }
        let entry = coeffs.entry(s).or_insert_with(Rat::zero);
        *entry = entry.checked_add(c.a()).ok()?;
    }
    if coeffs.len() != 3 {
        return None;
    }
    let first = coeffs.values().next()?.clone();
    if first.is_zero() || !coeffs.values().all(|c| *c == first) {
        return None;
    }
    let c_expr = if const_terms.is_empty() {
        Expr::int(0)
    } else {
        Expr::add(const_terms)
    };
    pi_multiple(&c_expr)?.neg_val().checked_div(&first).ok()
}

fn parse_tan_prod_2(eq: &Expr, vars: &[SymbolId]) -> Option<(SymbolId, SymbolId, QuadSurd)> {
    let Expr::Rel(RelOp::Eq, l, r) = eq else {
        return None;
    };
    let (lhs, rhs) = if r.free_symbols().is_empty() {
        (l.as_ref(), r.as_ref())
    } else if l.free_symbols().is_empty() {
        (r.as_ref(), l.as_ref())
    } else {
        return None;
    };
    let val = QuadSurd::try_from_expr(&canon(rhs).ok()?).ok()??;
    let (c, core) = split_coefficient(&canon_expand(lhs).ok()?);
    let Expr::Mul(xs) = core else { return None };
    if xs.len() != 2 {
        return None;
    }
    let (Expr::Func(FuncKind::Tan, a1), Expr::Func(FuncKind::Tan, a2)) = (&xs[0], &xs[1]) else {
        return None;
    };
    let ([Expr::Symbol(s1)], [Expr::Symbol(s2)]) = (a1.as_slice(), a2.as_slice()) else {
        return None;
    };
    if s1 != s2 && vars.contains(s1) && vars.contains(s2) {
        Some((s1.clone(), s2.clone(), val.checked_div(&c).ok()?))
    } else {
        None
    }
}

fn align_shared_tan_var(
    p0: (SymbolId, SymbolId, QuadSurd),
    p1: (SymbolId, SymbolId, QuadSurd),
) -> Option<(SymbolId, SymbolId, SymbolId, QuadSurd, QuadSurd)> {
    let ((a1, a2, v0), (b1, b2, v1)) = (p0, p1);
    if a1 == b1 && a2 != b2 {
        Some((a2, b2, a1, v0, v1))
    } else if a1 == b2 && a2 != b1 {
        Some((a2, b1, a1, v0, v1))
    } else if a2 == b1 && a1 != b2 {
        Some((a1, b2, a2, v0, v1))
    } else if a2 == b2 && a1 != b1 {
        Some((a1, b1, a2, v0, v1))
    } else {
        None
    }
}

// ---- sin(x) = f(y), cos(x) = g(y) Pythagorean elimination --------------

pub(super) fn try_sin_cos_same_var(
    eqs: &[Expr],
    x: &SymbolId,
    y: &SymbolId,
    prob: &Expr,
) -> Option<TrigOutcome> {
    try_sin_cos_dir(eqs, x, y, prob).or_else(|| try_sin_cos_dir(eqs, y, x, prob))
}

fn try_sin_cos_dir(eqs: &[Expr], x: &SymbolId, y: &SymbolId, prob: &Expr) -> Option<TrigOutcome> {
    let (f_sin, f_cos) = match (isolate_sin_cos(&eqs[0], x), isolate_sin_cos(&eqs[1], x)) {
        (Some((FuncKind::Sin, a)), Some((FuncKind::Cos, b))) => (a, b),
        (Some((FuncKind::Cos, b)), Some((FuncKind::Sin, a))) => (a, b),
        _ => return None,
    };
    if f_sin.free_symbols().contains(x) || f_cos.free_symbols().contains(x) {
        return None;
    }
    let y_sols = solve_pythagorean_y(&f_sin, &f_cos, y)?;
    let params = fresh_params(prob, 2);
    let (pk, pm) = (params.first()?.clone(), params.get(1)?.clone());
    let two_pi = pi_expr(&Rat::from_i64(2));
    let mut out = Vec::new();
    for (yb, yp) in y_sols {
        let s0 = QuadSurd::try_from_expr(&canon(&sub_var(&f_sin, y, &yb)).ok()?).ok()??;
        let c0 = QuadSurd::try_from_expr(&canon(&sub_var(&f_cos, y, &yb)).ok()?).ok()??;
        let x0 = atan2_exact(&s0, &c0)?;
        let y_expr = canon(&Expr::add(vec![
            yb,
            Expr::mul(vec![yp, Expr::Symbol(pm.clone())]),
        ]))
        .ok()?;
        let x_expr = canon(&Expr::add(vec![
            x0,
            Expr::mul(vec![two_pi.clone(), Expr::Symbol(pk.clone())]),
        ]))
        .ok()?;
        let mut t = BTreeMap::new();
        t.insert(x.clone(), x_expr);
        t.insert(y.clone(), y_expr);
        if !out.contains(&t) {
            out.push(t);
        }
    }
    Some(if out.is_empty() {
        TrigOutcome::NoSolution("trig_sys_no_solution")
    } else {
        TrigOutcome::Tuples(out, "trig_sys_pythagorean")
    })
}

fn isolate_sin_cos(eq: &Expr, x: &SymbolId) -> Option<(FuncKind, Expr)> {
    let Expr::Rel(RelOp::Eq, l, r) = eq else {
        return None;
    };
    for (lhs, rhs) in [(l.as_ref(), r.as_ref()), (r.as_ref(), l.as_ref())] {
        if let Expr::Func(k @ (FuncKind::Sin | FuncKind::Cos), a) = lhs
            && let [Expr::Symbol(s)] = a.as_slice()
            && s == x
            && !rhs.free_symbols().contains(x)
        {
            return Some((*k, rhs.clone()));
        }
    }
    None
}

fn solve_pythagorean_y(f: &Expr, g: &Expr, y: &SymbolId) -> Option<Vec<(Expr, Expr)>> {
    let sy = Expr::func(FuncKind::Sin, vec![Expr::Symbol(y.clone())]);
    let cy = Expr::func(FuncKind::Cos, vec![Expr::Symbol(y.clone())]);
    let sum_sq = Expr::add(vec![
        Expr::pow(expand_sin2y(f, y, &sy, &cy), Expr::int(2)),
        Expr::pow(expand_sin2y(g, y, &sy, &cy), Expr::int(2)),
        Expr::int(-1),
    ]);
    let cos2_to = Expr::add(vec![
        Expr::int(1),
        Expr::mul(vec![Expr::int(-1), Expr::pow(sy.clone(), Expr::int(2))]),
    ]);
    let norm = canon_expand(&replace_expr(
        &sum_sq,
        &Expr::pow(cy, Expr::int(2)),
        &cos2_to,
    ))
    .ok()?;
    let w_sym = SymbolId::new("__w_trig");
    let poly_w = canon_expand(&replace_expr(
        &norm,
        &Expr::pow(sy, Expr::int(2)),
        &Expr::Symbol(w_sym.clone()),
    ))
    .ok()?;
    if poly_w.free_symbols().contains(y) {
        return None;
    }
    let (a, b, c) = extract_quad_coeffs(&poly_w, &w_sym)?;
    lift_sin_sq_roots(&solve_quad_expr(&a, &b, &c)?)
}

fn expand_sin2y(e: &Expr, y: &SymbolId, sy: &Expr, cy: &Expr) -> Expr {
    match e {
        Expr::Func(FuncKind::Sin, a)
            if a.len() == 1
                && linear_argument(&a[0], y)
                    .is_some_and(|(k, b)| k == Rat::from_i64(2) && b == Expr::int(0)) =>
        {
            Expr::mul(vec![Expr::int(2), sy.clone(), cy.clone()])
        }
        _ => e.clone(),
    }
}

fn lift_sin_sq_roots(w_roots: &[Expr]) -> Option<Vec<(Expr, Expr)>> {
    let mut out = Vec::new();
    for wr in w_roots {
        let ws = QuadSurd::try_from_expr(wr).ok()??;
        let Some(sv) = sqrt_surd(&ws) else { continue };
        let neg_sv = QuadSurd::from_rat(&Rat::zero()).checked_sub(&sv).ok()?;
        let vals = if sv.is_zero() {
            vec![sv]
        } else {
            vec![sv, neg_sv]
        };
        for v in vals {
            if let ValueFamilies::Families(fams) = m3_trig_eq_values::solve_value(FuncKind::Sin, &v)
            {
                for fam in fams {
                    if !out.contains(&fam) {
                        out.push(fam);
                    }
                }
            }
        }
    }
    Some(out)
}
