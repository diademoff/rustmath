//! Non-parametric algebraic systems & equations (A1, A2, A4, A5):
//! biquadratic 2-var, positive-definite product, AM-GM rational-cubic,
//! 3-var circle-square, Chebyshev `[0, 1]` product, and common-exponent power eq.
#![forbid(unsafe_code)]

use core::cmp::Ordering;
use std::collections::BTreeMap;

use crate::ast::{Expr, RelOp, RuleId, SymbolId};
use crate::num::Rat;
use crate::poly::multivar::{Monomial, MultiPoly};
use crate::poly::unipoly::UniPoly;

use super::common::{
    Tuple, clean, const_rat, dedup_tuples, diff_expr, exact_cmp, flatten_items, neg_expr,
    poly_coeff_1, poly_const, poly_total_degree, rat_expr, solve_quad_rat, sqrt_expr, sub_one,
    tuple_ok,
};

pub(super) struct AlgSysAns {
    pub(super) vars: Vec<SymbolId>,
    pub(super) tuples: Vec<Tuple>,
    pub(super) rule: RuleId,
}

pub(super) struct AlgRootAns {
    pub(super) var: SymbolId,
    pub(super) roots: Vec<Expr>,
    pub(super) rule: RuleId,
}

pub(super) fn try_solve_alg_sys(input: &Expr) -> Option<AlgSysAns> {
    if let Expr::Rel(RelOp::Eq, l, r) = input {
        return try_pos_def_product(l, r);
    }
    let Expr::System(raw) = input else {
        return None;
    };
    let items = flatten_items(raw);
    let syms: Vec<SymbolId> = input.free_symbols().into_iter().collect();
    match syms.len() {
        2 => try_biquad_2var(&items, &syms).or_else(|| try_amgm_rat_cubic(&items, &syms)),
        3 => super::algsys_ext::try_circle_square_3var(&items, &syms),
        _ => None,
    }
}

pub(super) fn try_solve_alg_roots(input: &Expr) -> Option<AlgRootAns> {
    if let Expr::System(raw) = input {
        return super::algsys_ext::try_chebyshev_01(&flatten_items(raw));
    }
    if let Expr::Rel(RelOp::Eq, l, r) = input {
        return super::algsys_ext::try_common_exp_pow(l, r);
    }
    None
}

/// A1: Biquadratic 2-var polynomial system (all exponents even in `x` and `y`).
fn try_biquad_2var(items: &[Expr], syms: &[SymbolId]) -> Option<AlgSysAns> {
    if items.len() != 2
        || !items
            .iter()
            .all(|e| matches!(e, Expr::Rel(RelOp::Eq, _, _)))
    {
        return None;
    }
    let (x, y) = (&syms[0], &syms[1]);
    let (u, v) = (SymbolId::new("__bu"), SymbolId::new("__bv"));
    let mut uv_polys = Vec::with_capacity(2);
    for eq in items {
        let Expr::Rel(RelOp::Eq, l, r) = eq else {
            return None;
        };
        let mp = MultiPoly::from_expr(&diff_expr(l, r)).ok()??;
        let halved = halve_even_poly(&mp, x, y, &u, &v)?;
        if halved.is_zero() || poly_total_degree(&halved) > 2 {
            return None;
        }
        uv_polys.push(halved);
    }
    let sols = solve_lin_quad_2var(&uv_polys[0], &uv_polys[1], &u, &v)?;
    let mut tuples = Vec::new();
    for (uv, vv) in sols {
        if exact_cmp(&uv, &Expr::int(0)) == Some(Ordering::Less)
            || exact_cmp(&vv, &Expr::int(0)) == Some(Ordering::Less)
        {
            continue;
        }
        let xs = plus_minus_sqrt(&uv);
        let ys = plus_minus_sqrt(&vv);
        for xv in &xs {
            for yv in &ys {
                let env = BTreeMap::from([(x.clone(), xv.clone()), (y.clone(), yv.clone())]);
                if tuple_ok(items, &env) {
                    tuples.push(env);
                }
            }
        }
    }
    Some(AlgSysAns {
        vars: syms.to_vec(),
        tuples: dedup_tuples(syms, tuples),
        rule: RuleId::new("sys_v43_sym_diff"),
    })
}

fn halve_even_poly(
    mp: &MultiPoly,
    x: &SymbolId,
    y: &SymbolId,
    u: &SymbolId,
    v: &SymbolId,
) -> Option<MultiPoly> {
    let mut terms = BTreeMap::new();
    for (mono, coeff) in mp.terms() {
        let mut nm = Monomial::new();
        for (sym, &exp) in mono {
            if exp % 2 != 0 {
                return None;
            }
            let target = if sym == x {
                u
            } else if sym == y {
                v
            } else {
                return None;
            };
            nm.insert(target.clone(), exp / 2);
        }
        terms.insert(nm, coeff.clone());
    }
    MultiPoly::from_terms(terms).ok()
}

fn solve_lin_quad_2var(
    p1: &MultiPoly,
    p2: &MultiPoly,
    u: &SymbolId,
    v: &SymbolId,
) -> Option<Vec<(Expr, Expr)>> {
    for (lin, quad) in [(p1, p2), (p2, p1)] {
        if poly_total_degree(lin) != 1 {
            continue;
        }
        let (cu, cv, c0) = (
            poly_coeff_1(lin, u, 1),
            poly_coeff_1(lin, v, 1),
            poly_const(lin),
        );
        let (piv, oth, cp, co) = if !cu.is_zero() {
            (u, v, cu, cv)
        } else if !cv.is_zero() {
            (v, u, cv, cu)
        } else {
            return None;
        };
        let sub_e = Expr::add(vec![
            Expr::mul(vec![
                rat_expr(&co.neg_val().checked_div(&cp).ok()?),
                Expr::Symbol(oth.clone()),
            ]),
            rat_expr(&c0.neg_val().checked_div(&cp).ok()?),
        ]);
        let up = UniPoly::from_expr(&sub_one(&quad.to_expr(), piv, &sub_e), oth).ok()??;
        if up.is_zero() || up.degree()? > 2 {
            return None;
        }
        let mut out = Vec::new();
        for r in solve_quad_rat(&up.coeff(2), &up.coeff(1), &up.coeff(0))? {
            let pv = clean(&sub_one(&sub_e, oth, &r));
            out.push(if piv == u { (pv, r) } else { (r, pv) });
        }
        return Some(out);
    }
    None
}

fn plus_minus_sqrt(val: &Expr) -> Vec<Expr> {
    if exact_cmp(val, &Expr::int(0)) == Some(Ordering::Equal) {
        return vec![Expr::int(0)];
    }
    let pos = clean(&sqrt_expr(val.clone()));
    vec![clean(&neg_expr(pos.clone())), pos]
}

/// A2a: Single 2-var equation `P(x)*Q(y) = C` with `min P * min Q == C` (or `> C`).
fn try_pos_def_product(l: &Expr, r: &Expr) -> Option<AlgSysAns> {
    let mut syms: Vec<SymbolId> = l.free_symbols().into_iter().collect();
    for s in r.free_symbols() {
        if !syms.contains(&s) {
            syms.push(s);
        }
    }
    syms.sort();
    if syms.len() != 2 {
        return None;
    }
    let (x, y) = (&syms[0], &syms[1]);
    for (prod_e, rhs_e) in [(l, r), (r, l)] {
        let Some(c_val) = const_rat(rhs_e) else {
            continue;
        };
        let Expr::Mul(facs) = prod_e else { continue };
        if facs.len() != 2 {
            continue;
        }
        for (i, j) in [(0, 1), (1, 0)] {
            if let Some(ans) = solve_pos_def_factors(&facs[i], &facs[j], &c_val, &syms, x, y) {
                return Some(ans);
            }
        }
    }
    None
}

fn solve_pos_def_factors(
    fx: &Expr,
    fy: &Expr,
    c_val: &Rat,
    syms: &[SymbolId],
    x: &SymbolId,
    y: &SymbolId,
) -> Option<AlgSysAns> {
    let (px, qy) = (
        UniPoly::from_expr(fx, x).ok()??,
        UniPoly::from_expr(fy, y).ok()??,
    );
    if px.degree() != Some(2)
        || qy.degree() != Some(2)
        || !px.coeff(2).is_positive()
        || !qy.coeff(2).is_positive()
    {
        return None;
    }
    let two = Rat::from_i64(2);
    let x0 = px
        .coeff(1)
        .neg_val()
        .checked_div(&px.coeff(2).checked_mul(&two).ok()?)
        .ok()?;
    let y0 = qy
        .coeff(1)
        .neg_val()
        .checked_div(&qy.coeff(2).checked_mul(&two).ok()?)
        .ok()?;
    let (m1, m2) = (px.eval_rat(&x0).ok()?, qy.eval_rat(&y0).ok()?);
    if !m1.is_positive() || !m2.is_positive() {
        return None;
    }
    let tuples = match c_val.cmp(&m1.checked_mul(&m2).ok()?) {
        Ordering::Greater => return None,
        Ordering::Less => Vec::new(),
        Ordering::Equal => vec![BTreeMap::from([
            (x.clone(), rat_expr(&x0)),
            (y.clone(), rat_expr(&y0)),
        ])],
    };
    Some(AlgSysAns {
        vars: syms.to_vec(),
        tuples,
        rule: RuleId::new("sys_v43_sym_sos"),
    })
}

/// A2b: `{(a*x^2 + c)*y^2 = b*x, d*x^2 + e*x + f + s*y^3 = 0}` AM-GM squeeze.
fn try_amgm_rat_cubic(items: &[Expr], syms: &[SymbolId]) -> Option<AlgSysAns> {
    if items.len() != 2
        || !items
            .iter()
            .all(|e| matches!(e, Expr::Rel(RelOp::Eq, _, _)))
    {
        return None;
    }
    let mps: Vec<MultiPoly> = items
        .iter()
        .map(|eq| {
            let Expr::Rel(RelOp::Eq, l, r) = eq else {
                return None;
            };
            MultiPoly::from_expr(&diff_expr(l, r)).ok().flatten()
        })
        .collect::<Option<Vec<_>>>()?;
    for (i1, i2) in [(0, 1), (1, 0)] {
        for &(xi, yi) in &[(0usize, 1usize), (1, 0)] {
            let (x, y) = (&syms[xi], &syms[yi]);
            if let Some(ans) = solve_amgm_pair(items, syms, &mps[i1], &mps[i2], x, y) {
                return Some(ans);
            }
        }
    }
    None
}

fn solve_amgm_pair(
    items: &[Expr],
    syms: &[SymbolId],
    p1: &MultiPoly,
    p2: &MultiPoly,
    x: &SymbolId,
    y: &SymbolId,
) -> Option<AlgSysAns> {
    let m = extract_amgm_y_bound(p1, x, y)?;
    let m3 = m.checked_pow(3).ok()?;
    let c2 = p2.coeffs_in(y);
    if c2.len() != 2 || !c2.contains_key(&3) || !c2.contains_key(&0) {
        return None;
    }
    let s = c2[&3].as_constant()?.clone();
    let qx = UniPoly::from_expr(&c2[&0].to_expr(), x)
        .ok()??
        .checked_scale(&Rat::one().checked_div(&s).ok()?)
        .ok()?;
    if qx.degree() != Some(2) {
        return None;
    }
    let x0 = qx
        .coeff(1)
        .neg_val()
        .checked_div(&qx.coeff(2).checked_mul(&Rat::from_i64(2)).ok()?)
        .ok()?;
    let q0 = qx.eval_rat(&x0).ok()?;
    let y_val = if qx.coeff(2).is_positive() && q0 == m3 {
        m.neg_val()
    } else if qx.coeff(2).is_negative() && q0 == m3.neg_val() {
        m
    } else {
        return None;
    };
    let env = BTreeMap::from([(x.clone(), rat_expr(&x0)), (y.clone(), rat_expr(&y_val))]);
    let tuples = if tuple_ok(items, &env) {
        vec![env]
    } else {
        Vec::new()
    };
    Some(AlgSysAns {
        vars: syms.to_vec(),
        tuples,
        rule: RuleId::new("sys_v43_sym_sos"),
    })
}

fn extract_amgm_y_bound(p1: &MultiPoly, x: &SymbolId, y: &SymbolId) -> Option<Rat> {
    let c1 = p1.coeffs_in(y);
    if c1.len() != 2 || !c1.contains_key(&2) || !c1.contains_key(&0) {
        return None;
    }
    let q_den = UniPoly::from_expr(&c1[&2].to_expr(), x).ok()??;
    let q_num = UniPoly::from_expr(&c1[&0].to_expr(), x)
        .ok()??
        .checked_neg()
        .ok()?;
    if q_den.degree() != Some(2)
        || !q_den.coeff(1).is_zero()
        || q_num.degree() != Some(1)
        || !q_num.coeff(0).is_zero()
    {
        return None;
    }
    let (a, c, b) = (q_den.coeff(2), q_den.coeff(0), q_num.coeff(1));
    if !a.is_positive() || !c.is_positive() || b.is_zero() {
        return None;
    }
    let r = a.checked_mul(&c).ok()?.checked_exact_sqrt().ok()??;
    let max_y2 = b
        .abs()
        .checked_div(&r.checked_mul(&Rat::from_i64(2)).ok()?)
        .ok()?;
    max_y2.checked_exact_sqrt().ok()?
}
