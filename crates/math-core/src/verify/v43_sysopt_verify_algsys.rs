//! Independent TCB verifier for A1, A2, A4, A5 algebraic systems & equations.
//! Strict TCB isolation: independent verification primitives only.
#![forbid(unsafe_code)]

use core::cmp::Ordering;
use std::collections::BTreeMap;

use crate::ast::{
    Answer, BaseSet, Completeness, Confidence, Expr, FuncKind, RelOp, Root, SymbolId,
};
use crate::num::Rat;
use crate::poly::multivar::{Monomial, MultiPoly};
use crate::poly::unipoly::UniPoly;

use super::common::{
    VTuple, v_cmp, v_const_eq, v_const_rat, v_diff, v_flatten_items, v_poly_c1, v_poly_const,
    v_poly_total_deg, v_quad_roots_rat, v_rat_expr, v_sub_one, v_tuple_satisfies, v_tuples_match,
};

pub(super) fn check_alg_sys(problem: &Expr, answer: &Answer) -> Option<Confidence> {
    let syms: Vec<SymbolId> = problem.free_symbols().into_iter().collect();
    let (vars, claimed) = match answer {
        Answer::SolutionTuples {
            vars,
            tuples,
            completeness: Completeness::Complete,
        } if vars == &syms => (vars.as_slice(), tuples.as_slice()),
        Answer::NoSolution {
            base_set: BaseSet::Real,
        } => (syms.as_slice(), &[][..]),
        _ => return None,
    };
    if let Expr::Rel(RelOp::Eq, l, r) = problem {
        let exp = verify_pos_def_prod(l, r, vars)?;
        return v_tuples_match(vars, claimed, &exp).then_some(Confidence::Proved);
    }
    let Expr::System(raw) = problem else {
        return None;
    };
    let items = v_flatten_items(raw);
    let expected = match vars.len() {
        2 => verify_biquad(&items, vars).or_else(|| verify_amgm_cubic(&items, vars)),
        3 => super::algsys_ext_v::verify_circle_sq(&items, vars),
        _ => None,
    }?;
    v_tuples_match(vars, claimed, &expected).then_some(Confidence::Proved)
}

pub(super) fn check_alg_roots(problem: &Expr, roots: &[Root]) -> bool {
    if let Expr::System(raw) = problem {
        return super::algsys_ext_v::verify_chebyshev_01(&v_flatten_items(raw), roots);
    }
    if let Expr::Rel(RelOp::Eq, l, r) = problem {
        return super::algsys_ext_v::verify_common_exp_pow(l, r, roots);
    }
    false
}

fn verify_biquad(items: &[Expr], syms: &[SymbolId]) -> Option<Vec<VTuple>> {
    if items.len() != 2
        || !items
            .iter()
            .all(|e| matches!(e, Expr::Rel(RelOp::Eq, _, _)))
    {
        return None;
    }
    let (x, y) = (&syms[0], &syms[1]);
    let (u, v) = (SymbolId::new("__vu"), SymbolId::new("__vv"));
    let uv_ps: Vec<MultiPoly> = items
        .iter()
        .map(|eq| v_halve_biquad_eq(eq, x, y, &u, &v))
        .collect::<Option<Vec<_>>>()?;
    let sols = v_solve_lin_quad(&uv_ps[0], &uv_ps[1], &u, &v)?;
    let mut out = Vec::new();
    for (ue, ve) in sols {
        if v_cmp(&ue, &Expr::int(0)) == Some(Ordering::Less)
            || v_cmp(&ve, &Expr::int(0)) == Some(Ordering::Less)
        {
            continue;
        }
        for xv in v_pm_sqrt_e(&ue) {
            for yv in v_pm_sqrt_e(&ve) {
                let env = BTreeMap::from([(x.clone(), xv.clone()), (y.clone(), yv)]);
                if v_tuple_satisfies(items, &env) {
                    v_push(&mut out, env);
                }
            }
        }
    }
    Some(out)
}

fn v_halve_biquad_eq(
    eq: &Expr,
    x: &SymbolId,
    y: &SymbolId,
    u: &SymbolId,
    v: &SymbolId,
) -> Option<MultiPoly> {
    let Expr::Rel(RelOp::Eq, l, r) = eq else {
        return None;
    };
    let mp = MultiPoly::from_expr(&v_diff(l, r)).ok()??;
    let mut terms = BTreeMap::new();
    for (mono, coeff) in mp.terms() {
        let mut nm = Monomial::new();
        for (s, &ex) in mono {
            if ex % 2 != 0 {
                return None;
            }
            let t = if s == x {
                u
            } else if s == y {
                v
            } else {
                return None;
            };
            nm.insert(t.clone(), ex / 2);
        }
        terms.insert(nm, coeff.clone());
    }
    let hp = MultiPoly::from_terms(terms).ok()?;
    (!hp.is_zero() && v_poly_total_deg(&hp) <= 2).then_some(hp)
}

fn v_pm_sqrt_e(e: &Expr) -> Vec<Expr> {
    if v_cmp(e, &Expr::int(0)) == Some(Ordering::Equal) {
        return vec![Expr::int(0)];
    }
    let sq = Expr::func(FuncKind::Sqrt, vec![e.clone()]);
    vec![Expr::mul(vec![Expr::int(-1), sq.clone()]), sq]
}

fn v_solve_lin_quad(
    p1: &MultiPoly,
    p2: &MultiPoly,
    u: &SymbolId,
    v: &SymbolId,
) -> Option<Vec<(Expr, Expr)>> {
    for (lin, quad) in [(p1, p2), (p2, p1)] {
        if v_poly_total_deg(lin) != 1 {
            continue;
        }
        let (cu, cv, c0) = (
            v_poly_c1(lin, u, 1),
            v_poly_c1(lin, v, 1),
            v_poly_const(lin),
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
                v_rat_expr(&co.neg_val().checked_div(&cp).ok()?),
                Expr::Symbol(oth.clone()),
            ]),
            v_rat_expr(&c0.neg_val().checked_div(&cp).ok()?),
        ]);
        let up = UniPoly::from_expr(&v_sub_one(&quad.to_expr(), piv, &sub_e), oth).ok()??;
        if up.is_zero() || up.degree()? > 2 {
            return None;
        }
        return Some(
            v_quad_roots_rat(&up.coeff(2), &up.coeff(1), &up.coeff(0))?
                .into_iter()
                .map(|r| {
                    let pv = v_sub_one(&sub_e, oth, &r);
                    if piv == u { (pv, r) } else { (r, pv) }
                })
                .collect(),
        );
    }
    None
}

fn verify_pos_def_prod(l: &Expr, r: &Expr, syms: &[SymbolId]) -> Option<Vec<VTuple>> {
    if syms.len() != 2 {
        return None;
    }
    let (x, y) = (&syms[0], &syms[1]);
    for (pe, re) in [(l, r), (r, l)] {
        let Some(cv) = v_const_rat(re) else { continue };
        let Expr::Mul(facs) = pe else { continue };
        if facs.len() != 2 {
            continue;
        }
        for (i, j) in [(0, 1), (1, 0)] {
            let (Ok(Some(px)), Ok(Some(qy))) = (
                UniPoly::from_expr(&facs[i], x),
                UniPoly::from_expr(&facs[j], y),
            ) else {
                continue;
            };
            if px.degree() != Some(2)
                || qy.degree() != Some(2)
                || !px.coeff(2).is_positive()
                || !qy.coeff(2).is_positive()
            {
                continue;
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
                continue;
            }
            return match cv.cmp(&m1.checked_mul(&m2).ok()?) {
                Ordering::Greater => None,
                Ordering::Less => Some(Vec::new()),
                Ordering::Equal => Some(vec![BTreeMap::from([
                    (x.clone(), v_rat_expr(&x0)),
                    (y.clone(), v_rat_expr(&y0)),
                ])]),
            };
        }
    }
    None
}

fn verify_amgm_cubic(items: &[Expr], syms: &[SymbolId]) -> Option<Vec<VTuple>> {
    if items.len() != 2
        || !items
            .iter()
            .all(|e| matches!(e, Expr::Rel(RelOp::Eq, _, _)))
    {
        return None;
    }
    let mps: Vec<MultiPoly> = items
        .iter()
        .map(|eq| match eq {
            Expr::Rel(RelOp::Eq, l, r) => MultiPoly::from_expr(&v_diff(l, r)).ok().flatten(),
            _ => None,
        })
        .collect::<Option<Vec<_>>>()?;
    for (i1, i2) in [(0, 1), (1, 0)] {
        for &(xi, yi) in &[(0usize, 1usize), (1, 0)] {
            let (x, y) = (&syms[xi], &syms[yi]);
            if let Some(ts) = check_amgm_pair(items, &mps[i1], &mps[i2], x, y) {
                return Some(ts);
            }
        }
    }
    None
}

fn check_amgm_pair(
    items: &[Expr],
    p1: &MultiPoly,
    p2: &MultiPoly,
    x: &SymbolId,
    y: &SymbolId,
) -> Option<Vec<VTuple>> {
    let m = v_amgm_y_bound(p1, x, y)?;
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
    let yv = if qx.coeff(2).is_positive() && q0 == m3 {
        m.neg_val()
    } else if qx.coeff(2).is_negative() && q0 == m3.neg_val() {
        m
    } else {
        return None;
    };
    let env = BTreeMap::from([(x.clone(), v_rat_expr(&x0)), (y.clone(), v_rat_expr(&yv))]);
    Some(if v_tuple_satisfies(items, &env) {
        vec![env]
    } else {
        Vec::new()
    })
}

fn v_amgm_y_bound(p1: &MultiPoly, x: &SymbolId, y: &SymbolId) -> Option<Rat> {
    let c1 = p1.coeffs_in(y);
    if c1.len() != 2 || !c1.contains_key(&2) || !c1.contains_key(&0) {
        return None;
    }
    let qd = UniPoly::from_expr(&c1[&2].to_expr(), x).ok()??;
    let qn = UniPoly::from_expr(&c1[&0].to_expr(), x)
        .ok()??
        .checked_neg()
        .ok()?;
    if qd.degree() != Some(2)
        || !qd.coeff(1).is_zero()
        || qn.degree() != Some(1)
        || !qn.coeff(0).is_zero()
    {
        return None;
    }
    let (a, c, b) = (qd.coeff(2), qd.coeff(0), qn.coeff(1));
    if !a.is_positive() || !c.is_positive() || b.is_zero() {
        return None;
    }
    let r = a.checked_mul(&c).ok()?.checked_exact_sqrt().ok()??;
    b.abs()
        .checked_div(&r.checked_mul(&Rat::from_i64(2)).ok()?)
        .ok()?
        .checked_exact_sqrt()
        .ok()?
}

fn v_push(out: &mut Vec<VTuple>, env: VTuple) {
    if !out.iter().any(|p| {
        p.len() == env.len()
            && p.iter()
                .all(|(k, v)| env.get(k).is_some_and(|w| v_const_eq(v, w)))
    }) {
        out.push(env);
    }
}
