//! Independent TCB verifier for RA5b–e 2-var `abs`/radical systems.
#![forbid(unsafe_code)]

use core::cmp::Ordering;
use std::collections::BTreeMap;

use crate::ast::{Answer, BaseSet, Completeness, Confidence, Expr, FuncKind, RelOp, SymbolId};
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;

use super::common::{
    VTuple, v_cmp, v_const_eq, v_const_rat, v_diff, v_flatten_items, v_flip_rel, v_poly_c1,
    v_poly_const, v_poly_total_deg, v_quad_roots_rat, v_rat_expr, v_sub_one, v_tuple_satisfies,
    v_tuples_match,
};
use super::radabs_abs_v::v_abs_lin;

/// Verifies RA5b–e 2-var `abs`/radical systems.
pub(super) fn check_abs_2var(problem: &Expr, answer: &Answer) -> Option<Confidence> {
    let Expr::System(raw) = problem else {
        return None;
    };
    let items = v_flatten_items(raw);
    let syms: Vec<SymbolId> = problem.free_symbols().into_iter().collect();
    if syms.len() != 2 {
        return None;
    }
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
    let expected = super::radabs_abs_v::verify_abs_circle(&items, vars)
        .or_else(|| verify_abs_lin_sqrt(&items, vars))
        .or_else(|| verify_abs_diamond(&items, vars))
        .or_else(|| verify_decoupled_abs(&items, vars))?;
    v_tuples_match(vars, claimed, &expected).then_some(Confidence::Proved)
}

fn verify_abs_lin_sqrt(items: &[Expr], syms: &[SymbolId]) -> Option<Vec<VTuple>> {
    if items.len() != 2 {
        return None;
    }
    let (x, y) = (&syms[0], &syms[1]);
    for (ai, si) in [(0, 1), (1, 0)] {
        let (Expr::Rel(RelOp::Eq, al, ar), Expr::Rel(RelOp::Eq, sl, sr)) = (&items[ai], &items[si])
        else {
            continue;
        };
        let (l1, c, l2) = v_lin_func(&v_diff(al, ar), FuncKind::Abs)?;
        let (l3, d, l4) = v_lin_func(&v_diff(sl, sr), FuncKind::Sqrt)?;
        let mut out = Vec::new();
        for sgn in [1i64, -1] {
            v_abs_lin_branch(items, x, y, (&l1, &c, &l2), (&l3, &d, &l4), sgn, &mut out)?;
        }
        return Some(out);
    }
    None
}

fn v_abs_lin_branch(
    items: &[Expr],
    x: &SymbolId,
    y: &SymbolId,
    abs_eq: (&Expr, &Rat, &Expr),
    sqrt_eq: (&Expr, &Rat, &Expr),
    sgn: i64,
    out: &mut Vec<VTuple>,
) -> Option<()> {
    let ((l1, c, l2), (l3, d, l4)) = (abs_eq, sqrt_eq);
    let mp = MultiPoly::from_expr(&Expr::add(vec![
        l1.clone(),
        Expr::mul(vec![v_rat_expr(c), Expr::int(sgn), l2.clone()]),
    ]))
    .ok()??;
    if v_poly_total_deg(&mp) != 1 {
        return Some(());
    }
    let (piv, oth, pe) = v_elim_linear_pivot(&mp, x, y)?;
    let sq = v_diff(
        &Expr::mul(vec![
            v_rat_expr(&d.checked_mul(d).ok()?),
            v_sub_one(l4, &piv, &pe),
        ]),
        &Expr::pow(v_sub_one(l3, &piv, &pe), Expr::int(2)),
    );
    let Ok(Some(up)) = UniPoly::from_expr(&sq, &oth) else {
        return Some(());
    };
    if up.is_zero() || up.degree().unwrap_or(9) > 2 {
        return Some(());
    }
    for ov in v_quad_roots_rat(&up.coeff(2), &up.coeff(1), &up.coeff(0))? {
        let env = BTreeMap::from([(piv.clone(), v_sub_one(&pe, &oth, &ov)), (oth.clone(), ov)]);
        if v_tuple_satisfies(items, &env) {
            v_push_t(out, env);
        }
    }
    Some(())
}

fn v_elim_linear_pivot(
    mp: &MultiPoly,
    x: &SymbolId,
    y: &SymbolId,
) -> Option<(SymbolId, SymbolId, Expr)> {
    let (cx, cy, c0) = (v_poly_c1(mp, x, 1), v_poly_c1(mp, y, 1), v_poly_const(mp));
    let (piv, oth, cp, co) = if !cx.is_zero() {
        (x, y, cx, cy)
    } else {
        (y, x, cy, cx)
    };
    let pe = Expr::add(vec![
        Expr::mul(vec![
            v_rat_expr(&co.neg_val().checked_div(&cp).ok()?),
            Expr::Symbol(oth.clone()),
        ]),
        v_rat_expr(&c0.neg_val().checked_div(&cp).ok()?),
    ]);
    Some((piv.clone(), oth.clone(), pe))
}

fn v_lin_func(e: &Expr, kind: FuncKind) -> Option<(Expr, Rat, Expr)> {
    let ts = match e {
        Expr::Add(xs) => xs.as_slice(),
        _ => std::slice::from_ref(e),
    };
    let (mut found, mut rest) = (None, Vec::new());
    for t in ts {
        if let Some(p) = v_match_func(t, kind) {
            if found.is_some() {
                return None;
            }
            found = Some(p);
        } else {
            rest.push(t.clone());
        }
    }
    let (c, arg) = found?;
    let lr = Expr::add(rest);
    let (m1, m2) = (
        MultiPoly::from_expr(&lr).ok()??,
        MultiPoly::from_expr(&arg).ok()??,
    );
    (v_poly_total_deg(&m1) <= 1 && v_poly_total_deg(&m2) == 1).then_some((lr, c, arg))
}

fn v_match_func(e: &Expr, kind: FuncKind) -> Option<(Rat, Expr)> {
    match e {
        Expr::Func(k, a) if *k == kind && a.len() == 1 => Some((Rat::one(), a[0].clone())),
        Expr::Mul(xs) => {
            let (mut c, mut a0) = (Rat::one(), None);
            for it in xs {
                if let Some(r) = v_const_rat(it) {
                    c = c.checked_mul(&r).ok()?;
                } else if a0.is_none()
                    && let Expr::Func(k, a) = it
                    && *k == kind
                    && a.len() == 1
                {
                    a0 = Some(a[0].clone());
                } else {
                    return None;
                }
            }
            Some((c, a0?))
        }
        _ => None,
    }
}

fn verify_abs_diamond(items: &[Expr], syms: &[SymbolId]) -> Option<Vec<VTuple>> {
    if items.len() != 2 {
        return None;
    }
    for &(xi, yi) in &[(0usize, 1usize), (1, 0)] {
        let (x, y) = (&syms[xi], &syms[yi]);
        let (ly1, (a1, b1), r1) = v_diamond_ineq(&items[0], x, y)?;
        let (ly2, (a2, b2), r2) = v_diamond_ineq(&items[1], x, y)?;
        if ly1 != ly2 || a1.abs() != a2.abs() || a1.is_zero() || r1 != r2 || !r1.is_positive() {
            continue;
        }
        let (x1, x2) = (
            b1.neg_val().checked_div(&a1).ok()?,
            b2.neg_val().checked_div(&a2).ok()?,
        );
        let gap = a1
            .abs()
            .checked_mul(&x1.checked_sub(&x2).ok()?.abs())
            .ok()?;
        let two_r = r1.checked_mul(&Rat::from_i64(2)).ok()?;
        if gap < two_r {
            continue;
        }
        if gap > two_r {
            return Some(Vec::new());
        }
        let env = BTreeMap::from([
            (
                x.clone(),
                v_rat_expr(
                    &x1.checked_add(&x2)
                        .ok()?
                        .checked_div(&Rat::from_i64(2))
                        .ok()?,
                ),
            ),
            (
                y.clone(),
                v_rat_expr(&ly1.1.neg_val().checked_div(&ly1.0).ok()?),
            ),
        ]);
        return v_tuple_satisfies(items, &env).then(|| vec![env]);
    }
    None
}

type VDiamondIneq = ((Rat, Rat), (Rat, Rat), Rat);

fn v_diamond_ineq(rel: &Expr, x: &SymbolId, y: &SymbolId) -> Option<VDiamondIneq> {
    let Expr::Rel(op, l, r) = rel else {
        return None;
    };
    let (lhs, rhs) = match op {
        RelOp::Le => (l.as_ref(), r.as_ref()),
        RelOp::Ge => (r.as_ref(), l.as_ref()),
        _ => return None,
    };
    let cap = v_const_rat(rhs)?;
    let Expr::Add(ts) = lhs else { return None };
    if ts.len() != 2 {
        return None;
    }
    for (i, j) in [(0, 1), (1, 0)] {
        if let (Some(lx), Some(ly)) = (v_abs_lin(&ts[i], x), v_abs_lin(&ts[j], y)) {
            return Some((ly, lx, cap));
        }
    }
    None
}

fn verify_decoupled_abs(items: &[Expr], syms: &[SymbolId]) -> Option<Vec<VTuple>> {
    if items.len() != 2 {
        return None;
    }
    for (ei, ii) in [(0, 1), (1, 0)] {
        for &(xi, yi) in &[(0usize, 1usize), (1, 0)] {
            let (x, y) = (&syms[xi], &syms[yi]);
            let Some(xs) = v_solve_abs_quad(&items[ei], x) else {
                continue;
            };
            let Some((c, qy, lx, op)) = v_sqrt_quad_ineq(&items[ii], x, y) else {
                continue;
            };
            if !qy.coeff(2).is_positive() {
                continue;
            }
            let yv = qy
                .coeff(1)
                .neg_val()
                .checked_div(&qy.coeff(2).checked_mul(&Rat::from_i64(2)).ok()?)
                .ok()?;
            let qmin = qy.eval_rat(&yv).ok()?;
            if !qmin.is_positive() {
                continue;
            }
            let mut out = Vec::new();
            for xv in xs {
                let bound = v_const_rat(&v_sub_one(&lx, x, &xv))?.checked_div(&c).ok()?;
                let eff = if c.is_negative() { v_flip_rel(op) } else { op };
                if eff != RelOp::Le {
                    return None;
                }
                if bound.is_negative() {
                    continue;
                }
                match bound.checked_mul(&bound).ok()?.cmp(&qmin) {
                    Ordering::Less => {}
                    Ordering::Equal => {
                        let env = BTreeMap::from([(x.clone(), xv), (y.clone(), v_rat_expr(&yv))]);
                        if v_tuple_satisfies(items, &env) {
                            v_push_t(&mut out, env);
                        }
                    }
                    Ordering::Greater => return None,
                }
            }
            return Some(out);
        }
    }
    None
}

fn v_solve_abs_quad(eq: &Expr, x: &SymbolId) -> Option<Vec<Expr>> {
    let Expr::Rel(RelOp::Eq, l, r) = eq else {
        return None;
    };
    let d = v_diff(l, r);
    if !d.free_symbols().iter().all(|s| s == x) {
        return None;
    }
    let u = SymbolId::new("__vu");
    let up = UniPoly::from_expr(&v_rw_abs_x(&d, x, &u)?, &u).ok()??;
    if up.is_zero() || up.degree()? > 2 {
        return None;
    }
    let mut out = Vec::new();
    for rv in v_quad_roots_rat(&up.coeff(2), &up.coeff(1), &up.coeff(0))? {
        match v_cmp(&rv, &Expr::int(0))? {
            Ordering::Less => {}
            Ordering::Equal => out.push(Expr::int(0)),
            Ordering::Greater => {
                out.push(Expr::mul(vec![Expr::int(-1), rv.clone()]));
                out.push(rv);
            }
        }
    }
    Some(out)
}

fn v_rw_abs_x(e: &Expr, x: &SymbolId, u: &SymbolId) -> Option<Expr> {
    match e {
        Expr::Func(FuncKind::Abs, a)
            if a.len() == 1 && matches!(&a[0], Expr::Symbol(s) if s == x) =>
        {
            Some(Expr::Symbol(u.clone()))
        }
        Expr::Pow(b, ex)
            if matches!(b.as_ref(), Expr::Symbol(s) if s == x)
                && v_const_rat(ex) == Some(Rat::from_i64(2)) =>
        {
            Some(Expr::pow(Expr::Symbol(u.clone()), Expr::int(2)))
        }
        Expr::Add(xs) => Some(Expr::add(
            xs.iter()
                .map(|c| v_rw_abs_x(c, x, u))
                .collect::<Option<Vec<_>>>()?,
        )),
        Expr::Mul(xs) => Some(Expr::mul(
            xs.iter()
                .map(|c| v_rw_abs_x(c, x, u))
                .collect::<Option<Vec<_>>>()?,
        )),
        _ if e.free_symbols().is_empty() => Some(e.clone()),
        _ => None,
    }
}

fn v_sqrt_quad_ineq(rel: &Expr, x: &SymbolId, y: &SymbolId) -> Option<(Rat, UniPoly, Expr, RelOp)> {
    let Expr::Rel(op, l, r) = rel else {
        return None;
    };
    if !matches!(op, RelOp::Le | RelOp::Ge) {
        return None;
    }
    for (se, le, uo) in [
        (l.as_ref(), r.as_ref(), *op),
        (r.as_ref(), l.as_ref(), v_flip_rel(*op)),
    ] {
        if !le.free_symbols().iter().all(|s| s == x) {
            continue;
        }
        let Some((c, rad)) = v_match_func(se, FuncKind::Sqrt) else {
            continue;
        };
        if c.is_zero() || !rad.free_symbols().iter().all(|s| s == y) {
            continue;
        }
        let qy = UniPoly::from_expr(&rad, y).ok()??;
        if qy.degree() == Some(2) {
            return Some((c, qy, le.clone(), uo));
        }
    }
    None
}

fn v_push_t(out: &mut Vec<VTuple>, env: VTuple) {
    if !out.iter().any(|p| {
        p.len() == env.len()
            && p.iter()
                .all(|(k, v)| env.get(k).is_some_and(|w| v_const_eq(v, w)))
    }) {
        out.push(env);
    }
}
