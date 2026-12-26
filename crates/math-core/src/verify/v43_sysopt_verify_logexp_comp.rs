//! Independent TCB verifier for composite 2-atom log/exp systems
//! (LE5b `[80]` and LE2c `[121]`, `[139]`, `[202]`).
#![forbid(unsafe_code)]

use core::cmp::Ordering;
use std::collections::BTreeMap;

use crate::ast::{Expr, FuncKind, RelOp, SymbolId};
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;

use super::super::sturm;
use super::common::{
    VTuple, v_cmp, v_const_eq, v_const_rat, v_diff, v_poly_c1, v_poly_const, v_quad_roots_rat,
    v_rat_expr, v_sub_one, v_tuple_satisfies, v_tuples_match,
};
use super::logexp_v::v_prime_pow;

pub(super) fn check_composite_or_varbase_complete(
    items: &[Expr],
    vars: &[SymbolId],
    tuples: &[VTuple],
) -> bool {
    if items.len() != 2
        || !items
            .iter()
            .all(|e| matches!(e, Expr::Rel(RelOp::Eq, _, _)))
    {
        return false;
    }
    check_seq_exp_quad_v(items, vars, tuples)
        || super::logexp_comp2_v::check_homog_abs_log_v(items, vars, tuples)
        || check_log_plus_y_exp_v(items, vars, tuples)
        || check_pow_log_uv_v(items, vars, tuples)
        || super::logexp_vbase_v::check_varbase_log_complete(items, vars, tuples)
}

/// LE5b (`[80]`): 1-var exp eq (monotone unique root `p0`) + quad in `x` with Sturm count.
fn check_seq_exp_quad_v(items: &[Expr], vars: &[SymbolId], tuples: &[VTuple]) -> bool {
    for (eq1, eq2) in [(&items[0], &items[1]), (&items[1], &items[0])] {
        let s2 = eq2.free_symbols();
        if s2.len() != 1 || tuples.is_empty() {
            continue;
        }
        let Some(vp) = s2.into_iter().next() else {
            continue;
        };
        let Some(vx) = vars.iter().find(|v| *v != &vp) else {
            continue;
        };
        let Some(pv) = tuples[0].get(&vp) else {
            continue;
        };
        if !tuples
            .iter()
            .all(|t| t.get(&vp).is_some_and(|w| v_const_eq(w, pv)))
        {
            continue;
        }
        if !v_1var_exp_unique(eq2, &vp, pv) {
            continue;
        }
        let Expr::Rel(RelOp::Eq, l, r) = v_sub_one(eq1, &vp, pv) else {
            continue;
        };
        if let Ok(Some(qp)) = UniPoly::from_expr(&v_diff(&l, &r), vx)
            && sturm::real_root_count(&qp).ok() == Some(tuples.len())
        {
            return true;
        }
    }
    false
}

fn v_1var_exp_unique(eq: &Expr, var: &SymbolId, claimed: &Expr) -> bool {
    let Expr::Rel(RelOp::Eq, l, r) = eq else {
        return false;
    };
    let u = SymbolId::new("__vu");
    for base_i in [2i64, 3, 5, 7, 10] {
        let base = Rat::from_i64(base_i);
        let Some(rw) = v_rw_single_exp(&v_diff(l, r), var, &base, &u) else {
            continue;
        };
        let Ok(Some(up)) = UniPoly::from_expr(&rw, &u) else {
            continue;
        };
        if !up.is_zero() && sturm::real_root_count_above(&up, &Rat::zero()).ok() == Some(1) {
            return v_const_eq(&v_sub_one(&v_diff(l, r), var, claimed), &Expr::int(0));
        }
    }
    false
}

fn v_rw_single_exp(e: &Expr, var: &SymbolId, base: &Rat, u: &SymbolId) -> Option<Expr> {
    match e {
        Expr::Pow(b, ex) if b.free_symbols().is_empty() && ex.free_symbols().contains(var) => {
            let (pb, pk) = v_prime_pow(&v_const_rat(b)?)?;
            if &pb != base {
                return None;
            }
            let lp = UniPoly::from_expr(ex, var).ok()??;
            if lp.degree() != Some(1) || !lp.coeff(0).is_integer() || !lp.coeff(1).is_integer() {
                return None;
            }
            let fac = v_const_rat(b)?
                .checked_pow(i32::try_from(lp.coeff(0).numer().to_i64()?).ok()?)
                .ok()?;
            let exp = lp.coeff(1).numer().to_i64()?.checked_mul(pk)?;
            Some(Expr::mul(vec![
                v_rat_expr(&fac),
                Expr::pow(Expr::Symbol(u.clone()), Expr::int(exp)),
            ]))
        }
        Expr::Add(xs) => Some(Expr::add(
            xs.iter()
                .map(|c| v_rw_single_exp(c, var, base, u))
                .collect::<Option<Vec<_>>>()?,
        )),
        Expr::Mul(xs) => Some(Expr::mul(
            xs.iter()
                .map(|c| v_rw_single_exp(c, var, base, u))
                .collect::<Option<Vec<_>>>()?,
        )),
        Expr::Symbol(s) if s == var => None,
        _ => Some(e.clone()),
    }
}

/// LE2c (`[139]`): `u = log_b(x) + y, v = b2^y`, `{u - v = c1, u*v = c2}`.
fn check_log_plus_y_exp_v(items: &[Expr], vars: &[SymbolId], tuples: &[VTuple]) -> bool {
    for &(xi, yi) in &[(0usize, 1usize), (1, 0)] {
        let (x, y) = (&vars[xi], &vars[yi]);
        let Some((log_b, b_log, exp_b)) = v_find_log_and_exp(items, x, y) else {
            continue;
        };
        let (u_s, v_s) = (SymbolId::new("__vu"), SymbolId::new("__vv"));
        let log_x = Expr::func(
            FuncKind::Log,
            vec![Expr::Symbol(x.clone()), v_rat_expr(&b_log)],
        );
        let exp_y = Expr::pow(v_rat_expr(&exp_b), Expr::Symbol(y.clone()));
        let u_expr = Expr::add(vec![log_x.clone(), Expr::Symbol(y.clone())]);
        let _ = log_b;
        let mut mps = Vec::new();
        for eq in items {
            let Expr::Rel(RelOp::Eq, l, r) = eq else {
                return false;
            };
            let r1 = v_rep_exact(&v_diff(l, r), &exp_y, &Expr::Symbol(v_s.clone()));
            let r2 = v_rep_exact(
                &r1,
                &log_x,
                &v_diff(&Expr::Symbol(u_s.clone()), &Expr::Symbol(y.clone())),
            );
            let Ok(Some(mp)) = MultiPoly::from_expr(&r2) else {
                break;
            };
            if mp.degree_in(y) == 0 && mp.degree_in(x) == 0 {
                mps.push(mp);
            }
        }
        if mps.len() != 2 {
            continue;
        }
        let Some(uvs) = v_solve_2var_lin_quad(&mps[0], &mps[1], &u_s, &v_s) else {
            continue;
        };
        let mut expected = Vec::new();
        for (uv, vv) in uvs {
            if v_cmp(&vv, &Expr::int(0)) != Some(Ordering::Greater) {
                continue;
            }
            let yv = Expr::func(FuncKind::Log, vec![vv, v_rat_expr(&exp_b)]);
            let xv = Expr::pow(v_rat_expr(&b_log), v_diff(&uv, &yv));
            let env = BTreeMap::from([(x.clone(), xv), (y.clone(), yv)]);
            if v_tuple_satisfies(items, &env) {
                v_push(&mut expected, env);
            }
        }
        let _ = u_expr;
        return v_tuples_match(vars, tuples, &expected);
    }
    false
}

/// LE2c (`[202]`): `{(L1)^(L2) = b^k, a*log_b(L1) + L2 = c}`.
fn check_pow_log_uv_v(items: &[Expr], vars: &[SymbolId], tuples: &[VTuple]) -> bool {
    let (vx, vy) = (&vars[0], &vars[1]);
    for (pi, li) in [(0, 1), (1, 0)] {
        let (Expr::Rel(RelOp::Eq, pl, pr), Expr::Rel(RelOp::Eq, ll, lr)) = (&items[pi], &items[li])
        else {
            continue;
        };
        let (Expr::Pow(l1, l2), Some(rhs_r)) = (pl.as_ref(), v_const_rat(pr)) else {
            continue;
        };
        let Some((base, k_pow)) = v_prime_pow(&rhs_r) else {
            continue;
        };
        let Some(us) = v_solve_pow_log_u(ll, lr, l1, l2, &base, k_pow, vx, vy) else {
            continue;
        };
        let (Ok(Some(m1)), Ok(Some(m2))) = (MultiPoly::from_expr(l1), MultiPoly::from_expr(l2))
        else {
            continue;
        };
        let mut expected = Vec::new();
        for uv in us {
            if v_const_eq(&uv, &Expr::int(0)) {
                continue;
            }
            let vv = Expr::mul(vec![Expr::int(k_pow), Expr::pow(uv.clone(), Expr::int(-1))]);
            let bv = Expr::pow(v_rat_expr(&base), uv);
            if let Some((xv, yv)) = v_inv_lin2(&m1, &m2, vx, vy, &bv, &vv) {
                let env = BTreeMap::from([(vx.clone(), xv), (vy.clone(), yv)]);
                if v_tuple_satisfies(items, &env) {
                    v_push(&mut expected, env);
                }
            }
        }
        return v_tuples_match(vars, tuples, &expected);
    }
    false
}

#[allow(clippy::too_many_arguments)]
fn v_solve_pow_log_u(
    ll: &Expr,
    lr: &Expr,
    l1: &Expr,
    l2: &Expr,
    base: &Rat,
    k_pow: i64,
    vx: &SymbolId,
    vy: &SymbolId,
) -> Option<Vec<Expr>> {
    let log_l1 = Expr::func(FuncKind::Log, vec![l1.clone(), v_rat_expr(base)]);
    let (u_s, v_s) = (SymbolId::new("__vu"), SymbolId::new("__vv"));
    let rw = v_rep_exact(
        &v_rep_exact(&v_diff(ll, lr), &log_l1, &Expr::Symbol(u_s.clone())),
        l2,
        &Expr::Symbol(v_s.clone()),
    );
    let lmp = MultiPoly::from_expr(&rw).ok()??;
    if lmp.degree_in(vx) > 0 || lmp.degree_in(vy) > 0 {
        return None;
    }
    let (cu, cv, c0) = (
        v_poly_c1(&lmp, &u_s, 1),
        v_poly_c1(&lmp, &v_s, 1),
        v_poly_const(&lmp),
    );
    if cu.is_zero() || cv.is_zero() {
        return None;
    }
    v_quad_roots_rat(&cu, &c0, &cv.checked_mul(&Rat::from_i64(k_pow)).ok()?)
}

fn v_find_log_and_exp(items: &[Expr], x: &SymbolId, y: &SymbolId) -> Option<(Expr, Rat, Rat)> {
    let mut bl = None;
    let mut be = None;
    fn scan(e: &Expr, x: &SymbolId, y: &SymbolId, bl: &mut Option<Rat>, be: &mut Option<Rat>) {
        match e {
            Expr::Func(FuncKind::Log, a)
                if a.len() == 2 && matches!(&a[0], Expr::Symbol(s) if s == x) =>
            {
                if let Some(b) = v_const_rat(&a[1]) {
                    *bl = Some(b);
                }
            }
            Expr::Pow(b, ex) if matches!(ex.as_ref(), Expr::Symbol(s) if s == y) => {
                if let Some(bv) = v_const_rat(b) {
                    *be = Some(bv);
                }
            }
            Expr::Add(xs) | Expr::Mul(xs) | Expr::Func(_, xs) => {
                xs.iter().for_each(|c| scan(c, x, y, bl, be))
            }
            Expr::Pow(b, ex) | Expr::Rel(_, b, ex) => {
                scan(b, x, y, bl, be);
                scan(ex, x, y, bl, be);
            }
            _ => {}
        }
    }
    for it in items {
        scan(it, x, y, &mut bl, &mut be);
    }
    Some((Expr::int(0), bl?, be?))
}

fn v_solve_2var_lin_quad(
    p1: &MultiPoly,
    p2: &MultiPoly,
    u: &SymbolId,
    v: &SymbolId,
) -> Option<Vec<(Expr, Expr)>> {
    for (lin, quad) in [(p1, p2), (p2, p1)] {
        if super::common::v_poly_total_deg(lin) != 1 {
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
        let se = Expr::add(vec![
            Expr::mul(vec![
                v_rat_expr(&co.neg_val().checked_div(&cp).ok()?),
                Expr::Symbol(oth.clone()),
            ]),
            v_rat_expr(&c0.neg_val().checked_div(&cp).ok()?),
        ]);
        let up = UniPoly::from_expr(&v_sub_one(&quad.to_expr(), piv, &se), oth).ok()??;
        if up.is_zero() || up.degree()? > 2 {
            return None;
        }
        return Some(
            v_quad_roots_rat(&up.coeff(2), &up.coeff(1), &up.coeff(0))?
                .into_iter()
                .map(|r| {
                    let pv = v_sub_one(&se, oth, &r);
                    if piv == u { (pv, r) } else { (r, pv) }
                })
                .collect(),
        );
    }
    None
}

fn v_inv_lin2(
    m1: &MultiPoly,
    m2: &MultiPoly,
    x: &SymbolId,
    y: &SymbolId,
    v1: &Expr,
    v2: &Expr,
) -> Option<(Expr, Expr)> {
    let (a1, b1, c1) = (v_poly_c1(m1, x, 1), v_poly_c1(m1, y, 1), v_poly_const(m1));
    let (a2, b2, c2) = (v_poly_c1(m2, x, 1), v_poly_c1(m2, y, 1), v_poly_const(m2));
    let det = a1
        .checked_mul(&b2)
        .ok()?
        .checked_sub(&a2.checked_mul(&b1).ok()?)
        .ok()?;
    if det.is_zero() {
        return None;
    }
    let (r1, r2) = (v_diff(v1, &v_rat_expr(&c1)), v_diff(v2, &v_rat_expr(&c2)));
    let inv = v_rat_expr(&det.checked_recip().ok()?);
    let xv = Expr::mul(vec![
        inv.clone(),
        v_diff(
            &Expr::mul(vec![v_rat_expr(&b2), r1.clone()]),
            &Expr::mul(vec![v_rat_expr(&b1), r2.clone()]),
        ),
    ]);
    let yv = Expr::mul(vec![
        inv,
        v_diff(
            &Expr::mul(vec![v_rat_expr(&a1), r2]),
            &Expr::mul(vec![v_rat_expr(&a2), r1]),
        ),
    ]);
    Some((xv, yv))
}

pub(super) fn v_rep_exact(e: &Expr, target: &Expr, repl: &Expr) -> Expr {
    if e == target {
        return repl.clone();
    }
    match e {
        Expr::Add(xs) => Expr::add(xs.iter().map(|c| v_rep_exact(c, target, repl)).collect()),
        Expr::Mul(xs) => Expr::mul(xs.iter().map(|c| v_rep_exact(c, target, repl)).collect()),
        Expr::Pow(b, ex) => Expr::pow(v_rep_exact(b, target, repl), v_rep_exact(ex, target, repl)),
        Expr::Func(k, xs) => Expr::func(
            *k,
            xs.iter().map(|c| v_rep_exact(c, target, repl)).collect(),
        ),
        _ => e.clone(),
    }
}

pub(super) fn v_push(out: &mut Vec<VTuple>, env: VTuple) {
    if !out.iter().any(|p| {
        p.len() == env.len()
            && p.iter()
                .all(|(k, v)| env.get(k).is_some_and(|w| v_const_eq(v, w)))
    }) {
        out.push(env);
    }
}
