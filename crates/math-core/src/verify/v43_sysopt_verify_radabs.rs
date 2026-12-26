//! Independent TCB verifier for RA1–RA4 radical 2-var systems.
//! Strict TCB isolation: independent verification primitives only.
#![forbid(unsafe_code)]

use core::cmp::Ordering;
use std::collections::BTreeMap;

use crate::ast::{Answer, BaseSet, Completeness, Confidence, Expr, FuncKind, RelOp, SymbolId};
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;

use super::common::{
    VTuple, v_cmp, v_const_eq, v_const_rat, v_diff, v_flatten_items, v_poly_c1, v_poly_const,
    v_poly_total_deg, v_quad_roots_rat, v_rat_expr, v_sub_one, v_tuple_satisfies, v_tuples_match,
};

pub(super) fn check_rad_sys(problem: &Expr, answer: &Answer) -> Option<Confidence> {
    let Expr::System(raw) = problem else {
        return None;
    };
    let items = v_flatten_items(raw);
    if items.len() != 2
        || !items
            .iter()
            .all(|e| matches!(e, Expr::Rel(RelOp::Eq, _, _)))
    {
        return None;
    }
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
    let expected = verify_pow_sqrt(&items, vars)
        .or_else(|| super::radabs_3sqrt_v::verify_three_sqrt(&items, vars))
        .or_else(|| super::radabs_dom_v::verify_dom_sign_cbrt(&items, vars))
        .or_else(|| super::radabs_dom_v::verify_zero_prod_rad(&items, vars))
        .or_else(|| super::radabs_geom_v::verify_sym_quad_surd(&items, vars))
        .or_else(|| super::radabs_geom_v::verify_segment_circle(&items, vars))?;
    v_tuples_match(vars, claimed, &expected).then_some(Confidence::Proved)
}

fn verify_pow_sqrt(items: &[Expr], syms: &[SymbolId]) -> Option<Vec<VTuple>> {
    for &(xi, yi) in &[(0usize, 1usize), (1, 0)] {
        let (x, y) = (&syms[xi], &syms[yi]);
        for k in 1i64..=4 {
            if let Some(ts) = check_pow_sqrt_k(items, x, y, k) {
                return Some(ts);
            }
        }
    }
    None
}

fn check_pow_sqrt_k(items: &[Expr], x: &SymbolId, y: &SymbolId, k: i64) -> Option<Vec<VTuple>> {
    let (u, v) = (SymbolId::new("__vu"), SymbolId::new("__vv"));
    let mut mps = Vec::with_capacity(2);
    for eq in items {
        let Expr::Rel(RelOp::Eq, l, r) = eq else {
            return None;
        };
        let rw = v_rw_pow_sqrt(&v_diff(l, r), x, y, k, &u, &v)?;
        let mp = MultiPoly::from_expr(&rw).ok()??;
        if mp.is_zero() || v_poly_total_deg(&mp) > 2 {
            return None;
        }
        mps.push(mp);
    }
    if mps.iter().all(|p| v_poly_total_deg(p) <= 1) && k == 1 {
        return None;
    }
    let uv = v_elim_deg2(&mps[0], &mps[1], &u, &v)?;
    let mut out = Vec::new();
    for (ue, ve) in uv {
        if v_cmp(&ve, &Expr::int(0)) == Some(Ordering::Less) {
            continue;
        }
        let yv = Expr::pow(ve, Expr::int(2));
        for xv in v_invert_pow(&ue, k) {
            let env = BTreeMap::from([(x.clone(), xv), (y.clone(), yv.clone())]);
            if v_tuple_satisfies(items, &env) {
                v_push_tup(&mut out, env);
            }
        }
    }
    Some(out)
}

fn v_rw_pow_sqrt(
    e: &Expr,
    x: &SymbolId,
    y: &SymbolId,
    k: i64,
    u: &SymbolId,
    v: &SymbolId,
) -> Option<Expr> {
    match e {
        Expr::Symbol(s) if s == y => Some(Expr::pow(Expr::Symbol(v.clone()), Expr::int(2))),
        Expr::Symbol(s) if s == x => (k == 1).then(|| Expr::Symbol(u.clone())),
        Expr::Func(FuncKind::Sqrt, a)
            if a.len() == 1 && matches!(&a[0], Expr::Symbol(s) if s == y) =>
        {
            Some(Expr::Symbol(v.clone()))
        }
        Expr::Pow(b, ex) if matches!(b.as_ref(), Expr::Symbol(s) if s == x) => {
            let p = v_const_rat(ex).filter(Rat::is_integer)?.numer().to_i64()?;
            (p > 0 && p % k == 0).then(|| Expr::pow(Expr::Symbol(u.clone()), Expr::int(p / k)))
        }
        Expr::Add(xs) => Some(Expr::add(
            xs.iter()
                .map(|c| v_rw_pow_sqrt(c, x, y, k, u, v))
                .collect::<Option<Vec<_>>>()?,
        )),
        Expr::Mul(xs) => Some(Expr::mul(
            xs.iter()
                .map(|c| v_rw_pow_sqrt(c, x, y, k, u, v))
                .collect::<Option<Vec<_>>>()?,
        )),
        _ if e.free_symbols().is_empty() => Some(e.clone()),
        _ => None,
    }
}

fn v_invert_pow(u_val: &Expr, k: i64) -> Vec<Expr> {
    if k == 1 {
        return vec![u_val.clone()];
    }
    if v_const_eq(u_val, &Expr::int(0)) {
        return vec![Expr::int(0)];
    }
    let Some(ord) = v_cmp(u_val, &Expr::int(0)) else {
        return Vec::new();
    };
    if k % 2 == 0 {
        if ord == Ordering::Less {
            return Vec::new();
        }
        let pos = Expr::func(FuncKind::Root, vec![Expr::int(k), u_val.clone()]);
        return vec![Expr::mul(vec![Expr::int(-1), pos.clone()]), pos];
    }
    if ord == Ordering::Less {
        let neg = Expr::mul(vec![Expr::int(-1), u_val.clone()]);
        vec![Expr::mul(vec![
            Expr::int(-1),
            Expr::func(FuncKind::Root, vec![Expr::int(k), neg]),
        ])]
    } else {
        vec![Expr::func(
            FuncKind::Root,
            vec![Expr::int(k), u_val.clone()],
        )]
    }
}

fn v_elim_deg2(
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
        let (piv, oth, cp, co) = if !cv.is_zero() {
            (v, u, cv, cu)
        } else if !cu.is_zero() {
            (u, v, cu, cv)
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
        let rts = v_quad_roots_rat(&up.coeff(2), &up.coeff(1), &up.coeff(0))?;
        return Some(
            rts.into_iter()
                .map(|r| {
                    let pv = v_sub_one(&sub_e, oth, &r);
                    if piv == v { (r, pv) } else { (pv, r) }
                })
                .collect(),
        );
    }
    None
}

fn v_push_tup(out: &mut Vec<VTuple>, env: VTuple) {
    if !out.iter().any(|p| {
        p.len() == env.len()
            && p.iter()
                .all(|(k, v)| env.get(k).is_some_and(|w| v_const_eq(v, w)))
    }) {
        out.push(env);
    }
}
