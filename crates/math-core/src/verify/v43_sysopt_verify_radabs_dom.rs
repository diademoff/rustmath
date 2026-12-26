//! Independent TCB verifier for RA1c (domain-sign cbrt) and RA2 (zero-product rad).
#![forbid(unsafe_code)]

use core::cmp::Ordering;
use std::collections::BTreeMap;

use crate::ast::{Expr, FuncKind, RelOp, SymbolId};
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;

use super::common::{
    VTuple, v_cmp, v_const_eq, v_const_rat, v_diff, v_poly_c1, v_poly_c2, v_poly_const,
    v_poly_total_deg, v_quad_roots_rat, v_rat_expr, v_sub_one, v_tuple_satisfies,
};

pub(super) fn verify_dom_sign_cbrt(items: &[Expr], syms: &[SymbolId]) -> Option<Vec<VTuple>> {
    for &(xi, yi) in &[(0usize, 1usize), (1, 0)] {
        let (x, y) = (&syms[xi], &syms[yi]);
        for sign in [-1i64, 1] {
            if let Some(ts) = check_dom_cbrt(items, x, y, sign) {
                return Some(ts);
            }
        }
    }
    None
}

fn check_dom_cbrt(items: &[Expr], x: &SymbolId, y: &SymbolId, sign: i64) -> Option<Vec<VTuple>> {
    if !items.iter().any(|e| v_has_sqrt_sgn(e, x, sign)) {
        return None;
    }
    let t = SymbolId::new("__vt");
    let (mut y_of_t, mut cb) = (None, None);
    for eq in items {
        let Expr::Rel(RelOp::Eq, l, r) = eq else {
            return None;
        };
        let d = v_rw_dom(&v_diff(l, r), x, sign, &t);
        if let Some(pair) = v_iso_cbrt(&d) {
            cb = Some(pair);
        } else if let Ok(Some(mp)) = MultiPoly::from_expr(&d)
            && mp.degree_in(y) == 1
        {
            let cy = v_poly_c1(&mp, y, 1);
            if !cy.is_zero() {
                let no_y = v_sub_one(&mp.to_expr(), y, &Expr::int(0));
                y_of_t = Some(Expr::mul(vec![
                    v_rat_expr(&Rat::one().checked_div(&cy.neg_val()).ok()?),
                    no_y,
                ]));
            }
        }
    }
    let (ye, (ca, cr)) = (y_of_t?, cb?);
    let up = UniPoly::from_expr(
        &v_diff(
            &v_sub_one(&ca, y, &ye),
            &Expr::pow(v_sub_one(&cr, y, &ye), Expr::int(3)),
        ),
        &t,
    )
    .ok()??;
    if up.is_zero() || up.degree()? > 2 {
        return None;
    }
    let mut out = Vec::new();
    for tv in v_quad_roots_rat(&up.coeff(2), &up.coeff(1), &up.coeff(0))? {
        if v_cmp(&tv, &Expr::int(0)) == Some(Ordering::Less) {
            continue;
        }
        let env = BTreeMap::from([
            (x.clone(), Expr::mul(vec![Expr::int(sign), tv.clone()])),
            (y.clone(), v_sub_one(&ye, &t, &tv)),
        ]);
        if v_tuple_satisfies(items, &env) {
            v_push_tup(&mut out, env);
        }
    }
    Some(out)
}

fn v_has_sqrt_sgn(e: &Expr, x: &SymbolId, sign: i64) -> bool {
    match e {
        Expr::Func(FuncKind::Sqrt, a) if a.len() == 1 => UniPoly::from_expr(&a[0], x)
            .ok()
            .flatten()
            .is_some_and(|p| {
                p.degree() == Some(1) && p.coeff(0).is_zero() && p.coeff(1) == Rat::from_i64(sign)
            }),
        _ => e.any_child(|c| v_has_sqrt_sgn(c, x, sign)),
    }
}

fn v_rw_dom(e: &Expr, x: &SymbolId, sign: i64, t: &SymbolId) -> Expr {
    match e {
        Expr::Func(FuncKind::Abs, a)
            if a.len() == 1
                && UniPoly::from_expr(&a[0], x)
                    .ok()
                    .flatten()
                    .is_some_and(|p| {
                        p.degree() == Some(1)
                            && p.coeff(0).is_zero()
                            && p.coeff(1).abs() == Rat::one()
                    }) =>
        {
            Expr::Symbol(t.clone())
        }
        Expr::Pow(b, ex) if v_const_rat(ex) == Some(Rat::from_i64(2)) && v_is_tsqt(b, x, sign) => {
            Expr::pow(Expr::Symbol(t.clone()), Expr::int(3))
        }
        Expr::Add(xs) => Expr::add(xs.iter().map(|c| v_rw_dom(c, x, sign, t)).collect()),
        Expr::Mul(xs) => Expr::mul(xs.iter().map(|c| v_rw_dom(c, x, sign, t)).collect()),
        Expr::Func(k, xs) => Expr::func(*k, xs.iter().map(|c| v_rw_dom(c, x, sign, t)).collect()),
        _ => e.clone(),
    }
}

fn v_is_tsqt(e: &Expr, x: &SymbolId, sign: i64) -> bool {
    let Expr::Mul(xs) = e else { return false };
    let (mut sq, mut lin) = (false, Vec::new());
    for it in xs {
        if v_has_sqrt_sgn(it, x, sign) && matches!(it, Expr::Func(FuncKind::Sqrt, _)) {
            sq = true;
        } else {
            lin.push(it.clone());
        }
    }
    sq && !lin.is_empty()
        && UniPoly::from_expr(&Expr::mul(lin), x)
            .ok()
            .flatten()
            .is_some_and(|p| {
                p.degree() == Some(1) && p.coeff(0).is_zero() && p.coeff(1).abs() == Rat::one()
            })
}

fn v_iso_cbrt(diff: &Expr) -> Option<(Expr, Expr)> {
    let ts = match diff {
        Expr::Add(xs) => xs.as_slice(),
        _ => std::slice::from_ref(diff),
    };
    let (mut found, mut rest) = (None, Vec::new());
    for t in ts {
        let hit = match t {
            Expr::Func(FuncKind::Root, a)
                if a.len() == 2 && v_const_rat(&a[0]) == Some(Rat::from_i64(3)) =>
            {
                Some((Rat::one(), a[1].clone()))
            }
            Expr::Mul(xs) => {
                let (mut c, mut a0) = (Rat::one(), None);
                let mut ok = true;
                for it in xs {
                    if let Some(r) = v_const_rat(it) {
                        c = c.checked_mul(&r).ok()?;
                    } else if a0.is_none()
                        && let Expr::Func(FuncKind::Root, a) = it
                        && a.len() == 2
                        && v_const_rat(&a[0]) == Some(Rat::from_i64(3))
                    {
                        a0 = Some(a[1].clone());
                    } else {
                        ok = false;
                        break;
                    }
                }
                ok.then_some(a0).flatten().map(|a| (c, a))
            }
            _ => None,
        };
        if let Some(h) = hit {
            if found.is_some() {
                return None;
            }
            found = Some(h);
        } else {
            rest.push(t.clone());
        }
    }
    let (c, arg) = found?;
    Some((
        arg,
        Expr::mul(vec![
            v_rat_expr(&Rat::one().checked_div(&c.neg_val()).ok()?),
            Expr::add(rest),
        ]),
    ))
}

pub(super) fn verify_zero_prod_rad(items: &[Expr], syms: &[SymbolId]) -> Option<Vec<VTuple>> {
    let (x, y) = (&syms[0], &syms[1]);
    for (zi, oi) in [(0, 1), (1, 0)] {
        let Some((q_expr, zvars)) = v_parse_zero_prod(&items[zi]) else {
            continue;
        };
        let q_mp = MultiPoly::from_expr(&q_expr).ok()??;
        let mut out = Vec::new();
        v_collect_zero_origin(items, x, y, &q_expr, &zvars, &mut out);
        v_collect_zero_ratios(items, oi, x, y, &q_expr, &q_mp, &mut out)?;
        return Some(out);
    }
    None
}

fn v_parse_zero_prod(eq: &Expr) -> Option<(Expr, Vec<SymbolId>)> {
    let Expr::Rel(RelOp::Eq, zl, zr) = eq else {
        return None;
    };
    let prod = if v_const_eq(zr, &Expr::int(0)) {
        zl.as_ref()
    } else if v_const_eq(zl, &Expr::int(0)) {
        zr.as_ref()
    } else {
        return None;
    };
    let Expr::Mul(facs) = prod else { return None };
    let (mut rq, mut zvars) = (None, Vec::new());
    for f in facs {
        match f {
            Expr::Func(FuncKind::Sqrt, a) if a.len() == 1 => rq = Some(a[0].clone()),
            Expr::Symbol(s) => zvars.push(s.clone()),
            Expr::Pow(b, _) => {
                let Expr::Symbol(s) = b.as_ref() else {
                    return None;
                };
                zvars.push(s.clone());
            }
            _ => return None,
        }
    }
    Some((rq?, zvars))
}

fn v_collect_zero_origin(
    items: &[Expr],
    x: &SymbolId,
    y: &SymbolId,
    q_expr: &Expr,
    zvars: &[SymbolId],
    out: &mut Vec<VTuple>,
) {
    for zv in zvars {
        let oth = if zv == x { y } else { x };
        if let Ok(Some(qp)) = UniPoly::from_expr(&v_sub_one(q_expr, zv, &Expr::int(0)), oth)
            && qp.degree() == Some(2)
            && qp.coeff(1).is_zero()
            && qp.coeff(0).is_zero()
            && qp.coeff(2).is_negative()
        {
            let env = BTreeMap::from([(zv.clone(), Expr::int(0)), (oth.clone(), Expr::int(0))]);
            if v_tuple_satisfies(items, &env) {
                v_push_tup(out, env);
            }
        }
    }
}

fn v_collect_zero_ratios(
    items: &[Expr],
    oi: usize,
    x: &SymbolId,
    y: &SymbolId,
    q_expr: &Expr,
    q_mp: &MultiPoly,
    out: &mut Vec<VTuple>,
) -> Option<()> {
    let (qa, qb, qc) = (
        v_poly_c1(q_mp, x, 2),
        v_poly_c2(q_mp, x, y),
        v_poly_c1(q_mp, y, 2),
    );
    if v_poly_total_deg(q_mp) != 2 || !v_poly_const(q_mp).is_zero() || qa.is_zero() {
        return Some(());
    }
    let Expr::Rel(RelOp::Eq, ol, or) = &items[oi] else {
        return Some(());
    };
    let oz = v_rep_sqrt(&v_diff(ol, or), q_expr, &Expr::int(0));
    for r in v_quad_roots_rat(&qa, &qb, &qc)? {
        let eq_y = v_sub_one(&oz, x, &Expr::mul(vec![r.clone(), Expr::Symbol(y.clone())]));
        let up = UniPoly::from_expr(&eq_y, y).ok()??;
        if up.is_zero() || up.degree()? > 2 {
            return None;
        }
        for yv in v_quad_roots_rat(&up.coeff(2), &up.coeff(1), &up.coeff(0))? {
            let env = BTreeMap::from([
                (x.clone(), Expr::mul(vec![r.clone(), yv.clone()])),
                (y.clone(), yv),
            ]);
            if v_tuple_satisfies(items, &env) {
                v_push_tup(out, env);
            }
        }
    }
    Some(())
}

fn v_rep_sqrt(e: &Expr, rad: &Expr, repl: &Expr) -> Expr {
    match e {
        Expr::Func(FuncKind::Sqrt, a) if a.len() == 1 && &a[0] == rad => repl.clone(),
        Expr::Add(xs) => Expr::add(xs.iter().map(|c| v_rep_sqrt(c, rad, repl)).collect()),
        Expr::Mul(xs) => Expr::mul(xs.iter().map(|c| v_rep_sqrt(c, rad, repl)).collect()),
        _ => e.clone(),
    }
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
