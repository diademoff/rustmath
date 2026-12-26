//! Independent TCB verifier for RA1b (3-radical linear dependency).
#![forbid(unsafe_code)]

use core::cmp::Ordering;
use std::collections::BTreeMap;

use crate::ast::{Expr, FuncKind, RelOp, SymbolId};
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;

use super::common::{
    VTuple, v_cmp, v_const_eq, v_diff, v_poly_c1, v_poly_const, v_poly_total_deg, v_quad_roots_rat,
    v_rat_expr, v_sub_one, v_tuple_satisfies,
};

pub(super) fn verify_three_sqrt(items: &[Expr], syms: &[SymbolId]) -> Option<Vec<VTuple>> {
    let atoms = [
        SymbolId::new("__v0"),
        SymbolId::new("__v1"),
        SymbolId::new("__v2"),
    ];
    let (eq_mps, rmps) = v_parse_three_sqrt(items, syms, &atoms)?;
    let (x, y) = (&syms[0], &syms[1]);
    let (i, j, k, dep) = v_find_lin_dep(&rmps, x, y)?;
    let line = v_solve_3atom(&eq_mps[0], &eq_mps[1], &atoms)?;
    let t = SymbolId::new("__vt");
    let sq: Vec<Expr> = line
        .iter()
        .map(|e| Expr::pow(e.clone(), Expr::int(2)))
        .collect();
    let comb = Expr::add(vec![
        Expr::mul(vec![v_rat_expr(&dep.0), sq[i].clone()]),
        Expr::mul(vec![v_rat_expr(&dep.1), sq[j].clone()]),
        Expr::mul(vec![Expr::int(-1), sq[k].clone()]),
        v_rat_expr(&dep.2),
    ]);
    let up = UniPoly::from_expr(&comb, &t).ok()??;
    if up.is_zero() || up.degree()? > 2 {
        return None;
    }
    let roots = v_quad_roots_rat(&up.coeff(2), &up.coeff(1), &up.coeff(0))?;
    Some(v_lift_three_sqrt(
        items, &rmps, x, y, i, j, &t, &line, roots,
    ))
}

fn v_parse_three_sqrt(
    items: &[Expr],
    syms: &[SymbolId],
    atoms: &[SymbolId; 3],
) -> Option<(Vec<MultiPoly>, Vec<MultiPoly>)> {
    let mut rads = Vec::new();
    for eq in items {
        v_collect_sqrts(eq, &mut rads);
    }
    if rads.len() != 3 {
        return None;
    }
    let eq_mps = items
        .iter()
        .map(|eq| {
            let Expr::Rel(RelOp::Eq, l, r) = eq else {
                return None;
            };
            let mp = MultiPoly::from_expr(&v_replace_sqrts(&v_diff(l, r), &rads, atoms)).ok()??;
            (v_poly_total_deg(&mp) == 1 && !v_has_syms(&mp, syms)).then_some(mp)
        })
        .collect::<Option<Vec<_>>>()?;
    let rmps = rads
        .iter()
        .map(|r| {
            MultiPoly::from_expr(r)
                .ok()
                .flatten()
                .filter(|p| v_poly_total_deg(p) == 1)
        })
        .collect::<Option<Vec<_>>>()?;
    Some((eq_mps, rmps))
}

#[allow(clippy::too_many_arguments)]
fn v_lift_three_sqrt(
    items: &[Expr],
    rmps: &[MultiPoly],
    x: &SymbolId,
    y: &SymbolId,
    i: usize,
    j: usize,
    t: &SymbolId,
    line: &[Expr; 3],
    roots: Vec<Expr>,
) -> Vec<VTuple> {
    let mut out = Vec::new();
    for rv in roots {
        let vals: Vec<Expr> = line.iter().map(|le| v_sub_one(le, t, &rv)).collect();
        if vals
            .iter()
            .any(|v| v_cmp(v, &Expr::int(0)) == Some(Ordering::Less))
        {
            continue;
        }
        let li = Expr::pow(vals[i].clone(), Expr::int(2));
        let lj = Expr::pow(vals[j].clone(), Expr::int(2));
        if let Some((xv, yv)) = v_inv_2x2(&rmps[i], &rmps[j], x, y, &li, &lj) {
            let env = BTreeMap::from([(x.clone(), xv), (y.clone(), yv)]);
            if v_tuple_satisfies(items, &env) {
                v_push_tup(&mut out, env);
            }
        }
    }
    out
}

fn v_has_syms(mp: &MultiPoly, syms: &[SymbolId]) -> bool {
    mp.terms()
        .keys()
        .any(|m| syms.iter().any(|s| m.contains_key(s)))
}

fn v_collect_sqrts(e: &Expr, out: &mut Vec<Expr>) {
    match e {
        Expr::Func(FuncKind::Sqrt, a) if a.len() == 1 && !a[0].free_symbols().is_empty() => {
            if !out.iter().any(|p| p == &a[0]) {
                out.push(a[0].clone());
            }
        }
        Expr::Add(xs) | Expr::Mul(xs) | Expr::Func(_, xs) => {
            xs.iter().for_each(|x| v_collect_sqrts(x, out))
        }
        Expr::Pow(b, ex) => {
            v_collect_sqrts(b, out);
            v_collect_sqrts(ex, out);
        }
        Expr::Rel(_, l, r) => {
            v_collect_sqrts(l, out);
            v_collect_sqrts(r, out);
        }
        _ => {}
    }
}

fn v_replace_sqrts(e: &Expr, rads: &[Expr], atoms: &[SymbolId; 3]) -> Expr {
    match e {
        Expr::Func(FuncKind::Sqrt, a) if a.len() == 1 => rads
            .iter()
            .zip(atoms)
            .find(|(r, _)| *r == &a[0])
            .map_or_else(|| e.clone(), |(_, at)| Expr::Symbol(at.clone())),
        Expr::Add(xs) => Expr::add(xs.iter().map(|c| v_replace_sqrts(c, rads, atoms)).collect()),
        Expr::Mul(xs) => Expr::mul(xs.iter().map(|c| v_replace_sqrts(c, rads, atoms)).collect()),
        Expr::Pow(b, ex) => Expr::pow(
            v_replace_sqrts(b, rads, atoms),
            v_replace_sqrts(ex, rads, atoms),
        ),
        _ => e.clone(),
    }
}

type VLinDepSpec = (usize, usize, usize, (Rat, Rat, Rat));

fn v_find_lin_dep(mps: &[MultiPoly], x: &SymbolId, y: &SymbolId) -> Option<VLinDepSpec> {
    for (i, j, k) in [(0, 1, 2), (0, 2, 1), (1, 2, 0)] {
        let (a1, b1, c1) = (
            v_poly_c1(&mps[i], x, 1),
            v_poly_c1(&mps[i], y, 1),
            v_poly_const(&mps[i]),
        );
        let (a2, b2, c2) = (
            v_poly_c1(&mps[j], x, 1),
            v_poly_c1(&mps[j], y, 1),
            v_poly_const(&mps[j]),
        );
        let det = a1
            .checked_mul(&b2)
            .ok()?
            .checked_sub(&a2.checked_mul(&b1).ok()?)
            .ok()?;
        if det.is_zero() {
            continue;
        }
        let (ak, bk, ck) = (
            v_poly_c1(&mps[k], x, 1),
            v_poly_c1(&mps[k], y, 1),
            v_poly_const(&mps[k]),
        );
        let al = ak
            .checked_mul(&b2)
            .ok()?
            .checked_sub(&bk.checked_mul(&a2).ok()?)
            .ok()?
            .checked_div(&det)
            .ok()?;
        let be = a1
            .checked_mul(&bk)
            .ok()?
            .checked_sub(&b1.checked_mul(&ak).ok()?)
            .ok()?
            .checked_div(&det)
            .ok()?;
        let ga = ck
            .checked_sub(&al.checked_mul(&c1).ok()?)
            .ok()?
            .checked_sub(&be.checked_mul(&c2).ok()?)
            .ok()?;
        return Some((i, j, k, (al, be, ga)));
    }
    None
}

fn v_solve_3atom(e1: &MultiPoly, e2: &MultiPoly, atoms: &[SymbolId; 3]) -> Option<[Expr; 3]> {
    let t = SymbolId::new("__vt");
    for piv in 0..3 {
        let (o1, o2) = ((piv + 1) % 3, (piv + 2) % 3);
        let (a11, a12, p1, c1) = (
            v_poly_c1(e1, &atoms[o1], 1),
            v_poly_c1(e1, &atoms[o2], 1),
            v_poly_c1(e1, &atoms[piv], 1),
            v_poly_const(e1),
        );
        let (a21, a22, p2, c2) = (
            v_poly_c1(e2, &atoms[o1], 1),
            v_poly_c1(e2, &atoms[o2], 1),
            v_poly_c1(e2, &atoms[piv], 1),
            v_poly_const(e2),
        );
        let det = a11
            .checked_mul(&a22)
            .ok()?
            .checked_sub(&a12.checked_mul(&a21).ok()?)
            .ok()?;
        if det.is_zero() {
            continue;
        }
        let lc = |r1: &Rat, r2: &Rat, k1: &Rat, k2: &Rat| -> Option<Expr> {
            Some(v_rat_expr(
                &k1.checked_mul(r1)
                    .ok()?
                    .checked_sub(&k2.checked_mul(r2).ok()?)
                    .ok()?
                    .neg_val()
                    .checked_div(&det)
                    .ok()?,
            ))
        };
        let mut out = [Expr::int(0), Expr::int(0), Expr::int(0)];
        out[piv] = Expr::Symbol(t.clone());
        out[o1] = Expr::add(vec![
            Expr::mul(vec![lc(&a22, &a12, &p1, &p2)?, Expr::Symbol(t.clone())]),
            lc(&a22, &a12, &c1, &c2)?,
        ]);
        out[o2] = Expr::add(vec![
            Expr::mul(vec![lc(&a11, &a21, &p2, &p1)?, Expr::Symbol(t)]),
            lc(&a11, &a21, &c2, &c1)?,
        ]);
        return Some(out);
    }
    None
}

fn v_inv_2x2(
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
    let inv = v_rat_expr(&Rat::one().checked_div(&det).ok()?);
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

fn v_push_tup(out: &mut Vec<VTuple>, env: VTuple) {
    if !out.iter().any(|p| {
        p.len() == env.len()
            && p.iter()
                .all(|(k, v)| env.get(k).is_some_and(|w| v_const_eq(v, w)))
    }) {
        out.push(env);
    }
}
