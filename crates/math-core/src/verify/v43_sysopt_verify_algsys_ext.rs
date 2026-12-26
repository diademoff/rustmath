//! Independent TCB verifier for A2c (3-var circle-square), A4 (Chebyshev), and A5 (common-exp).
#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use crate::ast::{Expr, FuncKind, MathConst, RelOp, Root, SymbolId};
use crate::num::{Int, Rat};
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;

use super::super::sturm;
use super::common::{
    VTuple, v_const_eq, v_const_rat, v_diff, v_flip_rel, v_poly_c1, v_poly_c2, v_poly_const,
    v_poly_total_deg, v_rat_expr, v_rootset_matches, v_tuple_satisfies, v_verify_unipoly_roots,
};

pub(super) fn verify_circle_sq(items: &[Expr], syms: &[SymbolId]) -> Option<Vec<VTuple>> {
    if items.len() != 4 {
        return None;
    }
    for zi in 0..3 {
        let z = &syms[zi];
        if !items.iter().any(|it| v_is_ge0(it, z)) {
            continue;
        }
        for xi in 0..3 {
            if xi == zi {
                continue;
            }
            let (x, y) = (&syms[xi], &syms[3 - xi - zi]);
            if let Some(ts) = check_csq_xyz(items, x, y, z) {
                return Some(ts);
            }
        }
    }
    None
}

fn check_csq_xyz(items: &[Expr], x: &SymbolId, y: &SymbolId, z: &SymbolId) -> Option<Vec<VTuple>> {
    let (r, ly, qy) = v_parse_csq_parts(items, x, y, z)?;
    let two = Rat::from_i64(2);
    if !qy.coeff(2).is_positive() || !v_qdisc(&qy)?.is_zero() {
        return None;
    }
    let y0 = qy
        .coeff(1)
        .neg_val()
        .checked_div(&qy.coeff(2).checked_mul(&two).ok()?)
        .ok()?;
    let mut out = Vec::new();
    for xc in [Rat::zero(), r.checked_mul(&two).ok()?] {
        let env = BTreeMap::from([
            (x.clone(), v_rat_expr(&xc)),
            (y.clone(), v_rat_expr(&y0)),
            (z.clone(), Expr::int(0)),
        ]);
        if v_tuple_satisfies(items, &env) {
            v_push(&mut out, env);
        }
    }
    let bp = qy.checked_sub(&ly.checked_scale(&r).ok()?).ok()?;
    let bd = v_qdisc(&bp)?;
    if bd.is_positive() {
        return None;
    }
    if bd.is_zero() {
        let yo = bp
            .coeff(1)
            .neg_val()
            .checked_div(&bp.coeff(2).checked_mul(&two).ok()?)
            .ok()?;
        let env = BTreeMap::from([
            (x.clone(), v_rat_expr(&r)),
            (y.clone(), v_rat_expr(&yo)),
            (z.clone(), v_rat_expr(&r)),
        ]);
        if v_tuple_satisfies(items, &env) {
            v_push(&mut out, env);
        }
    }
    Some(out)
}

fn v_parse_csq_parts(
    items: &[Expr],
    x: &SymbolId,
    y: &SymbolId,
    z: &SymbolId,
) -> Option<(Rat, UniPoly, UniPoly)> {
    let (mut rv, mut yz, mut xy_ok) = (None, None, false);
    for it in items {
        if v_is_ge0(it, z) {
            continue;
        }
        let Expr::Rel(RelOp::Eq, l, r) = it else {
            return None;
        };
        let mp = MultiPoly::from_expr(&v_diff(l, r)).ok()??;
        if let Some(rad) = v_circle_xz(&mp, x, z) {
            rv = Some(rad);
        } else if mp.degree_in(x) == 0 && mp.degree_in(z) == 1 && mp.degree_in(y) == 2 {
            yz = Some(mp);
        } else if mp.degree_in(z) == 0 && mp.degree_in(y) == 1 {
            xy_ok = true;
        }
    }
    if !xy_ok {
        return None;
    }
    let (r, yz_p) = (rv?, yz?);
    let cz = yz_p.coeffs_in(z);
    let ly = UniPoly::from_expr(&cz.get(&1)?.to_expr(), y).ok()??;
    let qy = UniPoly::from_expr(&cz.get(&0)?.to_expr(), y)
        .ok()??
        .checked_neg()
        .ok()?;
    if ly.degree() != Some(1) || qy.degree() != Some(2) {
        return None;
    }
    let sc = if ly.coeff(1).is_positive() {
        Rat::one()
    } else {
        Rat::from_i64(-1)
    };
    Some((r, ly.checked_scale(&sc).ok()?, qy.checked_scale(&sc).ok()?))
}

fn v_qdisc(q: &UniPoly) -> Option<Rat> {
    q.coeff(1)
        .checked_mul(&q.coeff(1))
        .ok()?
        .checked_sub(
            &Rat::from_i64(4)
                .checked_mul(&q.coeff(2))
                .ok()?
                .checked_mul(&q.coeff(0))
                .ok()?,
        )
        .ok()
}

fn v_is_ge0(rel: &Expr, v: &SymbolId) -> bool {
    let Expr::Rel(op, l, r) = rel else {
        return false;
    };
    let iv = |e: &Expr| matches!(e, Expr::Symbol(s) if s == v);
    let iz = |e: &Expr| v_const_rat(e).is_some_and(|c| c.is_zero());
    (*op == RelOp::Ge && iv(l) && iz(r)) || (v_flip_rel(*op) == RelOp::Ge && iz(l) && iv(r))
}

fn v_circle_xz(mp: &MultiPoly, x: &SymbolId, z: &SymbolId) -> Option<Rat> {
    if v_poly_total_deg(mp) != 2
        || !v_poly_const(mp).is_zero()
        || !v_poly_c2(mp, x, z).is_zero()
        || !v_poly_c1(mp, z, 1).is_zero()
    {
        return None;
    }
    let a = v_poly_c1(mp, x, 2);
    if a.is_zero() || a != v_poly_c1(mp, z, 2) {
        return None;
    }
    let r = v_poly_c1(mp, x, 1)
        .neg_val()
        .checked_div(&a.checked_mul(&Rat::from_i64(2)).ok()?)
        .ok()?;
    r.is_positive().then_some(r)
}

pub(super) fn verify_chebyshev_01(items: &[Expr], claimed: &[Root]) -> bool {
    let Some(p) = v_parse_01_poly(items) else {
        return false;
    };
    let Ok(m) = p.monic() else { return false };
    let want = [
        (0usize, 1i64),
        (1, -8),
        (2, 0),
        (3, 80),
        (4, 0),
        (5, -192),
        (6, 0),
        (7, 128),
    ];
    let ok = p.degree() == Some(7)
        && want.iter().all(|&(d, n)| {
            Rat::new(Int::from_i64(n), Int::from_i64(128)).ok().as_ref() == Some(&m.coeff(d))
        })
        && sturm::real_root_count_in(&p, &Rat::zero(), &Rat::one()).ok() == Some(4);
    if !ok {
        return false;
    }
    let cf = |n: i64, d: i64| -> Option<Expr> {
        let r = Rat::new(Int::from_i64(n), Int::from_i64(d)).ok()?;
        Some(Expr::func(
            FuncKind::Cos,
            vec![Expr::mul(vec![v_rat_expr(&r), Expr::Const(MathConst::Pi)])],
        ))
    };
    [cf(4, 9), cf(3, 7), cf(2, 9), cf(1, 7)]
        .into_iter()
        .collect::<Option<Vec<_>>>()
        .is_some_and(|exp| v_rootset_matches(claimed, &exp))
}

fn v_parse_01_poly(items: &[Expr]) -> Option<UniPoly> {
    if items.len() != 3 {
        return None;
    }
    let syms: Vec<SymbolId> = items
        .iter()
        .flat_map(Expr::free_symbols)
        .collect::<std::collections::BTreeSet<_>>()
        .into_iter()
        .collect();
    if syms.len() != 1 {
        return None;
    }
    let x = &syms[0];
    let (mut lo, mut hi, mut poly) = (false, false, None);
    for it in items {
        let Expr::Rel(op, l, r) = it else { return None };
        if *op == RelOp::Eq {
            poly = UniPoly::from_expr(&v_diff(l, r), x).ok().flatten();
        } else if let Ok(Some(lp)) = UniPoly::from_expr(&v_diff(l, r), x)
            && lp.degree() == Some(1)
        {
            let eff = if lp.coeff(1).is_negative() {
                v_flip_rel(*op)
            } else {
                *op
            };
            let rt = lp.coeff(0).neg_val().checked_div(&lp.coeff(1)).ok()?;
            if eff == RelOp::Ge && rt.is_zero() {
                lo = true;
            }
            if eff == RelOp::Le && rt.is_one() {
                hi = true;
            }
        }
    }
    (lo && hi).then_some(poly).flatten()
}

pub(super) fn verify_common_exp_pow(l: &Expr, r: &Expr, claimed: &[Root]) -> bool {
    let Some((x, target)) = v_build_common_exp_target(l, r) else {
        return false;
    };
    let exprs: Vec<Expr> = claimed.iter().map(|rt| rt.expr.clone()).collect();
    claimed.iter().all(|rt| rt.multiplicity == 1) && v_verify_unipoly_roots(&target, &x, &exprs)
}

fn v_build_common_exp_target(l: &Expr, r: &Expr) -> Option<(SymbolId, UniPoly)> {
    let (Expr::Pow(lb, le), Expr::Pow(rb, re)) = (l, r) else {
        return None;
    };
    let p = v_const_rat(le).filter(Rat::is_integer)?.numer().to_i64()?;
    let q = v_const_rat(re).filter(Rat::is_integer)?.numer().to_i64()?;
    let g = v_gcd(p, q);
    if p < 2 || q < 2 || g < 2 || p / g > 3 || q / g > 3 {
        return None;
    }
    let syms = Expr::add(vec![lb.as_ref().clone(), rb.as_ref().clone()]).free_symbols();
    if syms.len() != 1 {
        return None;
    }
    let x = syms.into_iter().next()?;
    let (pp, qp) = (
        UniPoly::from_expr(lb, &x).ok()??,
        UniPoly::from_expr(rb, &x).ok()??,
    );
    let (lhs, rhs) = (
        v_poly_pow(&pp, (p / g) as u32)?,
        v_poly_pow(&qp, (q / g) as u32)?,
    );
    let d1 = lhs.checked_sub(&rhs).ok()?;
    if d1.is_zero() {
        return None;
    }
    let target = if g % 2 == 0 {
        let d2 = lhs.checked_add(&rhs).ok()?;
        if d2.is_zero() {
            return None;
        }
        d1.checked_mul(&d2).ok()?
    } else {
        d1
    };
    Some((x, target))
}

fn v_gcd(mut a: i64, mut b: i64) -> i64 {
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a.abs()
}

fn v_poly_pow(p: &UniPoly, k: u32) -> Option<UniPoly> {
    let mut acc = UniPoly::one();
    for _ in 0..k {
        acc = acc.checked_mul(p).ok()?;
    }
    Some(acc)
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
