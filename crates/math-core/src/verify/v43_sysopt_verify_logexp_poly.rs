//! Independent TCB verifier for prime-power log lifts & 2-var poly completeness (LE1b).
#![forbid(unsafe_code)]

use core::cmp::Ordering;
use std::collections::BTreeMap;

use crate::ast::{Expr, FuncKind, RelOp, SymbolId};
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;

use super::common::{
    VTuple, v_cmp, v_const_eq, v_const_rat, v_diff, v_poly_c1, v_poly_const, v_sub_one,
    v_tuple_satisfies, v_verify_unipoly_roots,
};
use super::logexp_v::{find_log_b_v, v_prime_pow};

pub(super) fn check_log_lift_complete(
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
    let mut any_log = false;
    let mut polys = Vec::new();
    for eq in items {
        if find_log_b_v(eq).is_some() {
            any_log = true;
            let Some(mp) = v_lift_log_eq(eq) else {
                return false;
            };
            polys.push(mp);
        } else {
            let Expr::Rel(RelOp::Eq, l, r) = eq else {
                return false;
            };
            let Ok(Some(mp)) = MultiPoly::from_expr(&v_diff(l, r)) else {
                return false;
            };
            polys.push(mp);
        }
    }
    if !any_log {
        return false;
    }
    verify_2var_poly_completeness(&polys[0], &polys[1], &vars[0], &vars[1], items, tuples)
}

fn v_lift_log_eq(eq: &Expr) -> Option<MultiPoly> {
    let Expr::Rel(RelOp::Eq, l, r) = eq else {
        return None;
    };
    let (b, csum, logs) = v_parse_log_terms(&v_diff(l, r))?;
    let mut scale = 1i64;
    for (c, _) in &logs {
        scale = v_lcm_i64(scale, c.denom().to_i64()?)?;
    }
    if scale > 6 {
        return None;
    }
    let re = csum.neg_val().checked_mul(&Rat::from_i64(scale)).ok()?;
    if !re.is_integer() {
        return None;
    }
    let rv = b
        .checked_pow(i32::try_from(re.numer().to_i64()?).ok()?)
        .ok()?;
    let (mut num, mut den) = (MultiPoly::one(), MultiPoly::constant(rv));
    for (c, arg) in logs {
        let ei = c
            .checked_mul(&Rat::from_i64(scale))
            .ok()?
            .numer()
            .to_i64()?;
        if ei.unsigned_abs() > 4 {
            return None;
        }
        let amp = MultiPoly::from_expr(&arg).ok()??;
        let p = u32::try_from(ei.unsigned_abs()).ok()?;
        if ei > 0 {
            num = num.checked_mul(&amp.checked_pow(p).ok()?).ok()?;
        } else if ei < 0 {
            den = den.checked_mul(&amp.checked_pow(p).ok()?).ok()?;
        }
    }
    num.checked_sub(&den).ok()
}

type VLogTerms = (Rat, Rat, Vec<(Rat, Expr)>);

fn v_parse_log_terms(diff: &Expr) -> Option<VLogTerms> {
    let mut terms = Vec::new();
    fn flat(e: &Expr, out: &mut Vec<Expr>) {
        if let Expr::Add(xs) = e {
            xs.iter().for_each(|x| flat(x, out));
        } else {
            out.push(e.clone());
        }
    }
    flat(diff, &mut terms);
    let (mut base, mut logs, mut csum) = (None, Vec::new(), Rat::zero());
    for t in terms {
        if let Some(c) = v_const_rat(&t) {
            csum = csum.checked_add(&c).ok()?;
            continue;
        }
        let (c, arg, b) = v_peel_log_term(&t)?;
        let (pb, bk) = v_prime_pow(&b)?;
        if base.as_ref().is_some_and(|p| p != &pb) {
            return None;
        }
        base = Some(pb);
        logs.push((c.checked_div(&Rat::from_i64(bk)).ok()?, arg));
    }
    Some((base?, csum, logs))
}

fn v_peel_log_term(t: &Expr) -> Option<(Rat, Expr, Rat)> {
    match t {
        Expr::Func(FuncKind::Log, a) if a.len() == 2 => {
            Some((Rat::one(), a[0].clone(), v_const_rat(&a[1])?))
        }
        Expr::Mul(xs) => {
            let (mut c, mut f) = (Rat::one(), None);
            for x in xs {
                if let Expr::Func(FuncKind::Log, a) = x
                    && a.len() == 2
                    && f.is_none()
                {
                    f = Some((a[0].clone(), v_const_rat(&a[1])?));
                } else {
                    c = c.checked_mul(&v_const_rat(x)?).ok()?;
                }
            }
            let (a, b) = f?;
            Some((c, a, b))
        }
        _ => None,
    }
}

fn v_lcm_i64(a: i64, b: i64) -> Option<i64> {
    let (mut x, mut y) = (a.abs(), b.abs());
    while y != 0 {
        let t = x % y;
        x = y;
        y = t;
    }
    (x != 0)
        .then(|| (a / x).checked_mul(b).map(i64::abs))
        .flatten()
}

pub(super) fn verify_2var_poly_completeness(
    p1: &MultiPoly,
    p2: &MultiPoly,
    vx: &SymbolId,
    vy: &SymbolId,
    items: &[Expr],
    tuples: &[VTuple],
) -> bool {
    if let Some(ok) = check_lin_elim_complete(p1, p2, vx, vy, items, tuples) {
        return ok;
    }
    if let Some(ok) = check_biquad_complete(p1, p2, vx, vy, items, tuples) {
        return ok;
    }
    check_homog_deg_complete(p1, p2, vx, vy, items, tuples)
}

fn check_lin_elim_complete(
    p1: &MultiPoly,
    p2: &MultiPoly,
    vx: &SymbolId,
    vy: &SymbolId,
    items: &[Expr],
    tuples: &[VTuple],
) -> Option<bool> {
    for (lin, other) in [(p1, p2), (p2, p1)] {
        if !lin.terms().keys().all(|m| m.values().sum::<u32>() <= 1) {
            continue;
        }
        for (elim, keep) in [(vx, vy), (vy, vx)] {
            let ce = v_poly_c1(lin, elim, 1);
            if ce.is_zero() {
                continue;
            }
            let Ok(inv) = ce.neg_val().checked_recip() else {
                continue;
            };
            let (Ok(s1), Ok(s0)) = (
                v_poly_c1(lin, keep, 1).checked_mul(&inv),
                v_poly_const(lin).checked_mul(&inv),
            ) else {
                continue;
            };
            let Ok(repl) = MultiPoly::var(keep.clone())
                .checked_scale(&s1)
                .and_then(|v| v.checked_add(&MultiPoly::constant(s0)))
            else {
                continue;
            };
            let Ok(sub) = other.substitute_var(elim, &repl) else {
                continue;
            };
            if sub.is_zero() {
                return Some(false);
            }
            if let Ok(Some(uni)) = UniPoly::from_expr(&sub.to_expr(), keep)
                && let Some(cnt) =
                    count_valid_unipoly_roots(&uni, keep, elim, &repl.to_expr(), items)
            {
                return Some(tuples.len() == cnt);
            }
        }
    }
    None
}

fn check_biquad_complete(
    p1: &MultiPoly,
    p2: &MultiPoly,
    vx: &SymbolId,
    vy: &SymbolId,
    items: &[Expr],
    tuples: &[VTuple],
) -> Option<bool> {
    let even = |p: &MultiPoly| p.terms().keys().all(|m| m.values().all(|&e| e % 2 == 0));
    if !even(p1) || !even(p2) {
        return None;
    }
    let (u, v) = (SymbolId::new("__vu"), SymbolId::new("__vv"));
    let (q1, q2) = (
        v_halve_even_poly(p1, vx, &u, &v)?,
        v_halve_even_poly(p2, vx, &u, &v)?,
    );
    for (lin, other) in [(&q1, &q2), (&q2, &q1)] {
        if !lin.terms().keys().all(|m| m.values().sum::<u32>() <= 1) {
            continue;
        }
        let ce = v_poly_c1(lin, &u, 1);
        if ce.is_zero() {
            continue;
        }
        let inv = ce.neg_val().checked_recip().ok()?;
        let repl = MultiPoly::var(v.clone())
            .checked_scale(&v_poly_c1(lin, &v, 1).checked_mul(&inv).ok()?)
            .ok()?
            .checked_add(&MultiPoly::constant(
                v_poly_const(lin).checked_mul(&inv).ok()?,
            ))
            .ok()?;
        let sub = other.substitute_var(&u, &repl).ok()?;
        if let Ok(Some(uni)) = UniPoly::from_expr(&sub.to_expr(), &v)
            && uni.degree() == Some(2)
            && let Some(vrts) =
                super::common::v_quad_roots_rat(&uni.coeff(2), &uni.coeff(1), &uni.coeff(0))
        {
            return Some(
                tuples.len() == count_biquad_valid(&vrts, &repl.to_expr(), &v, vx, vy, items),
            );
        }
    }
    None
}

fn v_halve_even_poly(
    p: &MultiPoly,
    vx: &SymbolId,
    u: &SymbolId,
    v: &SymbolId,
) -> Option<MultiPoly> {
    let mut terms = BTreeMap::new();
    for (m, c) in p.terms() {
        let mut nm = BTreeMap::new();
        for (s, &e) in m {
            nm.insert(if s == vx { u.clone() } else { v.clone() }, e / 2);
        }
        terms.insert(nm, c.clone());
    }
    MultiPoly::from_terms(terms).ok()
}

fn count_biquad_valid(
    vrts: &[Expr],
    repl_e: &Expr,
    v: &SymbolId,
    vx: &SymbolId,
    vy: &SymbolId,
    items: &[Expr],
) -> usize {
    let mut cnt = 0usize;
    for vr in vrts {
        if v_cmp(vr, &Expr::int(0)) != Some(Ordering::Greater) {
            continue;
        }
        let ur = v_sub_one(repl_e, v, vr);
        if v_cmp(&ur, &Expr::int(0)) != Some(Ordering::Greater) {
            continue;
        }
        let (sx, sy) = (
            Expr::func(FuncKind::Sqrt, vec![ur]),
            Expr::func(FuncKind::Sqrt, vec![vr.clone()]),
        );
        for xs in [sx.clone(), Expr::mul(vec![Expr::int(-1), sx])] {
            for ys in [sy.clone(), Expr::mul(vec![Expr::int(-1), sy.clone()])] {
                let t = BTreeMap::from([(vx.clone(), xs.clone()), (vy.clone(), ys)]);
                if v_tuple_satisfies(items, &t) {
                    cnt += 1;
                }
            }
        }
    }
    cnt
}

fn count_valid_unipoly_roots(
    uni: &UniPoly,
    keep: &SymbolId,
    elim: &SymbolId,
    repl_e: &Expr,
    items: &[Expr],
) -> Option<usize> {
    if uni.degree().is_none_or(|d| d > 2) {
        return None;
    }
    let a = if uni.degree() == Some(2) {
        uni.coeff(2)
    } else {
        Rat::zero()
    };
    let rts = super::common::v_quad_roots_rat(&a, &uni.coeff(1), &uni.coeff(0))?;
    let mut cnt = 0usize;
    for r in rts {
        let ev = v_sub_one(repl_e, keep, &r);
        let t = BTreeMap::from([(keep.clone(), r), (elim.clone(), ev)]);
        if v_tuple_satisfies(items, &t) {
            cnt += 1;
        }
    }
    Some(cnt)
}

fn check_homog_deg_complete(
    p1: &MultiPoly,
    p2: &MultiPoly,
    vx: &SymbolId,
    vy: &SymbolId,
    _items: &[Expr],
    tuples: &[VTuple],
) -> bool {
    let (Some((3, k1)), Some((3, k2))) = (v_homog_deg_const(p1), v_homog_deg_const(p2)) else {
        return false;
    };
    if k1.is_zero() || k2.is_zero() {
        return false;
    }
    let (Ok(h1), Ok(h2)) = (
        p1.checked_add(&MultiPoly::constant(k1.clone())),
        p2.checked_add(&MultiPoly::constant(k2.clone())),
    ) else {
        return false;
    };
    let Ok(elim) = h1
        .checked_scale(&k2)
        .and_then(|a| h2.checked_scale(&k1).and_then(|b| a.checked_sub(&b)))
    else {
        return false;
    };
    let Ok(dehom) = elim.substitute_var(vy, &MultiPoly::one()) else {
        return false;
    };
    let Ok(Some(tp)) = UniPoly::from_expr(&dehom.to_expr(), vx) else {
        return false;
    };
    let Some(mut ratios) = v_collect_ratios(vx, vy, tuples) else {
        return false;
    };
    if v_verify_unipoly_roots(&tp, vx, &ratios) {
        return tuples.len() == ratios.len();
    }
    if tp.eval_rat(&Rat::from_i64(-1)).is_ok_and(|v| v.is_zero()) {
        ratios.push(Expr::int(-1));
        return v_verify_unipoly_roots(&tp, vx, &ratios) && tuples.len() + 1 == ratios.len();
    }
    false
}

fn v_homog_deg_const(p: &MultiPoly) -> Option<(u32, Rat)> {
    let c = v_poly_const(p);
    let mut deg = None;
    for m in p.terms().keys() {
        let d: u32 = m.values().sum();
        if d == 0 {
            continue;
        }
        if deg.is_some_and(|prev| prev != d) {
            return None;
        }
        deg = Some(d);
    }
    Some((deg?, c.neg_val()))
}

fn v_collect_ratios(vx: &SymbolId, vy: &SymbolId, tuples: &[VTuple]) -> Option<Vec<Expr>> {
    let mut ratios = Vec::new();
    for t in tuples {
        let (xv, yv) = (t.get(vx)?, t.get(vy)?);
        let rat_e = Expr::mul(vec![xv.clone(), Expr::pow(yv.clone(), Expr::int(-1))]);
        if !ratios.iter().any(|p| v_const_eq(p, &rat_e)) {
            ratios.push(rat_e);
        }
    }
    Some(ratios)
}
