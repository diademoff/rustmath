//! Independent TCB verifier for RA3 (sym `Q(sqrt(d))`) and RA4 (segment-circle).
#![forbid(unsafe_code)]

use core::cmp::Ordering;
use std::collections::BTreeMap;

use crate::ast::{Expr, FuncKind, RelOp, SymbolId};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;

use super::super::sturm;
use super::common::{
    VTuple, v_cmp, v_const_eq, v_diff, v_eval_rel, v_poly_c1, v_poly_c2, v_poly_const,
    v_poly_total_deg, v_quad_roots_rat, v_rat_expr, v_sub_one, v_tuple_satisfies,
};

pub(super) fn verify_sym_quad_surd(items: &[Expr], syms: &[SymbolId]) -> Option<Vec<VTuple>> {
    let (x, y) = (&syms[0], &syms[1]);
    let (k2, (cs, cp, k1)) = v_parse_sym_quad_surd(items, x, y)?;
    let two = QuadSurd::from_rat(&Rat::from_i64(2));
    let a = QuadSurd::from_rat(&cp);
    let b = QuadSurd::from_rat(&cs).checked_mul(&two).ok()?;
    let c = QuadSurd::from_rat(&Rat::zero())
        .checked_sub(&a.checked_mul(&k2).ok()?)
        .ok()?
        .checked_sub(&two.checked_mul(&k1).ok()?)
        .ok()?;
    let mut out = Vec::new();
    for s_q in v_quad_surd_roots(&a, &b, &c)? {
        let p_q = s_q
            .checked_mul(&s_q)
            .ok()?
            .checked_sub(&k2)
            .ok()?
            .checked_div(&two)
            .ok()?;
        let neg_s = QuadSurd::from_rat(&Rat::zero()).checked_sub(&s_q).ok()?;
        let Some(rts) = v_quad_surd_roots(&QuadSurd::from_rat(&Rat::one()), &neg_s, &p_q) else {
            continue;
        };
        for r1 in &rts {
            let r2 = s_q.checked_sub(r1).ok()?;
            let env = BTreeMap::from([(x.clone(), r1.to_expr()), (y.clone(), r2.to_expr())]);
            if v_tuple_satisfies(items, &env) {
                v_push_tup(&mut out, env);
            }
        }
    }
    Some(out)
}

fn v_parse_sym_quad_surd(
    items: &[Expr],
    x: &SymbolId,
    y: &SymbolId,
) -> Option<(QuadSurd, (Rat, Rat, QuadSurd))> {
    let (mut sq_k, mut mix) = (None, None);
    for eq in items {
        let Expr::Rel(RelOp::Eq, l, r) = eq else {
            return None;
        };
        for (ps, cs) in [(l.as_ref(), r.as_ref()), (r.as_ref(), l.as_ref())] {
            if !cs.free_symbols().is_empty() {
                continue;
            }
            let Ok(Some(q)) = QuadSurd::try_from_expr(cs) else {
                continue;
            };
            let Ok(Some(mp)) = MultiPoly::from_expr(ps) else {
                continue;
            };
            let adj = q
                .checked_sub(&QuadSurd::from_rat(&v_poly_const(&mp)))
                .ok()?;
            let (ax2, ay2, axy, ax, ay) = (
                v_poly_c1(&mp, x, 2),
                v_poly_c1(&mp, y, 2),
                v_poly_c2(&mp, x, y),
                v_poly_c1(&mp, x, 1),
                v_poly_c1(&mp, y, 1),
            );
            if v_poly_total_deg(&mp) == 2
                && ax2 == ay2
                && !ax2.is_zero()
                && axy.is_zero()
                && ax.is_zero()
                && ay.is_zero()
            {
                sq_k = Some(adj.checked_div(&QuadSurd::from_rat(&ax2)).ok()?);
            } else if v_poly_total_deg(&mp) == 2
                && ax2.is_zero()
                && ay2.is_zero()
                && ax == ay
                && !axy.is_zero()
            {
                mix = Some((ax, axy, adj));
            }
        }
    }
    Some((sq_k?, mix?))
}

fn v_denest(s: &QuadSurd) -> Option<QuadSurd> {
    if s.sign_real().ok()? == Ordering::Less {
        return None;
    }
    if s.b().is_zero() {
        return QuadSurd::from_sqrt_rat(s.a()).ok();
    }
    let d_rat = Rat::from_int(s.d().clone());
    let norm = s
        .a()
        .checked_mul(s.a())
        .ok()?
        .checked_sub(&s.b().checked_mul(s.b()).ok()?.checked_mul(&d_rat).ok()?)
        .ok()?;
    let m = norm.checked_exact_sqrt().ok()??;
    let two = Rat::from_i64(2);
    let u = s
        .a()
        .checked_add(&m)
        .ok()?
        .checked_div(&two)
        .ok()?
        .checked_exact_sqrt()
        .ok()??;
    if u.is_zero() {
        return None;
    }
    let v = s.b().checked_div(&two.checked_mul(&u).ok()?).ok()?;
    let r = QuadSurd::new(u, v, s.d().clone()).ok()?;
    (r.checked_mul(&r).ok()? == *s).then_some(r)
}

fn v_quad_surd_roots(a: &QuadSurd, b: &QuadSurd, c: &QuadSurd) -> Option<Vec<QuadSurd>> {
    if a.is_zero() {
        return None;
    }
    let four = QuadSurd::from_rat(&Rat::from_i64(4));
    let two_a = QuadSurd::from_rat(&Rat::from_i64(2)).checked_mul(a).ok()?;
    let disc = b
        .checked_mul(b)
        .ok()?
        .checked_sub(&four.checked_mul(a).ok()?.checked_mul(c).ok()?)
        .ok()?;
    let neg_b = QuadSurd::from_rat(&Rat::zero()).checked_sub(b).ok()?;
    match disc.sign_real().ok()? {
        Ordering::Less => Some(Vec::new()),
        Ordering::Equal => Some(vec![neg_b.checked_div(&two_a).ok()?]),
        Ordering::Greater => {
            let sd = v_denest(&disc)?;
            Some(vec![
                neg_b.checked_sub(&sd).ok()?.checked_div(&two_a).ok()?,
                neg_b.checked_add(&sd).ok()?.checked_div(&two_a).ok()?,
            ])
        }
    }
}

pub(super) fn verify_segment_circle(items: &[Expr], syms: &[SymbolId]) -> Option<Vec<VTuple>> {
    let (x, y) = (&syms[0], &syms[1]);
    let (mut seg, mut curve) = (None, None);
    for eq in items {
        let Expr::Rel(RelOp::Eq, l, r) = eq else {
            return None;
        };
        if let Some(s) = v_parse_seg(l, r, x, y) {
            seg = Some(s);
        } else if let Ok(Some(mp)) = MultiPoly::from_expr(&v_diff(l, r))
            && !mp.is_zero()
            && v_poly_total_deg(&mp) <= 2
        {
            curve = Some(mp);
        }
    }
    let ((x1, y1), (x2, y2)) = seg?;
    let cmp = curve?;
    let t = SymbolId::new("__vt");
    let (dx, dy) = (x2.checked_sub(&x1).ok()?, y2.checked_sub(&y1).ok()?);
    let xt = Expr::add(vec![
        v_rat_expr(&x1),
        Expr::mul(vec![v_rat_expr(&dx), Expr::Symbol(t.clone())]),
    ]);
    let yt = Expr::add(vec![
        v_rat_expr(&y1),
        Expr::mul(vec![v_rat_expr(&dy), Expr::Symbol(t.clone())]),
    ]);
    let up =
        UniPoly::from_expr(&v_sub_one(&v_sub_one(&cmp.to_expr(), x, &xt), y, &yt), &t).ok()??;
    if up.is_zero() || up.degree()? > 2 {
        return None;
    }
    let rts = v_quad_roots_rat(&up.coeff(2), &up.coeff(1), &up.coeff(0))?;
    let mut out = Vec::new();
    for tv in rts {
        if v_cmp(&tv, &Expr::int(0)) == Some(Ordering::Less)
            || v_cmp(&tv, &Expr::int(1)) == Some(Ordering::Greater)
        {
            continue;
        }
        let env = BTreeMap::from([
            (x.clone(), v_sub_one(&xt, &t, &tv)),
            (y.clone(), v_sub_one(&yt, &t, &tv)),
        ]);
        if v_eval_rel(&Expr::rel(RelOp::Eq, cmp.to_expr(), Expr::int(0)), &env) == Some(true) {
            v_push_tup(&mut out, env);
        }
    }
    let st = sturm::real_root_count_in(&up, &Rat::zero(), &Rat::one()).ok()?;
    (out.len() == st).then_some(out)
}

fn v_parse_seg(l: &Expr, r: &Expr, x: &SymbolId, y: &SymbolId) -> Option<((Rat, Rat), (Rat, Rat))> {
    for (se, re) in [(l, r), (r, l)] {
        if !re.free_symbols().is_empty() {
            continue;
        }
        let Expr::Add(ts) = se else { continue };
        if ts.len() != 2 {
            continue;
        }
        let (p1, p2) = (v_dist_center(&ts[0], x, y)?, v_dist_center(&ts[1], x, y)?);
        let (dx, dy) = (p1.0.checked_sub(&p2.0).ok()?, p1.1.checked_sub(&p2.1).ok()?);
        let d2 = dx
            .checked_mul(&dx)
            .ok()?
            .checked_add(&dy.checked_mul(&dy).ok()?)
            .ok()?;
        if !d2.is_zero()
            && v_cmp(re, &Expr::int(0)) == Some(Ordering::Greater)
            && v_const_eq(&Expr::pow(re.clone(), Expr::int(2)), &v_rat_expr(&d2))
        {
            return Some((p1, p2));
        }
    }
    None
}

fn v_dist_center(e: &Expr, x: &SymbolId, y: &SymbolId) -> Option<(Rat, Rat)> {
    let Expr::Func(FuncKind::Sqrt, a) = e else {
        return None;
    };
    if a.len() != 1 {
        return None;
    }
    let mp = MultiPoly::from_expr(&a[0]).ok()??;
    if v_poly_total_deg(&mp) != 2
        || v_poly_c1(&mp, x, 2) != Rat::one()
        || v_poly_c1(&mp, y, 2) != Rat::one()
        || !v_poly_c2(&mp, x, y).is_zero()
    {
        return None;
    }
    let two = Rat::from_i64(2);
    let (cx, cy) = (
        v_poly_c1(&mp, x, 1).neg_val().checked_div(&two).ok()?,
        v_poly_c1(&mp, y, 1).neg_val().checked_div(&two).ok()?,
    );
    let c = cx
        .checked_mul(&cx)
        .ok()?
        .checked_add(&cy.checked_mul(&cy).ok()?)
        .ok()?;
    (v_poly_const(&mp) == c).then_some((cx, cy))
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
