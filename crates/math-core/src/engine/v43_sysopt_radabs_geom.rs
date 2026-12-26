//! Symmetric `Q(sqrt(d))` quadratic and segment-circle radical systems (RA3, RA4).
#![forbid(unsafe_code)]

use core::cmp::Ordering;
use std::collections::BTreeMap;

use crate::ast::{Expr, FuncKind, RelOp, RuleId, SymbolId};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;

use super::common::{
    clean, dedup_tuples, diff_expr, eval_rel_at, exact_cmp, exact_eq, poly_coeff_1, poly_coeff_2,
    poly_const, poly_total_degree, rat_expr, solve_quad_rat, solve_quad_surd, sub_one, tuple_ok,
};
use super::radabs::RadSysAns;

/// RA3: Symmetric quadratic system over `Q(sqrt(d))` with exact surd denesting.
pub(super) fn try_sym_quad_surd(items: &[Expr], syms: &[SymbolId]) -> Option<RadSysAns> {
    let (x, y) = (&syms[0], &syms[1]);
    let (k2, (cs, cp, k1)) = parse_sym_quad_surd_pair(items, syms)?;
    let two = QuadSurd::from_rat(&Rat::from_i64(2));
    let a = QuadSurd::from_rat(&cp);
    let b = QuadSurd::from_rat(&cs).checked_mul(&two).ok()?;
    let c = QuadSurd::from_rat(&Rat::zero())
        .checked_sub(&a.checked_mul(&k2).ok()?)
        .ok()?
        .checked_sub(&two.checked_mul(&k1).ok()?)
        .ok()?;
    let s_roots = solve_quad_surd(&a, &b, &c)?;
    let tuples = expand_sym_surd_roots(items, x, y, &k2, s_roots)?;
    Some(RadSysAns {
        vars: syms.to_vec(),
        tuples: dedup_tuples(syms, tuples),
        rule: RuleId::new("sys_v43_sym_diff"),
    })
}

fn parse_sym_quad_surd_pair(
    items: &[Expr],
    syms: &[SymbolId],
) -> Option<(QuadSurd, (Rat, Rat, QuadSurd))> {
    let (x, y) = (&syms[0], &syms[1]);
    let (mut sq_k, mut mix) = (None, None);
    for eq in items {
        let Expr::Rel(RelOp::Eq, l, r) = eq else {
            return None;
        };
        if let Some((mp, rhs)) = split_poly_surd_eq(l, r, syms) {
            let (ax2, ay2, axy, ax, ay) = (
                poly_coeff_1(&mp, x, 2),
                poly_coeff_1(&mp, y, 2),
                poly_coeff_2(&mp, x, y),
                poly_coeff_1(&mp, x, 1),
                poly_coeff_1(&mp, y, 1),
            );
            if poly_total_degree(&mp) == 2
                && ax2 == ay2
                && !ax2.is_zero()
                && axy.is_zero()
                && ax.is_zero()
                && ay.is_zero()
            {
                sq_k = Some(rhs.checked_div(&QuadSurd::from_rat(&ax2)).ok()?);
            } else if poly_total_degree(&mp) == 2
                && ax2.is_zero()
                && ay2.is_zero()
                && ax == ay
                && !axy.is_zero()
            {
                mix = Some((ax, axy, rhs));
            }
        }
    }
    Some((sq_k?, mix?))
}

fn expand_sym_surd_roots(
    items: &[Expr],
    x: &SymbolId,
    y: &SymbolId,
    k2: &QuadSurd,
    s_roots: Vec<Expr>,
) -> Option<Vec<BTreeMap<SymbolId, Expr>>> {
    let one = QuadSurd::from_rat(&Rat::one());
    let two = QuadSurd::from_rat(&Rat::from_i64(2));
    let mut tuples = Vec::new();
    for s_e in s_roots {
        let s_q = QuadSurd::try_from_expr(&s_e).ok()??;
        let p_q = s_q
            .checked_mul(&s_q)
            .ok()?
            .checked_sub(k2)
            .ok()?
            .checked_div(&two)
            .ok()?;
        let neg_s = QuadSurd::from_rat(&Rat::zero()).checked_sub(&s_q).ok()?;
        let Some(roots) = solve_quad_surd(&one, &neg_s, &p_q) else {
            continue;
        };
        for r1 in &roots {
            let r2 = clean(&diff_expr(&s_e, r1));
            let env = BTreeMap::from([(x.clone(), r1.clone()), (y.clone(), r2)]);
            if tuple_ok(items, &env) {
                tuples.push(env);
            }
        }
    }
    Some(tuples)
}

fn split_poly_surd_eq(l: &Expr, r: &Expr, syms: &[SymbolId]) -> Option<(MultiPoly, QuadSurd)> {
    for (p_side, c_side) in [(l, r), (r, l)] {
        if c_side.free_symbols().is_empty()
            && let Ok(Some(q)) = QuadSurd::try_from_expr(c_side)
            && let Ok(Some(mp)) = MultiPoly::from_expr(p_side)
            && syms.iter().all(|s| mp.degree_in(s) <= 2)
        {
            let adj = q.checked_sub(&QuadSurd::from_rat(&poly_const(&mp))).ok()?;
            let no_c = mp.checked_sub(&MultiPoly::constant(poly_const(&mp))).ok()?;
            return Some((no_c, adj));
        }
    }
    None
}

/// RA4: Circle/quad + triangle-inequality segment `|P P_1| + |P P_2| = |P_1 P_2|`.
pub(super) fn try_segment_circle(items: &[Expr], syms: &[SymbolId]) -> Option<RadSysAns> {
    let (x, y) = (&syms[0], &syms[1]);
    let (((x1, y1), (x2, y2)), curve_mp) = parse_segment_and_curve(items, x, y)?;
    let t = SymbolId::new("__rt");
    let xt = Expr::add(vec![
        rat_expr(&x1),
        Expr::mul(vec![
            rat_expr(&x2.checked_sub(&x1).ok()?),
            Expr::Symbol(t.clone()),
        ]),
    ]);
    let yt = Expr::add(vec![
        rat_expr(&y1),
        Expr::mul(vec![
            rat_expr(&y2.checked_sub(&y1).ok()?),
            Expr::Symbol(t.clone()),
        ]),
    ]);
    let sub = sub_one(&sub_one(&curve_mp.to_expr(), x, &xt), y, &yt);
    let up = UniPoly::from_expr(&sub, &t).ok()??;
    if up.is_zero() || up.degree()? > 2 {
        return None;
    }
    let eq_c = Expr::rel(RelOp::Eq, curve_mp.to_expr(), Expr::int(0));
    let mut tuples = Vec::new();
    for tv in solve_quad_rat(&up.coeff(2), &up.coeff(1), &up.coeff(0))? {
        if exact_cmp(&tv, &Expr::int(0)) == Some(Ordering::Less)
            || exact_cmp(&tv, &Expr::int(1)) == Some(Ordering::Greater)
        {
            continue;
        }
        let env = BTreeMap::from([
            (x.clone(), clean(&sub_one(&xt, &t, &tv))),
            (y.clone(), clean(&sub_one(&yt, &t, &tv))),
        ]);
        if eval_rel_at(&eq_c, &env) == Some(true) {
            tuples.push(env);
        }
    }
    Some(RadSysAns {
        vars: syms.to_vec(),
        tuples: dedup_tuples(syms, tuples),
        rule: RuleId::new("sys_v43_rad_iso"),
    })
}

type SegPoint = (Rat, Rat);
type SegAndCurve = ((SegPoint, SegPoint), MultiPoly);

fn parse_segment_and_curve(items: &[Expr], x: &SymbolId, y: &SymbolId) -> Option<SegAndCurve> {
    let (mut seg, mut curve) = (None, None);
    for eq in items {
        let Expr::Rel(RelOp::Eq, l, r) = eq else {
            return None;
        };
        if let Some(s) = parse_segment_eq(l, r, x, y) {
            seg = Some(s);
        } else if let Ok(Some(mp)) = MultiPoly::from_expr(&diff_expr(l, r))
            && !mp.is_zero()
            && poly_total_degree(&mp) <= 2
        {
            curve = Some(mp);
        }
    }
    Some((seg?, curve?))
}

fn parse_segment_eq(
    l: &Expr,
    r: &Expr,
    x: &SymbolId,
    y: &SymbolId,
) -> Option<((Rat, Rat), (Rat, Rat))> {
    for (sum_e, rhs_e) in [(l, r), (r, l)] {
        if !rhs_e.free_symbols().is_empty() {
            continue;
        }
        let Expr::Add(ts) = sum_e else { continue };
        if ts.len() != 2 {
            continue;
        }
        let p1 = parse_dist_center(&ts[0], x, y)?;
        let p2 = parse_dist_center(&ts[1], x, y)?;
        let dx = p1.0.checked_sub(&p2.0).ok()?;
        let dy = p1.1.checked_sub(&p2.1).ok()?;
        let dist_sq = dx
            .checked_mul(&dx)
            .ok()?
            .checked_add(&dy.checked_mul(&dy).ok()?)
            .ok()?;
        if dist_sq.is_zero() {
            continue;
        }
        let rhs_sq = Expr::pow(rhs_e.clone(), Expr::int(2));
        if exact_cmp(rhs_e, &Expr::int(0)) == Some(Ordering::Greater)
            && exact_eq(&rhs_sq, &rat_expr(&dist_sq))
        {
            return Some((p1, p2));
        }
    }
    None
}

fn parse_dist_center(e: &Expr, x: &SymbolId, y: &SymbolId) -> Option<(Rat, Rat)> {
    let Expr::Func(FuncKind::Sqrt, a) = e else {
        return None;
    };
    if a.len() != 1 {
        return None;
    }
    let mp = MultiPoly::from_expr(&a[0]).ok()??;
    if poly_total_degree(&mp) != 2
        || poly_coeff_1(&mp, x, 2) != Rat::one()
        || poly_coeff_1(&mp, y, 2) != Rat::one()
        || !poly_coeff_2(&mp, x, y).is_zero()
    {
        return None;
    }
    let two = Rat::from_i64(2);
    let cx = poly_coeff_1(&mp, x, 1).neg_val().checked_div(&two).ok()?;
    let cy = poly_coeff_1(&mp, y, 1).neg_val().checked_div(&two).ok()?;
    let c_exp = cx
        .checked_mul(&cx)
        .ok()?
        .checked_add(&cy.checked_mul(&cy).ok()?)
        .ok()?;
    (poly_const(&mp) == c_exp).then_some((cx, cy))
}
