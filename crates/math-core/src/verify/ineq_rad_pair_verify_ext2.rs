//! Independent TCB verification for factorable sqrt-product and
//! two-branch `|...| + sqrt` inequalities.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{Expr, Interval, RelOp, SymbolId};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use super::super::super::exact_eval;
use super::super::super::interval_scan::{cell_samples, sorted_critical};
use super::super::{build_ivs, certified_roots, holds_op, scaled_abs};
use super::{collect_diff_terms, flatten_signed, rad_sign, scaled_var_sqrts};

fn mul_ord(a: Ordering, b: Ordering) -> Ordering {
    match (a, b) {
        (Ordering::Equal, _) | (_, Ordering::Equal) => Ordering::Equal,
        (x, y) if x == y => Ordering::Greater,
        _ => Ordering::Less,
    }
}

struct FactorableProd {
    c0: Rat,
    c1: Rat,
    c2: Rat,
    pa: UniPoly,
    pb: UniPoly,
    rads: Vec<Expr>,
}

fn poly_sq_ratio(pab: &UniPoly, prod: &UniPoly) -> Option<Rat> {
    if prod.is_zero() {
        return None;
    }
    if pab == prod {
        return Some(Rat::one());
    }
    let r = pab
        .leading_coeff()?
        .checked_div(prod.leading_coeff()?)
        .ok()?;
    let k = r
        .is_positive()
        .then(|| r.checked_exact_sqrt().ok().flatten())
        .flatten()?;
    (prod.checked_scale(&r).ok()? == *pab).then_some(k)
}

fn parse_factorable_prod(left: &Expr, right: &Expr, var: &SymbolId) -> Option<FactorableProd> {
    let (mut c3, mut items, mut rads) = (Rat::zero(), Vec::new(), Vec::new());
    for (sc, term) in collect_diff_terms(left, right)? {
        if term.free_symbols().is_empty() {
            c3 = c3
                .checked_add(
                    &sc.checked_mul(&exact_eval::constant_rational(&term)?)
                        .ok()?,
                )
                .ok()?;
        } else if let Some((c, rs)) = scaled_var_sqrts(&term, var)
            && (1..=2).contains(&rs.len())
        {
            let mut p = UniPoly::one();
            for r in rs {
                p = p.checked_mul(&UniPoly::from_expr(&r, var).ok()??).ok()?;
                rads.push(r);
            }
            items.push((sc.checked_mul(&c).ok()?, p));
        } else {
            return None;
        }
    }
    if items.len() != 3 {
        return None;
    }
    for (ab, a, b) in [(0, 1, 2), (1, 0, 2), (2, 0, 1)] {
        let prod = items[a].1.checked_mul(&items[b].1).ok()?;
        if let Some(k) = poly_sq_ratio(&items[ab].1, &prod) {
            let c0 = items[ab].0.checked_mul(&k).ok()?;
            if c0.checked_mul(&c3).ok()? == items[a].0.checked_mul(&items[b].0).ok()? {
                return Some(FactorableProd {
                    c0,
                    c1: items[a].0.clone(),
                    c2: items[b].0.clone(),
                    pa: items[a].1.clone(),
                    pb: items[b].1.clone(),
                    rads,
                });
            }
        }
    }
    None
}

pub(super) fn factorable_prod_intervals(
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
    hints: &[QuadSurd],
) -> Option<(Vec<Expr>, Vec<Interval>)> {
    let m = parse_factorable_prod(left, right, var)?;
    if m.pa.degree().is_some_and(|d| d > 4) || m.pb.degree().is_some_and(|d| d > 4) {
        return None;
    }
    let c0_sq = m.c0.checked_mul(&m.c0).ok()?;
    let mut crit = Vec::new();
    for (p, ck) in [(&m.pa, &m.c2), (&m.pb, &m.c1)] {
        crit.extend(certified_roots(p, hints)?);
        if !ck.is_zero() && m.c0.is_negative() != ck.is_negative() {
            let f = p
                .checked_scale(&c0_sq)
                .ok()?
                .checked_sub(&UniPoly::constant(ck.checked_mul(ck).ok()?))
                .ok()?;
            if f.is_zero() {
                return None;
            }
            crit.extend(certified_roots(&f, hints)?);
        }
    }
    let critical = sorted_critical(crit)?;
    let samples = cell_samples(&critical)?;
    let s_c0 = m.c0.cmp(&Rat::zero());
    let check = |pt: &QuadSurd| -> Option<bool> {
        let (va, vb) = (m.pa.eval_surd(pt).ok()?, m.pb.eval_surd(pt).ok()?);
        if va.sign_real().ok()? == Ordering::Less || vb.sign_real().ok()? == Ordering::Less {
            return Some(false);
        }
        let sa = rad_sign(QuadSurd::from_rat(&m.c2), &m.c0, &va)?;
        let sb = rad_sign(QuadSurd::from_rat(&m.c1), &m.c0, &vb)?;
        Some(holds_op(op, mul_ord(s_c0, mul_ord(sa, sb))))
    };
    Some((m.rads, build_ivs(&critical, &samples, check)?))
}

enum BranchCond {
    SqrtAffine(Rat, Rat),
    Poly(UniPoly),
}

struct TwoBranchSqrt {
    u_poly: UniPoly,
    rads: Vec<Expr>,
    extra: Option<UniPoly>,
    a_pos: Rat,
    q_pos: UniPoly,
    a_neg: Rat,
    q_neg: UniPoly,
    cond: BranchCond,
}

fn parse_inner_sqrt_affine(expr: &Expr, var: &SymbolId) -> Option<(Rat, Expr, UniPoly, Rat)> {
    let mut terms = Vec::new();
    flatten_signed(expr, &Rat::one(), 0, &mut terms)?;
    let (mut sq, mut c) = (None, Rat::zero());
    for (sc, term) in terms {
        if let Some((k, mut rs)) = scaled_var_sqrts(&term, var)
            && rs.len() == 1
            && sq.is_none()
        {
            let rad = rs.remove(0);
            let u = UniPoly::from_expr(&rad, var).ok()??;
            if u.degree().is_none_or(|d| d == 0 || d > 2) {
                return None;
            }
            sq = Some((sc.checked_mul(&k).ok()?, rad, u));
        } else if term.free_symbols().is_empty() {
            c = c
                .checked_add(
                    &sc.checked_mul(&exact_eval::constant_rational(&term)?)
                        .ok()?,
                )
                .ok()?;
        } else {
            return None;
        }
    }
    let (k, u_expr, u_poly) = sq?;
    (!k.is_zero()).then_some((k, u_expr, u_poly, c))
}

fn collect_same_sqrt(
    sqrts: Vec<(Rat, Expr)>,
    var: &SymbolId,
    expected: Option<UniPoly>,
    rads: &mut Vec<Expr>,
) -> Option<(Rat, UniPoly)> {
    let (mut m, mut u_opt) = (Rat::zero(), expected);
    for (mc, rad) in sqrts {
        let up = UniPoly::from_expr(&rad, var).ok()??;
        if u_opt.as_ref().is_some_and(|prev| *prev != up) {
            return None;
        }
        u_opt = Some(up);
        m = m.checked_add(&mc).ok()?;
        rads.push(rad);
    }
    let u_poly = u_opt?;
    u_poly
        .degree()
        .is_some_and(|d| (1..=2).contains(&d))
        .then_some((m, u_poly))
}

fn build_poly_abs_branch(
    b: &Rat,
    inner: &Expr,
    sqrts: Vec<(Rat, Expr)>,
    p_poly: UniPoly,
    var: &SymbolId,
) -> Option<TwoBranchSqrt> {
    let lp = UniPoly::from_expr(inner, var).ok()??;
    if lp.degree().is_none_or(|d| d == 0 || d > 2) || sqrts.is_empty() {
        return None;
    }
    let mut rads = Vec::new();
    let (m, u_poly) = collect_same_sqrt(sqrts, var, None, &mut rads)?;
    let bl = lp.checked_scale(b).ok()?;
    let (q_pos, q_neg) = (p_poly.checked_add(&bl).ok()?, p_poly.checked_sub(&bl).ok()?);
    if m.is_zero() || q_pos.degree().is_some_and(|d| d > 2) || q_neg.degree().is_some_and(|d| d > 2)
    {
        return None;
    }
    Some(TwoBranchSqrt {
        u_poly,
        rads,
        extra: Some(lp.clone()),
        a_pos: m.clone(),
        q_pos,
        a_neg: m,
        q_neg,
        cond: BranchCond::Poly(lp),
    })
}

fn parse_two_branch_sqrt(left: &Expr, right: &Expr, var: &SymbolId) -> Option<TwoBranchSqrt> {
    let (mut abs_p, mut sqrts, mut p_poly) = (None, Vec::new(), UniPoly::zero());
    for (sc, term) in collect_diff_terms(left, right)? {
        if let Some((b0, inner)) = scaled_abs(&term)
            && abs_p.is_none()
        {
            abs_p = Some((sc.checked_mul(&b0).ok()?, inner));
        } else if let Some((m0, mut rs)) = scaled_var_sqrts(&term, var)
            && rs.len() == 1
        {
            sqrts.push((sc.checked_mul(&m0).ok()?, rs.remove(0)));
        } else {
            let tp = UniPoly::from_expr(&term, var).ok()??;
            p_poly = p_poly.checked_add(&tp.checked_scale(&sc).ok()?).ok()?;
        }
    }
    let (b, inner) = abs_p?;
    if b.is_zero() || p_poly.degree().is_some_and(|d| d > 2) {
        return None;
    }
    if let Some((k, u_expr, u_poly, c)) = parse_inner_sqrt_affine(&inner, var) {
        let mut rads = vec![u_expr];
        let (m, u_poly) = collect_same_sqrt(sqrts, var, Some(u_poly), &mut rads)?;
        let (bk, bc) = (b.checked_mul(&k).ok()?, b.checked_mul(&c).ok()?);
        let extra = (!c.is_zero() && k.is_negative() != c.is_negative())
            .then(|| {
                u_poly
                    .checked_scale(&k.checked_mul(&k).ok()?)
                    .ok()?
                    .checked_sub(&UniPoly::constant(c.checked_mul(&c).ok()?))
                    .ok()
            })
            .flatten();
        return Some(TwoBranchSqrt {
            u_poly,
            rads,
            extra,
            a_pos: m.checked_add(&bk).ok()?,
            q_pos: p_poly.checked_add(&UniPoly::constant(bc.clone())).ok()?,
            a_neg: m.checked_sub(&bk).ok()?,
            q_neg: p_poly.checked_sub(&UniPoly::constant(bc)).ok()?,
            cond: BranchCond::SqrtAffine(k, c),
        });
    }
    build_poly_abs_branch(&b, &inner, sqrts, p_poly, var)
}

pub(super) fn two_branch_sqrt_intervals(
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
    hints: &[QuadSurd],
) -> Option<(Vec<Expr>, Vec<Interval>)> {
    let m = parse_two_branch_sqrt(left, right, var)?;
    let mut crit = certified_roots(&m.u_poly, hints)?;
    if let Some(ref ec) = m.extra {
        crit.extend(certified_roots(ec, hints)?);
    }
    for (ab, qb) in [(&m.a_pos, &m.q_pos), (&m.a_neg, &m.q_neg)] {
        let br = m
            .u_poly
            .checked_scale(&ab.checked_mul(ab).ok()?)
            .ok()?
            .checked_sub(&qb.checked_mul(qb).ok()?)
            .ok()?;
        if !br.is_zero() {
            crit.extend(certified_roots(&br, hints)?);
        }
    }
    let critical = sorted_critical(crit)?;
    let samples = cell_samples(&critical)?;
    let check = |pt: &QuadSurd| -> Option<bool> {
        let vu = m.u_poly.eval_surd(pt).ok()?;
        if vu.sign_real().ok()? == Ordering::Less {
            return Some(false);
        }
        let neg = match &m.cond {
            BranchCond::SqrtAffine(k, c) => {
                rad_sign(QuadSurd::from_rat(c), k, &vu)? == Ordering::Less
            }
            BranchCond::Poly(lp) => lp.eval_surd(pt).ok()?.sign_real().ok()? == Ordering::Less,
        };
        let (ab, qb) = if neg {
            (&m.a_neg, &m.q_neg)
        } else {
            (&m.a_pos, &m.q_pos)
        };
        Some(holds_op(op, rad_sign(qb.eval_surd(pt).ok()?, ab, &vu)?))
    };
    Some((m.rads, build_ivs(&critical, &samples, check)?))
}
