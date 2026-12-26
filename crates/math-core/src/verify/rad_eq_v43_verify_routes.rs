//! Cube-root sum, quadratic radical substitution, and nested conjugate radical sum
//! TCB verification routes for `rad_eq_v43_verify`.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{Expr, SymbolId};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use super::super::exact_eval;
use super::{
    certified_roots, collect_diff_terms, flatten_mul, flatten_signed, nth_root_node,
    scaled_var_root,
};

fn parse_cube_root_sum(
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Option<(UniPoly, UniPoly, UniPoly)> {
    let (mut cbrts, mut rem) = (Vec::new(), UniPoly::zero());
    for (sc, term) in collect_diff_terms(left, right)? {
        if let Some((k, rad)) = scaled_var_root(&term, var, 3) {
            let p = UniPoly::from_expr(&rad, var).ok()??;
            cbrts.push(
                p.checked_scale(&sc.checked_mul(&k).ok()?.checked_pow(3).ok()?)
                    .ok()?,
            );
        } else {
            let p = UniPoly::from_expr(&term, var).ok()??;
            rem = rem.checked_add(&p.checked_scale(&sc).ok()?).ok()?;
        }
    }
    let (u, v, w) = match cbrts.len() {
        3 if rem.is_zero() => (cbrts.remove(0), cbrts.remove(0), cbrts.remove(0)),
        2 if rem.degree().is_none_or(|d| d == 0) => (
            cbrts.remove(0),
            cbrts.remove(0),
            UniPoly::constant(rem.coeff(0).checked_pow(3).ok()?),
        ),
        _ => return None,
    };
    [u.degree(), v.degree(), w.degree()]
        .into_iter()
        .all(|d| d.is_none_or(|n| n <= 2))
        .then_some((u, v, w))
}

fn cube_root_candidates(
    u: &UniPoly,
    v: &UniPoly,
    w: &UniPoly,
    hints: &[QuadSurd],
) -> Option<Vec<QuadSurd>> {
    let sum = u.checked_add(v).ok()?.checked_add(w).ok()?;
    if sum.is_zero() {
        if u.is_zero() || v.is_zero() || w.is_zero() {
            return None;
        }
        return Some(
            [
                certified_roots(u, hints)?,
                certified_roots(v, hints)?,
                certified_roots(w, hints)?,
            ]
            .concat(),
        );
    }
    if w.is_zero() {
        return certified_roots(&sum, hints);
    }
    let cube = sum.checked_mul(&sum).ok()?.checked_mul(&sum).ok()?;
    let prod = u
        .checked_mul(v)
        .ok()?
        .checked_mul(w)
        .ok()?
        .checked_scale(&Rat::from_i64(27))
        .ok()?;
    let conseq = cube.checked_sub(&prod).ok()?;
    if conseq.is_zero() || conseq.degree().is_some_and(|d| d > 6) {
        return None;
    }
    certified_roots(&conseq, hints)
}

pub(super) fn expected_cube_root_sum(
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
    hints: &[QuadSurd],
) -> Option<Vec<QuadSurd>> {
    let (u, v, w) = parse_cube_root_sum(left, right, var)?;
    let cands = cube_root_candidates(&u, &v, &w, hints)?;
    let (k27, mut kept) = (QuadSurd::from_rat(&Rat::from_i64(27)), Vec::new());
    for pt in cands {
        let (vu, vv, vw) = (
            u.eval_surd(&pt).ok()?,
            v.eval_surd(&pt).ok()?,
            w.eval_surd(&pt).ok()?,
        );
        let lhs = vu
            .checked_add(&vv)
            .ok()?
            .checked_add(&vw)
            .ok()?
            .checked_pow(3)
            .ok()?;
        let rhs = k27
            .checked_mul(&vu)
            .ok()?
            .checked_mul(&vv)
            .ok()?
            .checked_mul(&vw)
            .ok()?;
        if lhs == rhs && ((vu.is_zero() && vv.is_zero() && vw.is_zero()) || !(vu == vv && vv == vw))
        {
            kept.push(pt);
        }
    }
    Some(kept)
}

fn parse_quad_rad_subst(
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Option<(UniPoly, Rat, Rat, Rat)> {
    let (mut sq, mut p_poly) = (None::<(Rat, UniPoly)>, UniPoly::zero());
    for (sc, term) in collect_diff_terms(left, right)? {
        if let Some((c0, rad)) = scaled_var_root(&term, var, 2) {
            let (qp, c) = (
                UniPoly::from_expr(&rad, var).ok()??,
                sc.checked_mul(&c0).ok()?,
            );
            match &mut sq {
                None => sq = Some((c, qp)),
                Some((cc, prev)) if *prev == qp => *cc = cc.checked_add(&c).ok()?,
                Some(_) => return None,
            }
        } else {
            let tp = UniPoly::from_expr(&term, var).ok()??;
            p_poly = p_poly.checked_add(&tp.checked_scale(&sc).ok()?).ok()?;
        }
    }
    let (c, q) = sq?;
    let deg = q.degree()?;
    if c.is_zero() || !(1..=4).contains(&deg) || p_poly.degree() != Some(deg) {
        return None;
    }
    let alpha = p_poly
        .leading_coeff()?
        .checked_div(q.leading_coeff()?)
        .ok()?;
    let rem = p_poly.checked_sub(&q.checked_scale(&alpha).ok()?).ok()?;
    rem.degree()
        .is_none_or(|d| d == 0)
        .then(|| (q, alpha, c, rem.coeff(0)))
}

pub(super) fn expected_quad_rad_subst(
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
    hints: &[QuadSurd],
) -> Option<Vec<QuadSurd>> {
    let (q, alpha, c, gamma) = parse_quad_rad_subst(left, right, var)?;
    let deg = q.degree()?;
    let mut kept = Vec::new();
    for t in certified_roots(&UniPoly::from_coeffs(vec![gamma, c, alpha]).ok()?, &[])? {
        if t.sign_real().ok()? == Ordering::Less {
            continue;
        }
        let t2 = t.checked_pow(2).ok()?;
        if deg == 1 {
            kept.push(
                t2.checked_sub(&QuadSurd::from_rat(&q.coeff(0)))
                    .ok()?
                    .checked_div(&QuadSurd::from_rat(&q.coeff(1)))
                    .ok()?,
            );
            continue;
        }
        if !t2.b().is_zero() {
            return None;
        }
        kept.extend(certified_roots(
            &q.checked_sub(&UniPoly::constant(t2.a().clone())).ok()?,
            hints,
        )?);
    }
    Some(kept)
}

enum ConjRhs {
    Surd(QuadSurd, Rat),
    Poly(UniPoly),
}

struct NestedConj {
    pa: UniPoly,
    pb: UniPoly,
    pc: UniPoly,
    sign: i64,
    rhs: ConjRhs,
}

fn contains_sqrt(expr: &Expr) -> bool {
    nth_root_node(expr, 2).is_some() || expr.any_child(contains_sqrt)
}

fn parse_inner_conj(rad: &Expr, var: &SymbolId) -> Option<(UniPoly, UniPoly, UniPoly)> {
    let mut terms = Vec::new();
    flatten_signed(rad, &Rat::one(), 0, &mut terms)?;
    let (mut a_poly, mut bc) = (UniPoly::zero(), None::<(UniPoly, UniPoly)>);
    for (sc, term) in terms {
        let mut factors = Vec::new();
        flatten_mul(&term, &mut factors);
        let (mut bf, mut cp, mut is_rad) = (UniPoly::one(), None, true);
        for f in factors {
            if let Some(r) = nth_root_node(f, 2)
                && cp.is_none()
            {
                let c_p = UniPoly::from_expr(&r, var).ok()??;
                if c_p.is_zero() || (c_p.degree() == Some(0) && !c_p.coeff(0).is_positive()) {
                    return None;
                }
                cp = Some(c_p);
            } else if let Some(fp) = UniPoly::from_expr(f, var).ok()? {
                bf = bf.checked_mul(&fp).ok()?;
            } else {
                is_rad = false;
                break;
            }
        }
        if is_rad && let Some(c_p) = cp {
            let scaled = bf.checked_scale(&sc).ok()?;
            match &mut bc {
                None => bc = Some((scaled, c_p)),
                Some((bp, prev)) if *prev == c_p => *bp = bp.checked_add(&scaled).ok()?,
                Some(_) => return None,
            }
        } else {
            let tp = UniPoly::from_expr(&term, var).ok()??;
            a_poly = a_poly.checked_add(&tp.checked_scale(&sc).ok()?).ok()?;
        }
    }
    let (bp, cp) = bc?;
    (!bp.is_zero()).then_some((a_poly, bp, cp))
}

fn parse_nested_conj(left: &Expr, right: &Expr, var: &SymbolId) -> Option<NestedConj> {
    let (mut outers, mut rest) = (Vec::new(), Vec::new());
    for (sc, term) in collect_diff_terms(left, right)? {
        if let Some((c, rad)) = scaled_var_root(&term, var, 2)
            && contains_sqrt(&rad)
        {
            outers.push((sc.checked_mul(&c).ok()?, rad));
        } else {
            rest.push((sc.neg_val(), term));
        }
    }
    if outers.len() != 2 {
        return None;
    }
    let ((c2, r2), (c1, r1)) = (outers.pop()?, outers.pop()?);
    let sign = if c1 == c2 {
        1
    } else if c1 == c2.neg_val() {
        -1
    } else {
        return None;
    };
    let ((pa, pb, pc), (pa2, pb2, pc2)) =
        (parse_inner_conj(&r1, var)?, parse_inner_conj(&r2, var)?);
    if pa != pa2 || pc != pc2 || pb != pb2.checked_neg().ok()? {
        return None;
    }
    let inv = Rat::one().checked_div(&c1).ok()?;
    let mut d_terms: Vec<Expr> = rest
        .into_iter()
        .map(|(k, e)| Some(Expr::mul(vec![Expr::Rat(k.checked_mul(&inv).ok()?), e])))
        .collect::<Option<_>>()?;
    let d_expr = match d_terms.len() {
        0 => Expr::int(0),
        1 => d_terms.remove(0),
        _ => Expr::add(d_terms),
    };
    let rhs = if d_expr.free_symbols().is_empty() {
        let ds = exact_eval::constant_expr_value(&d_expr)?;
        if !ds.a().is_zero() && !ds.b().is_zero() {
            return None;
        }
        ConjRhs::Surd(ds.clone(), ds.checked_pow(2).ok()?.a().clone())
    } else {
        let dp = UniPoly::from_expr(&d_expr, var).ok()??;
        dp.degree()
            .is_none_or(|d| d <= 1)
            .then_some(ConjRhs::Poly(dp))?
    };
    Some(NestedConj {
        pa,
        pb,
        pc,
        sign,
        rhs,
    })
}

fn conj_rhs_sign_sq(rhs: &ConjRhs, pt: &QuadSurd) -> Option<(Ordering, QuadSurd)> {
    match rhs {
        ConjRhs::Surd(ds, r) => Some((ds.sign_real().ok()?, QuadSurd::from_rat(r))),
        ConjRhs::Poly(dp) => {
            let dv = dp.eval_surd(pt).ok()?;
            Some((dv.sign_real().ok()?, dv.checked_pow(2).ok()?))
        }
    }
}

fn conj_point_holds(m: &NestedConj, pt: &QuadSurd) -> Option<bool> {
    let (va, vb, vc) = (
        m.pa.eval_surd(pt).ok()?,
        m.pb.eval_surd(pt).ok()?,
        m.pc.eval_surd(pt).ok()?,
    );
    let vd = va
        .checked_pow(2)
        .ok()?
        .checked_sub(&vb.checked_pow(2).ok()?.checked_mul(&vc).ok()?)
        .ok()?;
    if [
        vc.sign_real().ok()?,
        va.sign_real().ok()?,
        vd.sign_real().ok()?,
    ]
    .contains(&Ordering::Less)
    {
        return Some(false);
    }
    let (d_sign, d2) = conj_rhs_sign_sq(&m.rhs, pt)?;
    if m.sign == 1 && d_sign == Ordering::Less {
        return Some(false);
    }
    if m.sign == -1 {
        let ls = if vb.is_zero() || vc.is_zero() {
            Ordering::Equal
        } else {
            vb.sign_real().ok()?
        };
        if ls != d_sign {
            return Some(false);
        }
    }
    let rhs_sq = d2
        .checked_sub(
            &va.checked_mul(&QuadSurd::from_rat(&Rat::from_i64(2)))
                .ok()?,
        )
        .ok()?;
    if vd.is_zero() {
        return Some(rhs_sq.is_zero());
    }
    let exp = if m.sign > 0 {
        Ordering::Greater
    } else {
        Ordering::Less
    };
    Some(
        rhs_sq.sign_real().ok()? == exp
            && vd
                .checked_mul(&QuadSurd::from_rat(&Rat::from_i64(4)))
                .ok()?
                == rhs_sq.checked_pow(2).ok()?,
    )
}

pub(super) fn expected_nested_conj_sum(
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
    hints: &[QuadSurd],
) -> Option<Vec<QuadSurd>> {
    let m = parse_nested_conj(left, right, var)?;
    let d2 = match &m.rhs {
        ConjRhs::Surd(_, r) => UniPoly::constant(r.clone()),
        ConjRhs::Poly(dp) => dp.checked_mul(dp).ok()?,
    };
    let k4 = Rat::from_i64(4);
    let conseq = d2
        .checked_mul(&d2)
        .ok()?
        .checked_sub(&d2.checked_mul(&m.pa).ok()?.checked_scale(&k4).ok()?)
        .ok()?
        .checked_add(
            &m.pb
                .checked_mul(&m.pb)
                .ok()?
                .checked_mul(&m.pc)
                .ok()?
                .checked_scale(&k4)
                .ok()?,
        )
        .ok()?;
    if conseq.is_zero() || conseq.degree().is_some_and(|d| d > 4) {
        return None;
    }
    let mut kept = Vec::new();
    for pt in certified_roots(&conseq, hints)? {
        if conj_point_holds(&m, &pt)? {
            kept.push(pt);
        }
    }
    Some(kept)
}
