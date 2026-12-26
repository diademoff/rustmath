//! Cube-root sum, quadratic radical substitution, and nested conjugate radical sum
//! fallback routes for `rad_eq_v43`.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{Expr, Solution, SymbolId, Unsupported};
use crate::canon::canon;
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use super::super::poly_extract::rat_expr;
use super::super::radical_eq_ext::flatten_mul;
use super::{
    collect_diff_terms, finish_roots, flatten_signed, nth_root_node, poly_surd_roots,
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

pub(super) fn try_cube_root_sum(
    input: &Expr,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Result<Option<Solution>, Unsupported> {
    let Some((u, v, w)) = parse_cube_root_sum(left, right, var) else {
        return Ok(None);
    };
    let sum = u.checked_add(&v)?.checked_add(&w)?;
    let cands = if sum.is_zero() {
        if u.is_zero() || v.is_zero() || w.is_zero() {
            return Ok(None);
        }
        let (Some(a), Some(b), Some(c)) = (
            poly_surd_roots(&u)?,
            poly_surd_roots(&v)?,
            poly_surd_roots(&w)?,
        ) else {
            return Ok(None);
        };
        [a, b, c].concat()
    } else if w.is_zero() {
        let Some(rs) = poly_surd_roots(&sum)? else {
            return Ok(None);
        };
        rs
    } else {
        let cube = sum.checked_mul(&sum)?.checked_mul(&sum)?;
        let prod = u
            .checked_mul(&v)?
            .checked_mul(&w)?
            .checked_scale(&Rat::from_i64(27))?;
        let conseq = cube.checked_sub(&prod)?;
        if conseq.is_zero() || conseq.degree().is_some_and(|d| d > 6) {
            return Ok(None);
        }
        let Some(rs) = poly_surd_roots(&conseq)? else {
            return Ok(None);
        };
        rs
    };
    let (k27, mut kept) = (QuadSurd::from_rat(&Rat::from_i64(27)), Vec::new());
    for pt in cands {
        let (vu, vv, vw) = (u.eval_surd(&pt)?, v.eval_surd(&pt)?, w.eval_surd(&pt)?);
        let lhs = vu.checked_add(&vv)?.checked_add(&vw)?.checked_pow(3)?;
        let rhs = k27.checked_mul(&vu)?.checked_mul(&vv)?.checked_mul(&vw)?;
        if lhs == rhs && ((vu.is_zero() && vv.is_zero() && vw.is_zero()) || !(vu == vv && vv == vw))
        {
            kept.push(pt);
        }
    }
    finish_roots(input, var, kept, 3)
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

pub(super) fn try_quad_rad_subst(
    input: &Expr,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Result<Option<Solution>, Unsupported> {
    let Some((q, alpha, c, gamma)) = parse_quad_rad_subst(left, right, var) else {
        return Ok(None);
    };
    let Some(ts) = poly_surd_roots(&UniPoly::from_coeffs(vec![gamma, c, alpha])?)? else {
        return Ok(None);
    };
    let mut kept = Vec::new();
    for t in ts {
        if t.sign_real()? == Ordering::Less {
            continue;
        }
        let t2 = t.checked_pow(2)?;
        if q.degree() == Some(1) {
            kept.push(
                t2.checked_sub(&QuadSurd::from_rat(&q.coeff(0)))?
                    .checked_div(&QuadSurd::from_rat(&q.coeff(1)))?,
            );
            continue;
        }
        if !t2.b().is_zero() {
            return Ok(None);
        }
        let Some(xs) = poly_surd_roots(&q.checked_sub(&UniPoly::constant(t2.a().clone()))?)? else {
            return Ok(None);
        };
        kept.extend(xs);
    }
    finish_roots(
        input,
        var,
        kept,
        u8::try_from(q.degree().unwrap_or(2)).unwrap_or(2),
    )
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
        .map(|(k, e)| Some(Expr::mul(vec![rat_expr(&k.checked_mul(&inv).ok()?), e])))
        .collect::<Option<_>>()?;
    let d_expr = match d_terms.len() {
        0 => Expr::int(0),
        1 => d_terms.remove(0),
        _ => Expr::add(d_terms),
    };
    let rhs = if d_expr.free_symbols().is_empty() {
        let ds = QuadSurd::try_from_expr(&canon(&d_expr).ok()?).ok()??;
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

fn conj_point_holds(m: &NestedConj, pt: &QuadSurd) -> Result<bool, Unsupported> {
    let (va, vb, vc) = (
        m.pa.eval_surd(pt)?,
        m.pb.eval_surd(pt)?,
        m.pc.eval_surd(pt)?,
    );
    let vd = va
        .checked_pow(2)?
        .checked_sub(&vb.checked_pow(2)?.checked_mul(&vc)?)?;
    if [vc.sign_real()?, va.sign_real()?, vd.sign_real()?].contains(&Ordering::Less) {
        return Ok(false);
    }
    let (d_sign, d2) = match &m.rhs {
        ConjRhs::Surd(ds, r) => (ds.sign_real()?, QuadSurd::from_rat(r)),
        ConjRhs::Poly(dp) => {
            let dv = dp.eval_surd(pt)?;
            (dv.sign_real()?, dv.checked_pow(2)?)
        }
    };
    if m.sign == 1 && d_sign == Ordering::Less {
        return Ok(false);
    }
    if m.sign == -1 {
        let ls = if vb.is_zero() || vc.is_zero() {
            Ordering::Equal
        } else {
            vb.sign_real()?
        };
        if ls != d_sign {
            return Ok(false);
        }
    }
    let rhs_sq = d2.checked_sub(&va.checked_mul(&QuadSurd::from_rat(&Rat::from_i64(2)))?)?;
    if vd.is_zero() {
        return Ok(rhs_sq.is_zero());
    }
    let exp = if m.sign > 0 {
        Ordering::Greater
    } else {
        Ordering::Less
    };
    Ok(rhs_sq.sign_real()? == exp
        && vd.checked_mul(&QuadSurd::from_rat(&Rat::from_i64(4)))? == rhs_sq.checked_pow(2)?)
}

pub(super) fn try_nested_conj_sum(
    input: &Expr,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Result<Option<Solution>, Unsupported> {
    let Some(m) = parse_nested_conj(left, right, var) else {
        return Ok(None);
    };
    let d2 = match &m.rhs {
        ConjRhs::Surd(_, r) => UniPoly::constant(r.clone()),
        ConjRhs::Poly(dp) => dp.checked_mul(dp)?,
    };
    let k4 = Rat::from_i64(4);
    let conseq = d2
        .checked_mul(&d2)?
        .checked_sub(&d2.checked_mul(&m.pa)?.checked_scale(&k4)?)?
        .checked_add(
            &m.pb
                .checked_mul(&m.pb)?
                .checked_mul(&m.pc)?
                .checked_scale(&k4)?,
        )?;
    if conseq.is_zero() || conseq.degree().is_some_and(|d| d > 4) {
        return Ok(None);
    }
    let Some(cands) = poly_surd_roots(&conseq)? else {
        return Ok(None);
    };
    let mut kept = Vec::new();
    for pt in cands {
        if conj_point_holds(&m, &pt)? {
            kept.push(pt);
        }
    }
    finish_roots(
        input,
        var,
        kept,
        u8::try_from(conseq.degree().unwrap_or(2)).unwrap_or(2),
    )
}
