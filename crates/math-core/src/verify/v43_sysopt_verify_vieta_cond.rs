//! Independent TCB verifier helpers for V1 Vieta root conditions.
#![forbid(unsafe_code)]

use crate::ast::{Expr, FuncKind, Interval, RelOp, SymbolId};
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;

use super::common::{
    v_const_eq, v_const_rat, v_diff, v_flip_rel, v_intersect_ivs, v_poly_c1, v_poly_c2,
    v_poly_const, v_quad_roots_rat, v_solve_quad_ineq, v_sub_one,
};
use super::vieta_v::parse_vieta_sys_v;

pub(super) fn compute_vieta_ineq_expected(items: &[Expr]) -> Option<(SymbolId, Vec<Interval>)> {
    let (param, pa, pb, pc, conds) = parse_vieta_sys_v(items)?;
    let (x1, x2) = (SymbolId::new("x_1"), SymbolId::new("x_2"));
    let disc = pb
        .checked_mul(&pb)
        .ok()?
        .checked_sub(
            &pa.checked_mul(&pc)
                .ok()?
                .checked_scale(&Rat::from_i64(4))
                .ok()?,
        )
        .ok()?;
    let base = v_intersect_ivs(
        &v_solve_quad_ineq(&pa, RelOp::Neq)?,
        &v_solve_quad_ineq(&disc, RelOp::Ge)?,
    )?;
    let c_ivs = if conds.len() == 1 {
        let Expr::Rel(op, l, r) = conds[0] else {
            return None;
        };
        if matches!(op, RelOp::Eq | RelOp::Neq) {
            return None;
        }
        let (num, den) = sym_to_rat_v(&v_diff(l, r), &pa, &pb, &pc, &x1, &x2)?;
        v_solve_rat_ineq_quad(&num, &den, *op)?
    } else if conds.len() == 2 {
        if let Some((strict, c)) = match_both_abs_lt_v(&conds, &x1, &x2) {
            solve_sym_box_v(&pa, &pb, &pc, &c, strict)?
        } else if let Some((is_gt, strict, c)) = match_both_bound_v(&conds, &x1, &x2) {
            solve_one_sided_v(&pa, &pb, &pc, &c, is_gt, strict)?
        } else {
            return None;
        }
    } else {
        return None;
    };
    Some((param, v_intersect_ivs(&base, &c_ivs)?))
}

pub(super) fn compute_vieta_eq_roots(items: &[Expr]) -> Option<(SymbolId, Vec<Expr>)> {
    let (param, pa, pb, pc, conds) = parse_vieta_sys_v(items)?;
    if conds.len() != 1 {
        return None;
    }
    let Expr::Rel(RelOp::Eq, l, r) = conds[0] else {
        return None;
    };
    let (x1, x2) = (SymbolId::new("x_1"), SymbolId::new("x_2"));
    let disc = pb
        .checked_mul(&pb)
        .ok()?
        .checked_sub(
            &pa.checked_mul(&pc)
                .ok()?
                .checked_scale(&Rat::from_i64(4))
                .ok()?,
        )
        .ok()?;
    if let Some(k) = match_abs_sum_v(l, r, &x1, &x2) {
        let out = compute_abs_sum_roots_v(&param, &pa, &pb, &pc, &disc, &k)?;
        return Some((param, out));
    }
    let (num, _) = sym_to_rat_v(&v_diff(l, r), &pa, &pb, &pc, &x1, &x2)?;
    let rts = quad_poly_roots_v(&num)?;
    let mut out = Vec::new();
    for rt in rts {
        if in_vieta_dom_v(&param, &pa, &disc, &rt) && !out.iter().any(|p| v_const_eq(p, &rt)) {
            out.push(rt);
        }
    }
    Some((param, out))
}

fn in_vieta_dom_v(param: &SymbolId, pa: &UniPoly, disc: &UniPoly, rt: &Expr) -> bool {
    let pa_v = v_sub_one(&pa.to_expr(param), param, rt);
    let d_v = v_sub_one(&disc.to_expr(param), param, rt);
    !v_const_eq(&pa_v, &Expr::int(0))
        && super::common::v_cmp(&d_v, &Expr::int(0)).is_some_and(|o| o != core::cmp::Ordering::Less)
}

fn quad_poly_roots_v(p: &UniPoly) -> Option<Vec<Expr>> {
    if p.degree().is_none_or(|d| d > 2) {
        return None;
    }
    let c2 = if p.degree() == Some(2) {
        p.coeff(2)
    } else {
        Rat::zero()
    };
    v_quad_roots_rat(&c2, &p.coeff(1), &p.coeff(0))
}

fn compute_abs_sum_roots_v(
    param: &SymbolId,
    pa: &UniPoly,
    pb: &UniPoly,
    pc: &UniPoly,
    disc: &UniPoly,
    k: &Rat,
) -> Option<Vec<Expr>> {
    if k.is_negative() {
        return Some(Vec::new());
    }
    let k2 = k.checked_mul(k).ok()?;
    let (a2, b2, ac) = (
        pa.checked_mul(pa).ok()?,
        pb.checked_mul(pb).ok()?,
        pa.checked_mul(pc).ok()?,
    );
    let eq_ge = b2.checked_sub(&a2.checked_scale(&k2).ok()?).ok()?;
    let eq_lt = b2
        .checked_sub(&ac.checked_scale(&Rat::from_i64(4)).ok()?)
        .ok()?
        .checked_sub(&a2.checked_scale(&k2).ok()?)
        .ok()?;
    let mut out = Vec::new();
    for (eq_p, want_ge) in [(&eq_ge, true), (&eq_lt, false)] {
        for rt in quad_poly_roots_v(eq_p)? {
            let ac_v = v_sub_one(&ac.to_expr(param), param, &rt);
            let ok_br = super::common::v_cmp(&ac_v, &Expr::int(0)).is_some_and(|o| {
                if want_ge {
                    o != core::cmp::Ordering::Less
                } else {
                    o == core::cmp::Ordering::Less
                }
            });
            if in_vieta_dom_v(param, pa, disc, &rt)
                && ok_br
                && !out.iter().any(|p| v_const_eq(p, &rt))
            {
                out.push(rt);
            }
        }
    }
    Some(out)
}

fn match_abs_sum_v(l: &Expr, r: &Expr, x1: &SymbolId, x2: &SymbolId) -> Option<Rat> {
    let (se, c) = match (v_const_rat(r), v_const_rat(l)) {
        (Some(v), None) => (l, v),
        (None, Some(v)) => (r, v),
        _ => return None,
    };
    let Expr::Add(xs) = se else { return None };
    let [a, b] = xs.as_slice() else { return None };
    let is_abs = |e: &Expr, s: &SymbolId| matches!(e, Expr::Func(FuncKind::Abs, args) if args.len() == 1 && args[0] == Expr::Symbol(s.clone()));
    ((is_abs(a, x1) && is_abs(b, x2)) || (is_abs(a, x2) && is_abs(b, x1))).then_some(c)
}

fn sym_to_rat_v(
    expr: &Expr,
    pa: &UniPoly,
    pb: &UniPoly,
    pc: &UniPoly,
    x1: &SymbolId,
    x2: &SymbolId,
) -> Option<(UniPoly, UniPoly)> {
    let mp = MultiPoly::from_expr(expr).ok()??;
    let c0 = v_poly_const(&mp);
    let nc = mp.checked_sub(&MultiPoly::constant(c0.clone())).ok()?;
    if let Some(res) = sym_power_sum_v(&nc, &c0, pa, pb, pc, x1, x2) {
        return Some(res);
    }
    let s1 = MultiPoly::var(x1.clone())
        .checked_add(&MultiPoly::var(x2.clone()))
        .ok()?;
    let p1 = MultiPoly::var(x1.clone())
        .checked_mul(&MultiPoly::var(x2.clone()))
        .ok()?;
    let (cp, cs1, cs2) = (
        v_poly_c2(&mp, x1, x2),
        v_poly_c1(&mp, x1, 1),
        v_poly_c1(&mp, x2, 1),
    );
    if cs1 == cs2 {
        let reb = MultiPoly::constant(c0.clone())
            .checked_add(&s1.checked_scale(&cs1).ok()?)
            .ok()?
            .checked_add(&p1.checked_scale(&cp).ok()?)
            .ok()?;
        if reb == mp {
            let num = pa
                .checked_scale(&c0)
                .ok()?
                .checked_sub(&pb.checked_scale(&cs1).ok()?)
                .ok()?
                .checked_add(&pc.checked_scale(&cp).ok()?)
                .ok()?;
            return Some((num, pa.clone()));
        }
    }
    None
}

fn sym_power_sum_v(
    nc: &MultiPoly,
    c0: &Rat,
    pa: &UniPoly,
    pb: &UniPoly,
    pc: &UniPoly,
    x1: &SymbolId,
    x2: &SymbolId,
) -> Option<(UniPoly, UniPoly)> {
    if *nc == v_mp_pow_sum(x1, x2, 2)? {
        let a2 = pa.checked_mul(pa).ok()?;
        let ac2 = pa
            .checked_mul(pc)
            .ok()?
            .checked_scale(&Rat::from_i64(2))
            .ok()?;
        let num = pb
            .checked_mul(pb)
            .ok()?
            .checked_sub(&ac2)
            .ok()?
            .checked_add(&a2.checked_scale(c0).ok()?)
            .ok()?;
        return Some((num, a2));
    }
    if *nc == v_mp_pow_sum(x1, x2, 3)? {
        let a3 = pa.checked_mul(pa).ok()?.checked_mul(pa).ok()?;
        let b3 = pb.checked_mul(pb).ok()?.checked_mul(pb).ok()?;
        let abc3 = pa
            .checked_mul(pb)
            .ok()?
            .checked_mul(pc)
            .ok()?
            .checked_scale(&Rat::from_i64(3))
            .ok()?;
        let num = b3
            .checked_neg()
            .ok()?
            .checked_add(&abc3)
            .ok()?
            .checked_add(&a3.checked_scale(c0).ok()?)
            .ok()?;
        return Some((num, a3));
    }
    None
}

fn v_mp_pow_sum(x1: &SymbolId, x2: &SymbolId, p: u32) -> Option<MultiPoly> {
    MultiPoly::var(x1.clone())
        .checked_pow(p)
        .ok()?
        .checked_add(&MultiPoly::var(x2.clone()).checked_pow(p).ok()?)
        .ok()
}

fn match_both_abs_lt_v(conds: &[&Expr], x1: &SymbolId, x2: &SymbolId) -> Option<(bool, Rat)> {
    let p = |e: &Expr| -> Option<(SymbolId, bool, Rat)> {
        let Expr::Rel(op, l, r) = e else { return None };
        let (eff, ae, c) = match (l.as_ref(), r.as_ref()) {
            (Expr::Func(FuncKind::Abs, a), rhs) if a.len() == 1 => (*op, &a[0], v_const_rat(rhs)?),
            (lhs, Expr::Func(FuncKind::Abs, a)) if a.len() == 1 => {
                (v_flip_rel(*op), &a[0], v_const_rat(lhs)?)
            }
            _ => return None,
        };
        let Expr::Symbol(s) = ae else { return None };
        matches!(eff, RelOp::Lt | RelOp::Le).then_some((s.clone(), eff == RelOp::Lt, c))
    };
    let ((s1, st1, c1), (s2, st2, c2)) = (p(conds[0])?, p(conds[1])?);
    let pair = (s1 == *x1 && s2 == *x2) || (s1 == *x2 && s2 == *x1);
    (pair && st1 == st2 && c1 == c2 && c1.is_positive()).then_some((st1, c1))
}

fn match_both_bound_v(conds: &[&Expr], x1: &SymbolId, x2: &SymbolId) -> Option<(bool, bool, Rat)> {
    let p = |e: &Expr| -> Option<(SymbolId, bool, bool, Rat)> {
        let Expr::Rel(op, l, r) = e else { return None };
        let (s, eff, c) = match (l.as_ref(), r.as_ref()) {
            (Expr::Symbol(s), rhs) => (s, *op, v_const_rat(rhs)?),
            (lhs, Expr::Symbol(s)) => (s, v_flip_rel(*op), v_const_rat(lhs)?),
            _ => return None,
        };
        match eff {
            RelOp::Gt => Some((s.clone(), true, true, c)),
            RelOp::Ge => Some((s.clone(), true, false, c)),
            RelOp::Lt => Some((s.clone(), false, true, c)),
            RelOp::Le => Some((s.clone(), false, false, c)),
            _ => None,
        }
    };
    let ((s1, g1, st1, c1), (s2, g2, st2, c2)) = (p(conds[0])?, p(conds[1])?);
    let pair = (s1 == *x1 && s2 == *x2) || (s1 == *x2 && s2 == *x1);
    (pair && g1 == g2 && st1 == st2 && c1 == c2).then_some((g1, st1, c1))
}

fn eval_q_v(pa: &UniPoly, pb: &UniPoly, pc: &UniPoly, c: &Rat) -> Option<UniPoly> {
    pa.checked_scale(&c.checked_mul(c).ok()?)
        .ok()?
        .checked_add(&pb.checked_scale(c).ok()?)
        .ok()?
        .checked_add(pc)
        .ok()
}

fn solve_sym_box_v(
    pa: &UniPoly,
    pb: &UniPoly,
    pc: &UniPoly,
    c: &Rat,
    strict: bool,
) -> Option<Vec<Interval>> {
    let op = if strict { RelOp::Gt } else { RelOp::Ge };
    let af_p = pa.checked_mul(&eval_q_v(pa, pb, pc, c)?).ok()?;
    let af_n = pa.checked_mul(&eval_q_v(pa, pb, pc, &c.neg_val())?).ok()?;
    let tc = c.checked_mul(&Rat::from_i64(2)).ok()?;
    let v1 = pa
        .checked_scale(&tc)
        .ok()?
        .checked_add(pb)
        .ok()?
        .checked_mul(pa)
        .ok()?;
    let v2 = pa
        .checked_scale(&tc)
        .ok()?
        .checked_sub(pb)
        .ok()?
        .checked_mul(pa)
        .ok()?;
    let a = v_intersect_ivs(
        &v_solve_quad_ineq(&af_p, op)?,
        &v_solve_quad_ineq(&af_n, op)?,
    )?;
    let b = v_intersect_ivs(&v_solve_quad_ineq(&v1, op)?, &v_solve_quad_ineq(&v2, op)?)?;
    v_intersect_ivs(&a, &b)
}

fn solve_one_sided_v(
    pa: &UniPoly,
    pb: &UniPoly,
    pc: &UniPoly,
    c: &Rat,
    is_gt: bool,
    strict: bool,
) -> Option<Vec<Interval>> {
    let op = if strict { RelOp::Gt } else { RelOp::Ge };
    let af = pa.checked_mul(&eval_q_v(pa, pb, pc, c)?).ok()?;
    let tc = c.checked_mul(&Rat::from_i64(2)).ok()?;
    let vn = if is_gt {
        pb.checked_neg()
            .ok()?
            .checked_sub(&pa.checked_scale(&tc).ok()?)
            .ok()?
    } else {
        pa.checked_scale(&tc).ok()?.checked_add(pb).ok()?
    };
    v_intersect_ivs(
        &v_solve_quad_ineq(&af, op)?,
        &v_solve_quad_ineq(&vn.checked_mul(pa).ok()?, op)?,
    )
}

fn v_solve_rat_ineq_quad(num: &UniPoly, den: &UniPoly, op: RelOp) -> Option<Vec<Interval>> {
    let d_pos = v_solve_quad_ineq(den, RelOp::Gt)?;
    let d_neg = v_solve_quad_ineq(den, RelOp::Lt)?;
    let n_same = v_solve_quad_ineq(num, op)?;
    let n_flip = v_solve_quad_ineq(num, v_flip_rel(op))?;
    let mut out = v_intersect_ivs(&n_same, &d_pos)?;
    out.extend(v_intersect_ivs(&n_flip, &d_neg)?);
    super::common::v_union_ivs(out)
}
