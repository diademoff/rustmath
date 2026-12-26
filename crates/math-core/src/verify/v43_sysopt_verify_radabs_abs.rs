//! Independent TCB verifier for RA5 piecewise-`abs`, `abs`+exp, and `abs`+rad systems.
//! Strict TCB isolation: independent verification primitives only.
#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use crate::ast::{Answer, BaseSet, Bound, Confidence, Expr, FuncKind, Interval, RelOp, SymbolId};
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;

use super::common::{
    VTuple, v_const_eq, v_const_rat, v_diff, v_flatten_items, v_flip_rel, v_intersect_ivs,
    v_intervals_equal, v_poly_c1, v_poly_c2, v_poly_const, v_poly_total_deg, v_quad_roots_rat,
    v_rat_expr, v_solve_quad_ineq, v_tuple_satisfies,
};

/// Verifies RA5a 1-var `abs`+poly/exp systems yielding `IntervalSet` or `NoSolution`.
pub(super) fn check_abs_1var_iv(problem: &Expr, answer: &Answer) -> Option<Confidence> {
    let Expr::System(raw) = problem else {
        return None;
    };
    let items = v_flatten_items(raw);
    let syms: Vec<SymbolId> = problem.free_symbols().into_iter().collect();
    if items.len() < 2 || syms.len() != 1 {
        return None;
    }
    let x = &syms[0];
    let mut cur = vec![Interval::all_reals()];
    let mut has_abs = false;
    for item in &items {
        let ivs = if let Some(iv) = v_abs_seg(item, x) {
            has_abs = true;
            iv
        } else if let Some(iv) = v_abs_self(item, x) {
            has_abs = true;
            iv
        } else if let Some(iv) = v_poly_ineq(item, x) {
            iv
        } else {
            v_exp_ineq(item, x)?
        };
        cur = v_intersect_ivs(&cur, &ivs)?;
    }
    if !has_abs {
        return None;
    }
    let ok = match answer {
        Answer::IntervalSet { intervals, .. } => {
            !cur.is_empty() && v_intervals_equal(intervals, &cur)
        }
        Answer::NoSolution {
            base_set: BaseSet::Real,
        } => cur.is_empty(),
        _ => false,
    };
    ok.then_some(Confidence::Proved)
}

fn v_abs_seg(rel: &Expr, x: &SymbolId) -> Option<Vec<Interval>> {
    let Expr::Rel(RelOp::Eq, l, r) = rel else {
        return None;
    };
    for (se, re) in [(l.as_ref(), r.as_ref()), (r.as_ref(), l.as_ref())] {
        let Expr::Add(ts) = se else { continue };
        if ts.len() != 2 {
            continue;
        }
        let ((a1, b1), (a2, b2)) = (v_abs_lin(&ts[0], x)?, v_abs_lin(&ts[1], x)?);
        if a1.abs() != a2.abs() || a1.is_zero() {
            continue;
        }
        let (r1, r2) = (
            b1.neg_val().checked_div(&a1).ok()?,
            b2.neg_val().checked_div(&a2).ok()?,
        );
        let span = a1
            .abs()
            .checked_mul(&r1.checked_sub(&r2).ok()?.abs())
            .ok()?;
        if v_const_rat(re)? != span {
            continue;
        }
        let (lo, hi) = if r1 <= r2 { (r1, r2) } else { (r2, r1) };
        return Some(vec![
            Interval::new(
                Bound::closed(v_rat_expr(&lo)),
                Bound::closed(v_rat_expr(&hi)),
            )
            .ok()?,
        ]);
    }
    None
}

pub(super) fn v_abs_lin(e: &Expr, x: &SymbolId) -> Option<(Rat, Rat)> {
    let Expr::Func(FuncKind::Abs, a) = e else {
        return None;
    };
    if a.len() != 1 {
        return None;
    }
    let p = UniPoly::from_expr(&a[0], x).ok()??;
    (p.degree() == Some(1)).then(|| (p.coeff(1), p.coeff(0)))
}

fn v_abs_self(rel: &Expr, x: &SymbolId) -> Option<Vec<Interval>> {
    let Expr::Rel(RelOp::Eq, l, r) = rel else {
        return None;
    };
    for (ab, pl) in [(l.as_ref(), r.as_ref()), (r.as_ref(), l.as_ref())] {
        let Expr::Func(FuncKind::Abs, a) = ab else {
            continue;
        };
        if a.len() != 1 || &a[0] != pl {
            continue;
        }
        if let Ok(Some(p)) = UniPoly::from_expr(pl, x) {
            return v_solve_quad_ineq(&p, RelOp::Ge);
        }
        let Expr::Add(ts) = pl else { continue };
        let (mut rad, mut c) = (None, Rat::zero());
        let mut ok = true;
        for t in ts {
            if let Some(rv) = v_const_rat(t) {
                c = c.checked_add(&rv).ok()?;
            } else if rad.is_none()
                && let Expr::Func(FuncKind::Sqrt, sa) = t
                && sa.len() == 1
            {
                rad = UniPoly::from_expr(&sa[0], x).ok()?;
            } else {
                ok = false;
                break;
            }
        }
        if !ok {
            continue;
        }
        let rad_p = rad?;
        let dom = v_solve_quad_ineq(&rad_p, RelOp::Ge)?;
        let c_neg = c.neg_val();
        if !c_neg.is_positive() {
            return Some(dom);
        }
        let sq = v_solve_quad_ineq(
            &rad_p
                .checked_sub(&UniPoly::constant(c_neg.checked_mul(&c_neg).ok()?))
                .ok()?,
            RelOp::Ge,
        )?;
        return v_intersect_ivs(&dom, &sq);
    }
    None
}

fn v_poly_ineq(rel: &Expr, x: &SymbolId) -> Option<Vec<Interval>> {
    let Expr::Rel(op, l, r) = rel else {
        return None;
    };
    if matches!(op, RelOp::Eq | RelOp::Neq) {
        return None;
    }
    v_solve_quad_ineq(&UniPoly::from_expr(&v_diff(l, r), x).ok()??, *op)
}

fn v_exp_ineq(rel: &Expr, x: &SymbolId) -> Option<Vec<Interval>> {
    let Expr::Rel(op, l, r) = rel else {
        return None;
    };
    if matches!(op, RelOp::Eq | RelOp::Neq) {
        return None;
    }
    for b_i in [2i64, 3, 5, 7, 10] {
        let base = Rat::from_i64(b_i);
        if let (Some(el), Some(er)) = (v_base_pow_poly(l, &base, x), v_base_pow_poly(r, &base, x)) {
            return v_solve_quad_ineq(&el.checked_sub(&er).ok()?, *op);
        }
    }
    None
}

fn v_base_pow_poly(e: &Expr, base: &Rat, x: &SymbolId) -> Option<UniPoly> {
    if e.free_symbols().is_empty() {
        return Some(UniPoly::constant(v_const_log_base(e, base)?));
    }
    match e {
        Expr::Pow(b, ex) if b.free_symbols().is_empty() => UniPoly::from_expr(ex, x)
            .ok()??
            .checked_scale(&v_const_log_base(b, base)?)
            .ok(),
        Expr::Mul(xs) => xs.iter().try_fold(UniPoly::zero(), |acc, it| {
            acc.checked_add(&v_base_pow_poly(it, base, x)?).ok()
        }),
        _ => None,
    }
}

fn v_const_log_base(e: &Expr, base: &Rat) -> Option<Rat> {
    if let Some(r) = v_const_rat(e) {
        if !r.is_positive() {
            return None;
        }
        for k in -12i32..=12 {
            if base.checked_pow(k).ok().as_ref() == Some(&r) {
                return Some(Rat::from_i64(i64::from(k)));
            }
        }
        return None;
    }
    match e {
        Expr::Pow(b, ex) => v_const_log_base(b, base)?
            .checked_mul(&v_const_rat(ex)?)
            .ok(),
        Expr::Func(FuncKind::Sqrt, a) if a.len() == 1 => v_const_log_base(&a[0], base)?
            .checked_div(&Rat::from_i64(2))
            .ok(),
        Expr::Func(FuncKind::Root, a) if a.len() == 2 => {
            let d = v_const_rat(&a[0])?;
            (!d.is_zero()).then(|| v_const_log_base(&a[1], base)?.checked_div(&d).ok())?
        }
        Expr::Mul(xs) => xs.iter().try_fold(Rat::zero(), |acc, x| {
            acc.checked_add(&v_const_log_base(x, base)?).ok()
        }),
        _ => None,
    }
}

pub(super) fn verify_abs_circle(items: &[Expr], syms: &[SymbolId]) -> Option<Vec<VTuple>> {
    if items.len() != 4 {
        return None;
    }
    for &(xi, yi) in &[(0usize, 1usize), (1, 0)] {
        let (x, y) = (&syms[xi], &syms[yi]);
        let (mut xn, mut yp, mut r2, mut ck) = (false, false, None, None);
        for it in items {
            if v_var_cmp_z(it, x, RelOp::Lt) {
                xn = true;
            } else if v_var_cmp_z(it, y, RelOp::Gt) {
                yp = true;
            } else if let Some(rr) = v_circle_orig(it, x, y) {
                r2 = Some(rr);
            } else if let Some(pair) = v_abs_sum_self(it, x, y) {
                ck = Some(pair);
            }
        }
        let (Some(rr), Some((c, k))) = (r2, ck) else {
            continue;
        };
        if !(xn && yp && c.is_positive() && k.is_positive()) {
            continue;
        }
        if rr
            .checked_add(&c.checked_mul(&Rat::from_i64(2)).ok()?)
            .ok()?
            != k.checked_mul(&k).ok()?
        {
            continue;
        }
        let mut out = Vec::new();
        for xv in v_quad_roots_rat(&Rat::one(), &k, &c)? {
            let env = BTreeMap::from([
                (x.clone(), xv.clone()),
                (y.clone(), Expr::add(vec![xv, v_rat_expr(&k)])),
            ]);
            if v_tuple_satisfies(items, &env) {
                v_push_t(&mut out, env);
            }
        }
        return Some(out);
    }
    None
}

fn v_var_cmp_z(rel: &Expr, v: &SymbolId, want: RelOp) -> bool {
    let Expr::Rel(op, l, r) = rel else {
        return false;
    };
    let iv = |e: &Expr| matches!(e, Expr::Symbol(s) if s == v);
    let iz = |e: &Expr| v_const_rat(e).is_some_and(|c| c.is_zero());
    (*op == want && iv(l) && iz(r)) || (v_flip_rel(*op) == want && iz(l) && iv(r))
}

fn v_circle_orig(rel: &Expr, x: &SymbolId, y: &SymbolId) -> Option<Rat> {
    let Expr::Rel(RelOp::Eq, l, r) = rel else {
        return None;
    };
    let mp = MultiPoly::from_expr(&v_diff(l, r)).ok()??;
    if v_poly_total_deg(&mp) != 2
        || !v_poly_c2(&mp, x, y).is_zero()
        || !v_poly_c1(&mp, x, 1).is_zero()
        || !v_poly_c1(&mp, y, 1).is_zero()
    {
        return None;
    }
    let a = v_poly_c1(&mp, x, 2);
    if a.is_zero() || a != v_poly_c1(&mp, y, 2) {
        return None;
    }
    let r2 = v_poly_const(&mp).neg_val().checked_div(&a).ok()?;
    r2.is_positive().then_some(r2)
}

fn v_abs_sum_self(rel: &Expr, x: &SymbolId, y: &SymbolId) -> Option<(Rat, Rat)> {
    let Expr::Rel(RelOp::Eq, l, r) = rel else {
        return None;
    };
    for (se, re) in [(l.as_ref(), r.as_ref()), (r.as_ref(), l.as_ref())] {
        let Expr::Add(ts) = se else { continue };
        if ts.len() != 2 {
            continue;
        }
        let (Expr::Func(FuncKind::Abs, a1), Expr::Func(FuncKind::Abs, a2)) = (&ts[0], &ts[1])
        else {
            continue;
        };
        if a1.len() != 1 || a2.len() != 1 {
            continue;
        }
        let cl = Expr::mul(vec![
            Expr::Symbol(x.clone()),
            v_diff(&Expr::add(vec![a1[0].clone(), a2[0].clone()]), re),
        ]);
        if !MultiPoly::from_expr(&cl)
            .ok()
            .flatten()
            .is_some_and(|p| p.is_zero())
        {
            continue;
        }
        for (pa, pb) in [(&a1[0], &a2[0]), (&a2[0], &a1[0])] {
            let ma = MultiPoly::from_expr(&Expr::mul(vec![Expr::Symbol(x.clone()), pa.clone()]))
                .ok()??;
            let mb = MultiPoly::from_expr(pb).ok()??;
            if v_poly_c2(&ma, x, y) == Rat::one()
                && ma.terms().len() == 2
                && v_poly_c1(&mb, x, 1) == Rat::one()
                && v_poly_c1(&mb, y, 1) == Rat::from_i64(-1)
                && v_poly_total_deg(&mb) == 1
            {
                return Some((v_poly_const(&ma), v_poly_const(&mb)));
            }
        }
    }
    None
}

fn v_push_t(out: &mut Vec<VTuple>, env: VTuple) {
    if !out.iter().any(|p| {
        p.len() == env.len()
            && p.iter()
                .all(|(k, v)| env.get(k).is_some_and(|w| v_const_eq(v, w)))
    }) {
        out.push(env);
    }
}
