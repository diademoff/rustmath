//! Independent TCB verifier for S5 `eval_where` (AP, quad range, 2D vector intersection).
#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use crate::ast::{Bound, Expr, Interval, RelOp, SymbolId};
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;

use super::common::{
    v_const_eq, v_const_rat, v_diff, v_flatten_items, v_flip_rel, v_func_args, v_intervals_equal,
    v_poly_c1, v_poly_const, v_poly_total_deg, v_rat_expr, v_sub_one,
};
use super::setops_v::v_rat_tuple;

pub(super) fn verify_eval_where_ap(problem: &Expr, claimed: &Expr) -> bool {
    let Some([target, cond]) = v_func_args(problem, "eval_where", 2) else {
        return false;
    };
    let Expr::System(raw) = cond else {
        return false;
    };
    let items = v_flatten_items(raw);
    if items.len() != 2 {
        return false;
    }
    let (mut base, mut eq) = (None, None);
    for it in &items {
        if let Some(b) = v_ap_rec(it) {
            base = Some(b);
        } else if let Expr::Rel(RelOp::Eq, l, r) = it {
            eq = Some((l.as_ref(), r.as_ref()));
        }
    }
    let (Some(b), Some((el, er))) = (base, eq) else {
        return false;
    };
    let Some((s0, s1, rhs)) = (if let Some(c) = v_const_rat(er) {
        v_ap_vec(el, &b).map(|(x, y)| (x, y, c))
    } else if let Some(c) = v_const_rat(el) {
        v_ap_vec(er, &b).map(|(x, y)| (x, y, c))
    } else {
        None
    }) else {
        return false;
    };
    let Some((t0, t1)) = v_ap_vec(target, &b) else {
        return false;
    };
    let Ok(lam) = (if !s0.is_zero() {
        t0.checked_div(&s0)
    } else if !s1.is_zero() {
        t1.checked_div(&s1)
    } else {
        return false;
    }) else {
        return false;
    };
    s0.checked_mul(&lam).ok() == Some(t0)
        && s1.checked_mul(&lam).ok() == Some(t1)
        && rhs
            .checked_mul(&lam)
            .ok()
            .is_some_and(|v| v_const_eq(claimed, &v_rat_expr(&v)))
}

fn v_ap_rec(rel: &Expr) -> Option<String> {
    let Expr::Rel(RelOp::Eq, l, r) = rel else {
        return None;
    };
    if !matches!(r.as_ref(), Expr::Symbol(_)) {
        return None;
    }
    let Expr::Add(ts) = l.as_ref() else {
        return None;
    };
    if ts.len() != 2 {
        return None;
    }
    for (i, j) in [(0, 1), (1, 0)] {
        if let Some([tup]) = v_func_args(&ts[i], "seq_at", 1)
            && let Some([Expr::Symbol(base), _]) = v_func_args(tup, "tuple_expr", 2)
            && let Expr::Mul(ms) = &ts[j]
            && ms.len() == 2
            && v_const_rat(&ms[0]) == Some(Rat::from_i64(-1))
            && let Expr::Symbol(ak) = &ms[1]
            && ak.as_str().starts_with(&format!("{}_", base.as_str()))
        {
            return Some(base.as_str().to_string());
        }
    }
    None
}

fn v_ap_vec(e: &Expr, base: &str) -> Option<(Rat, Rat)> {
    let mp = MultiPoly::from_expr(e).ok()??;
    if v_poly_total_deg(&mp) != 1 || !v_poly_const(&mp).is_zero() {
        return None;
    }
    let pre = format!("{base}_");
    let (mut c0, mut c1) = (Rat::zero(), Rat::zero());
    for (m, coeff) in mp.terms() {
        let (s, _) = m.iter().next()?;
        let idx: i64 = s.as_str().strip_prefix(&pre)?.parse().ok()?;
        if idx < 1 {
            return None;
        }
        c0 = c0.checked_add(coeff).ok()?;
        c1 = c1
            .checked_add(&coeff.checked_mul(&Rat::from_i64(idx - 1)).ok()?)
            .ok()?;
    }
    Some((c0, c1))
}

pub(super) fn verify_eval_where_quad_range(problem: &Expr, claimed: &[Interval]) -> bool {
    v_quad_range_iv(problem).is_some_and(|iv| v_intervals_equal(claimed, &[iv]))
}

fn v_quad_range_iv(problem: &Expr) -> Option<Interval> {
    let [target, cond] = v_func_args(problem, "eval_where", 2)? else {
        return None;
    };
    let syms: Vec<SymbolId> = target.free_symbols().into_iter().collect();
    if syms.len() != 1 {
        return None;
    }
    let x = &syms[0];
    let p = UniPoly::from_expr(target, x).ok()??;
    if p.degree() != Some(2) {
        return None;
    }
    let (lv, hv) = v_parse_closed_box(cond, x)?;
    let mut vals = vec![p.eval_rat(&lv).ok()?, p.eval_rat(&hv).ok()?];
    let xv = p
        .coeff(1)
        .neg_val()
        .checked_div(&p.coeff(2).checked_mul(&Rat::from_i64(2)).ok()?)
        .ok()?;
    if xv >= lv && xv <= hv {
        vals.push(p.eval_rat(&xv).ok()?);
    }
    Interval::new(
        Bound::closed(v_rat_expr(vals.iter().min()?)),
        Bound::closed(v_rat_expr(vals.iter().max()?)),
    )
    .ok()
}

fn v_parse_closed_box(cond: &Expr, x: &SymbolId) -> Option<(Rat, Rat)> {
    let Expr::System(raw) = cond else { return None };
    let items = v_flatten_items(raw);
    if items.len() != 2 {
        return None;
    }
    let (mut lo, mut hi) = (None, None);
    for it in &items {
        let Expr::Rel(op, l, r) = it else { return None };
        let lp = UniPoly::from_expr(&v_diff(l, r), x).ok()??;
        if lp.degree() != Some(1) {
            return None;
        }
        let eff = if lp.coeff(1).is_negative() {
            v_flip_rel(*op)
        } else {
            *op
        };
        let rt = lp.coeff(0).neg_val().checked_div(&lp.coeff(1)).ok()?;
        match eff {
            RelOp::Ge => lo = Some(rt),
            RelOp::Le => hi = Some(rt),
            _ => return None,
        }
    }
    let (a, b) = (lo?, hi?);
    (a <= b).then_some((a, b))
}

pub(super) fn verify_eval_where_vec_inter(problem: &Expr, claimed: &Expr) -> bool {
    v_eval_vec_inter(problem)
        .is_some_and(|ev| ev.free_symbols().is_empty() && v_const_eq(claimed, &ev))
}

fn v_eval_vec_inter(problem: &Expr) -> Option<Expr> {
    let [target, cond] = v_func_args(problem, "eval_where", 2)? else {
        return None;
    };
    let Expr::System(raw) = cond else { return None };
    let items = v_flatten_items(raw);
    let (pts, vl, vr) = v_split_vec_inter(&items)?;
    let ((lx, ly), (rx, ry)) = (v_vec2(vl, &pts)?, v_vec2(vr, &pts)?);
    let (dx, dy) = (
        MultiPoly::from_expr(&v_diff(&lx, &rx)).ok()??,
        MultiPoly::from_expr(&v_diff(&ly, &ry)).ok()??,
    );
    if v_poly_total_deg(&dx) != 1 || v_poly_total_deg(&dy) != 1 {
        return None;
    }
    let vars: Vec<SymbolId> = Expr::add(vec![dx.to_expr(), dy.to_expr()])
        .free_symbols()
        .into_iter()
        .collect();
    if vars.len() != 2 {
        return None;
    }
    let (uv, vv) = v_solve_2x2_lin(&dx, &dy, &vars[0], &vars[1])?;
    Some(v_sub_one(
        &v_sub_one(target, &vars[0], &v_rat_expr(&uv)),
        &vars[1],
        &v_rat_expr(&vv),
    ))
}

type VVecInterSplit<'a> = (BTreeMap<SymbolId, (Rat, Rat)>, &'a Expr, &'a Expr);

fn v_split_vec_inter(items: &[Expr]) -> Option<VVecInterSplit<'_>> {
    let (mut pts, mut veq) = (BTreeMap::new(), None);
    for it in items {
        let Expr::Rel(RelOp::Eq, l, r) = it else {
            return None;
        };
        if let Expr::Symbol(s) = l.as_ref()
            && let Some(v) = v_rat_tuple(r)
            && v.len() == 2
        {
            pts.insert(s.clone(), (v[0].clone(), v[1].clone()));
        } else if let Expr::Symbol(s) = r.as_ref()
            && let Some(v) = v_rat_tuple(l)
            && v.len() == 2
        {
            pts.insert(s.clone(), (v[0].clone(), v[1].clone()));
        } else if !matches!(l.as_ref(), Expr::Symbol(_)) && !matches!(r.as_ref(), Expr::Symbol(_)) {
            veq = Some((l.as_ref(), r.as_ref()));
        }
    }
    let (vl, vr) = veq?;
    Some((pts, vl, vr))
}

fn v_solve_2x2_lin(
    dx: &MultiPoly,
    dy: &MultiPoly,
    u: &SymbolId,
    v: &SymbolId,
) -> Option<(Rat, Rat)> {
    let (a1, b1, c1) = (v_poly_c1(dx, u, 1), v_poly_c1(dx, v, 1), v_poly_const(dx));
    let (a2, b2, c2) = (v_poly_c1(dy, u, 1), v_poly_c1(dy, v, 1), v_poly_const(dy));
    let det = a1
        .checked_mul(&b2)
        .ok()?
        .checked_sub(&a2.checked_mul(&b1).ok()?)
        .ok()?;
    if det.is_zero() {
        return None;
    }
    let uv = b1
        .checked_mul(&c2)
        .ok()?
        .checked_sub(&b2.checked_mul(&c1).ok()?)
        .ok()?
        .checked_div(&det)
        .ok()?;
    let vv = c1
        .checked_mul(&a2)
        .ok()?
        .checked_sub(&c2.checked_mul(&a1).ok()?)
        .ok()?
        .checked_div(&det)
        .ok()?;
    Some((uv, vv))
}

fn v_vec2(e: &Expr, pts: &BTreeMap<SymbolId, (Rat, Rat)>) -> Option<(Expr, Expr)> {
    match e {
        Expr::Symbol(s) => pts.get(s).map(|(x, y)| (v_rat_expr(x), v_rat_expr(y))),
        Expr::Add(xs) => {
            let (mut gx, mut gy) = (Vec::new(), Vec::new());
            for it in xs {
                let (x, y) = v_vec2(it, pts)?;
                gx.push(x);
                gy.push(y);
            }
            Some((Expr::add(gx), Expr::add(gy)))
        }
        Expr::Mul(xs) => {
            let (mut vp, mut scs) = (None, Vec::new());
            for it in xs {
                if vp.is_none()
                    && let Some(v) = v_vec2(it, pts)
                {
                    vp = Some(v);
                } else {
                    scs.push(it.clone());
                }
            }
            let (vx, vy) = vp?;
            let sc = if scs.is_empty() {
                Expr::int(1)
            } else {
                Expr::mul(scs)
            };
            Some((Expr::mul(vec![sc.clone(), vx]), Expr::mul(vec![sc, vy])))
        }
        _ => None,
    }
}
