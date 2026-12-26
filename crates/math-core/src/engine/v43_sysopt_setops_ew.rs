//! Non-parametric `eval_where` solvers (S5: AP, quad range, 2D vector intersection).
#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use crate::ast::{Bound, Expr, Interval, RelOp, RuleId, SymbolId};
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;

use super::common::{
    clean, const_rat, diff_expr, flatten_items, flip_rel, func_args, poly_coeff_1, poly_const,
    poly_total_degree, rat_expr, sub_one,
};
use super::setops::{SetOpAns, parse_rat_tuple};

/// S5a: `eval_where(sum c_i a_i, {sum d_j a_j = K, seq_at(tuple_expr(a, k+1)) - a_k = d})`.
pub(super) fn try_eval_where_ap(input: &Expr) -> Option<SetOpAns> {
    let [target, cond] = func_args(input, "eval_where", 2)? else {
        return None;
    };
    let Expr::System(raw) = cond else { return None };
    let items = flatten_items(raw);
    if items.len() != 2 {
        return None;
    }
    let mut seq_base = None;
    let mut sum_eq = None;
    for it in &items {
        if let Some(base) = match_ap_recurrence(it) {
            seq_base = Some(base);
        } else if let Expr::Rel(RelOp::Eq, l, r) = it {
            sum_eq = Some((l.as_ref(), r.as_ref()));
        }
    }
    let (base, (el, er)) = (seq_base?, sum_eq?);
    let (s0, s1, rhs) = if let Some(c) = const_rat(er) {
        let (a, b) = ap_lin_vec(el, &base)?;
        (a, b, c)
    } else {
        let c = const_rat(el)?;
        let (a, b) = ap_lin_vec(er, &base)?;
        (a, b, c)
    };
    let (t0, t1) = ap_lin_vec(target, &base)?;
    let lam = if !s0.is_zero() {
        t0.checked_div(&s0).ok()?
    } else if !s1.is_zero() {
        t1.checked_div(&s1).ok()?
    } else {
        return None;
    };
    if s0.checked_mul(&lam).ok()? != t0 || s1.checked_mul(&lam).ok()? != t1 {
        return None;
    }
    Some(SetOpAns::ExprVal {
        val: rat_expr(&rhs.checked_mul(&lam).ok()?),
        rule: RuleId::new("param_v43_sys_deriv_expr"),
    })
}

fn match_ap_recurrence(rel: &Expr) -> Option<String> {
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
        if let Some([tup]) = func_args(&ts[i], "seq_at", 1)
            && let Some([Expr::Symbol(base), _idx]) = func_args(tup, "tuple_expr", 2)
            && let Expr::Mul(ms) = &ts[j]
            && ms.len() == 2
            && const_rat(&ms[0]) == Some(Rat::from_i64(-1))
            && let Expr::Symbol(ak) = &ms[1]
            && ak.as_str().starts_with(&format!("{}_", base.as_str()))
        {
            return Some(base.as_str().to_string());
        }
    }
    None
}

fn ap_lin_vec(e: &Expr, base: &str) -> Option<(Rat, Rat)> {
    let mp = MultiPoly::from_expr(e).ok()??;
    if poly_total_degree(&mp) != 1 || !poly_const(&mp).is_zero() {
        return None;
    }
    let prefix = format!("{base}_");
    let (mut c_a1, mut c_d) = (Rat::zero(), Rat::zero());
    for (mono, coeff) in mp.terms() {
        let (sym, _) = mono.iter().next()?;
        let idx: i64 = sym.as_str().strip_prefix(&prefix)?.parse().ok()?;
        if idx < 1 {
            return None;
        }
        c_a1 = c_a1.checked_add(coeff).ok()?;
        c_d = c_d
            .checked_add(&coeff.checked_mul(&Rat::from_i64(idx - 1)).ok()?)
            .ok()?;
    }
    Some((c_a1, c_d))
}

/// S5b: `eval_where(a*x^2 + b*x + c, {x >= lo, x <= hi})`.
pub(super) fn try_eval_where_quad_range(input: &Expr) -> Option<SetOpAns> {
    let [target, cond] = func_args(input, "eval_where", 2)? else {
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
    let (lo_v, hi_v) = parse_closed_box(cond, x)?;
    let mut vals = vec![p.eval_rat(&lo_v).ok()?, p.eval_rat(&hi_v).ok()?];
    let xv = p
        .coeff(1)
        .neg_val()
        .checked_div(&p.coeff(2).checked_mul(&Rat::from_i64(2)).ok()?)
        .ok()?;
    if xv >= lo_v && xv <= hi_v {
        vals.push(p.eval_rat(&xv).ok()?);
    }
    let (mn, mx) = (vals.iter().min()?, vals.iter().max()?);
    let iv = Interval::new(Bound::closed(rat_expr(mn)), Bound::closed(rat_expr(mx))).ok()?;
    Some(SetOpAns::RangeIv {
        iv,
        rule: RuleId::new("ineq_system_intersect"),
    })
}

fn parse_closed_box(cond: &Expr, x: &SymbolId) -> Option<(Rat, Rat)> {
    let Expr::System(raw) = cond else { return None };
    let items = flatten_items(raw);
    if items.len() != 2 {
        return None;
    }
    let (mut lo, mut hi) = (None, None);
    for it in &items {
        let Expr::Rel(op, l, r) = it else { return None };
        let lp = UniPoly::from_expr(&diff_expr(l, r), x).ok()??;
        if lp.degree() != Some(1) {
            return None;
        }
        let eff = if lp.coeff(1).is_negative() {
            flip_rel(*op)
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

/// S5c: `eval_where(target(λ, μ), {A=(...), B=(...), C=(...), D=(...), S=(A+λ*(C-A) = B+μ*(D-B))})`.
pub(super) fn try_eval_where_vec_inter(input: &Expr) -> Option<SetOpAns> {
    let [target, cond] = func_args(input, "eval_where", 2)? else {
        return None;
    };
    let Expr::System(raw) = cond else { return None };
    let items = flatten_items(raw);
    let (pts, vl, vr) = split_vec_inter(&items)?;
    let ((lx, ly), (rx, ry)) = (eval_vec2_lin(vl, &pts)?, eval_vec2_lin(vr, &pts)?);
    let (dx, dy) = (
        MultiPoly::from_expr(&diff_expr(&lx, &rx)).ok()??,
        MultiPoly::from_expr(&diff_expr(&ly, &ry)).ok()??,
    );
    if poly_total_degree(&dx) != 1 || poly_total_degree(&dy) != 1 {
        return None;
    }
    let vars: Vec<SymbolId> = Expr::add(vec![dx.to_expr(), dy.to_expr()])
        .free_symbols()
        .into_iter()
        .collect();
    if vars.len() != 2 {
        return None;
    }
    let (uv, vv) = solve_2x2_lin(&dx, &dy, &vars[0], &vars[1])?;
    let val = clean(&sub_one(
        &sub_one(target, &vars[0], &rat_expr(&uv)),
        &vars[1],
        &rat_expr(&vv),
    ));
    val.free_symbols().is_empty().then_some(SetOpAns::ExprVal {
        val,
        rule: RuleId::new("param_v43_sys_deriv_expr"),
    })
}

type VecInterSplit<'a> = (BTreeMap<SymbolId, (Rat, Rat)>, &'a Expr, &'a Expr);

fn split_vec_inter(items: &[Expr]) -> Option<VecInterSplit<'_>> {
    let mut pts = BTreeMap::new();
    let mut vec_eq = None;
    for it in items {
        let Expr::Rel(RelOp::Eq, l, r) = it else {
            return None;
        };
        if let Expr::Symbol(s) = l.as_ref()
            && let Some(v) = parse_rat_tuple(r)
            && v.len() == 2
        {
            pts.insert(s.clone(), (v[0].clone(), v[1].clone()));
        } else if let Expr::Symbol(s) = r.as_ref()
            && let Some(v) = parse_rat_tuple(l)
            && v.len() == 2
        {
            pts.insert(s.clone(), (v[0].clone(), v[1].clone()));
        } else if !matches!(l.as_ref(), Expr::Symbol(_)) && !matches!(r.as_ref(), Expr::Symbol(_)) {
            vec_eq = Some((l.as_ref(), r.as_ref()));
        }
    }
    let (vl, vr) = vec_eq?;
    Some((pts, vl, vr))
}

fn solve_2x2_lin(dx: &MultiPoly, dy: &MultiPoly, u: &SymbolId, v: &SymbolId) -> Option<(Rat, Rat)> {
    let (a1, b1, c1) = (
        poly_coeff_1(dx, u, 1),
        poly_coeff_1(dx, v, 1),
        poly_const(dx),
    );
    let (a2, b2, c2) = (
        poly_coeff_1(dy, u, 1),
        poly_coeff_1(dy, v, 1),
        poly_const(dy),
    );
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

fn eval_vec2_lin(e: &Expr, pts: &BTreeMap<SymbolId, (Rat, Rat)>) -> Option<(Expr, Expr)> {
    match e {
        Expr::Symbol(s) => pts.get(s).map(|(x, y)| (rat_expr(x), rat_expr(y))),
        Expr::Add(xs) => {
            let mut gx = Vec::new();
            let mut gy = Vec::new();
            for it in xs {
                let (x, y) = eval_vec2_lin(it, pts)?;
                gx.push(x);
                gy.push(y);
            }
            Some((Expr::add(gx), Expr::add(gy)))
        }
        Expr::Mul(xs) => {
            let mut vec_part = None;
            let mut scalars = Vec::new();
            for it in xs {
                if vec_part.is_none()
                    && let Some(v) = eval_vec2_lin(it, pts)
                {
                    vec_part = Some(v);
                } else {
                    scalars.push(it.clone());
                }
            }
            let (vx, vy) = vec_part?;
            let sc = if scalars.is_empty() {
                Expr::int(1)
            } else {
                Expr::mul(scalars)
            };
            Some((Expr::mul(vec![sc.clone(), vx]), Expr::mul(vec![sc, vy])))
        }
        _ => None,
    }
}
