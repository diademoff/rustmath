//! Independent TCB verifier for A3c–A3e (Vieta-power, infinite GP, secant line).
#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use crate::ast::{Expr, FuncKind, RelOp, SymbolId};
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::rational::extract_multivar_rational;
use crate::poly::unipoly::UniPoly;

use super::common::{
    VTuple, v_const_eq, v_const_rat, v_diff, v_func_args, v_poly_c1, v_poly_c2, v_poly_const,
    v_poly_total_deg, v_quad_roots_rat, v_rat_expr, v_tuple_satisfies,
};

pub(super) fn verify_vieta_pow(items: &[Expr], syms: &[SymbolId]) -> Option<Vec<VTuple>> {
    if syms.len() != 4 || items.len() != 5 {
        return None;
    }
    let (x1, x2) = v_neq_pair(items)?;
    let oth: Vec<SymbolId> = syms
        .iter()
        .filter(|s| *s != &x1 && *s != &x2)
        .cloned()
        .collect();
    if oth.len() != 2 {
        return None;
    }
    let eqs: Vec<MultiPoly> = items
        .iter()
        .filter_map(|e| match e {
            Expr::Rel(RelOp::Eq, l, r) => MultiPoly::from_expr(&v_diff(l, r)).ok().flatten(),
            _ => None,
        })
        .collect();
    if eqs.len() != 4 {
        return None;
    }
    for (pi, qi) in [(0, 1), (1, 0)] {
        let (p, q) = (&oth[pi], &oth[qi]);
        let Some((c1, c2)) = v_match_vp(&eqs, &x1, &x2, p, q) else {
            continue;
        };
        let sum_r = c1.checked_mul(&c2).ok()?;
        let mut out = Vec::new();
        for x1v in v_quad_roots_rat(&Rat::one(), &c2, &sum_r.checked_mul(&c2).ok()?.neg_val())? {
            if v_const_eq(&x1v, &Expr::int(0)) {
                continue;
            }
            let x2v = v_diff(&v_rat_expr(&sum_r), &x1v);
            let qv = Expr::mul(vec![
                Expr::pow(x2v.clone(), Expr::int(2)),
                Expr::pow(x1v.clone(), Expr::int(-1)),
            ]);
            let env = BTreeMap::from([
                (x1.clone(), x1v),
                (x2.clone(), x2v),
                (p.clone(), v_rat_expr(&c2)),
                (q.clone(), qv),
            ]);
            if v_tuple_satisfies(items, &env) {
                v_push(&mut out, env);
            }
        }
        return Some(out);
    }
    None
}

fn v_neq_pair(items: &[Expr]) -> Option<(SymbolId, SymbolId)> {
    items.iter().find_map(|it| match it {
        Expr::Rel(RelOp::Neq, l, r) => match (l.as_ref(), r.as_ref()) {
            (Expr::Symbol(a), Expr::Symbol(b)) if a != b => Some((a.clone(), b.clone())),
            _ => None,
        },
        _ => None,
    })
}

fn v_match_vp(
    eqs: &[MultiPoly],
    x1: &SymbolId,
    x2: &SymbolId,
    p: &SymbolId,
    q: &SymbolId,
) -> Option<(Rat, Rat)> {
    let sp = MultiPoly::var(x1.clone())
        .checked_pow(2)
        .ok()?
        .checked_sub(
            &MultiPoly::var(p.clone())
                .checked_mul(&MultiPoly::var(x2.clone()))
                .ok()?,
        )
        .ok()?;
    let sq = MultiPoly::var(x2.clone())
        .checked_pow(2)
        .ok()?
        .checked_sub(
            &MultiPoly::var(q.clone())
                .checked_mul(&MultiPoly::var(x1.clone()))
                .ok()?,
        )
        .ok()?;
    let (mut hp, mut hq, mut c1, mut c2) = (false, false, None, None);
    for e in eqs {
        if e == &sp || e.checked_neg().ok().as_ref() == Some(&sp) {
            hp = true;
        } else if e == &sq || e.checked_neg().ok().as_ref() == Some(&sq) {
            hq = true;
        } else if v_poly_total_deg(e) == 1 && v_poly_const(e).is_zero() {
            let (a, b, cp) = (v_poly_c1(e, x1, 1), v_poly_c1(e, x2, 1), v_poly_c1(e, p, 1));
            if !a.is_zero() && a == b && !cp.is_zero() && v_poly_c1(e, q, 1).is_zero() {
                c1 = Some(cp.neg_val().checked_div(&a).ok()?);
            }
        } else if v_poly_total_deg(e) == 2 && v_poly_const(e).is_zero() {
            let (m, cq) = (v_poly_c2(e, x1, x2), v_poly_c1(e, q, 1));
            if !m.is_zero() && !cq.is_zero() && e.terms().len() == 2 {
                c2 = Some(cq.neg_val().checked_div(&m).ok()?);
            }
        }
    }
    (hp && hq).then(|| c1.zip(c2)).flatten()
}

pub(super) fn verify_inf_gp(items: &[Expr], syms: &[SymbolId]) -> Option<Vec<VTuple>> {
    if syms.len() != 3 || items.len() != 5 {
        return None;
    }
    let (b1, n, q) = v_inf_gp_vars(items, syms)?;
    let (r1, r2, r3) = v_inf_gp_consts(items, &b1, &n, &q)?;
    let qv = r3
        .checked_sub(&r1)
        .ok()?
        .checked_div(&r3.checked_add(&r1.checked_mul(&r2).ok()?).ok()?)
        .ok()?;
    if qv.is_zero() || qv.abs() >= Rat::one() {
        return None;
    }
    let b1v = r3.checked_mul(&Rat::one().checked_sub(&qv).ok()?).ok()?;
    let pv = r1.checked_div(&b1v).ok()?;
    let nk = (1i32..=30).find(|&k| qv.checked_pow(k - 1).ok().as_ref() == Some(&pv))?;
    let env = BTreeMap::from([
        (b1, v_rat_expr(&b1v)),
        (n, Expr::int(i64::from(nk))),
        (q, v_rat_expr(&qv)),
    ]);
    Some(if v_tuple_satisfies(items, &env) {
        vec![env]
    } else {
        Vec::new()
    })
}

fn v_inf_gp_vars(items: &[Expr], syms: &[SymbolId]) -> Option<(SymbolId, SymbolId, SymbolId)> {
    let (mut ns, mut qs) = (None, None);
    for it in items {
        if let Some([Expr::Symbol(s), se]) = v_func_args(it, "set_in", 2)
            && v_func_args(se, "set_N", 1).is_some()
        {
            ns = Some(s.clone());
        } else if let Expr::Rel(RelOp::Lt, l, r) = it
            && let Expr::Func(FuncKind::Abs, a) = l.as_ref()
            && a.len() == 1
            && let Expr::Symbol(s) = &a[0]
            && v_const_rat(r) == Some(Rat::one())
        {
            qs = Some(s.clone());
        }
    }
    let (n, q) = (ns?, qs?);
    let b1 = syms.iter().find(|s| *s != &n && *s != &q)?.clone();
    Some((b1, n, q))
}

fn v_inf_gp_consts(
    items: &[Expr],
    b1: &SymbolId,
    n: &SymbolId,
    q: &SymbolId,
) -> Option<(Rat, Rat, Rat)> {
    let (mut c1, mut c2, mut c3) = (None, None, None);
    let ps = SymbolId::new("__vp");
    let t3 = Expr::mul(vec![
        Expr::Symbol(b1.clone()),
        Expr::pow(
            v_diff(&Expr::int(1), &Expr::Symbol(q.clone())),
            Expr::int(-1),
        ),
    ]);
    let t1 = Expr::mul(vec![Expr::Symbol(b1.clone()), Expr::Symbol(ps.clone())]);
    let t2 = Expr::mul(vec![
        v_diff(&Expr::int(1), &Expr::Symbol(ps.clone())),
        Expr::pow(
            Expr::mul(vec![Expr::Symbol(ps.clone()), Expr::Symbol(q.clone())]),
            Expr::int(-1),
        ),
    ]);
    for it in items {
        let Expr::Rel(RelOp::Eq, l, r) = it else {
            continue;
        };
        let Some(rhs) = v_const_rat(r) else { continue };
        let fs = l.free_symbols();
        if fs.len() == 2 && fs.contains(b1) && fs.contains(q) && v_rat_zero(l, &t3) {
            c3 = Some(rhs);
        } else if fs.len() == 3 {
            let rw = v_rep_qpn(l, q, n, &ps);
            if !rw.free_symbols().contains(n) {
                if v_rat_zero(&rw, &t1) {
                    c1 = Some(rhs);
                } else if v_rat_zero(&rw, &t2) {
                    c2 = Some(rhs);
                }
            }
        }
    }
    Some((c1?, c2?, c3?))
}

fn v_rat_zero(a: &Expr, b: &Expr) -> bool {
    extract_multivar_rational(&v_diff(a, b))
        .ok()
        .flatten()
        .is_some_and(|(num, _)| num.is_zero())
}

fn v_rep_qpn(e: &Expr, q: &SymbolId, n: &SymbolId, ps: &SymbolId) -> Expr {
    match e {
        Expr::Pow(b, ex) if matches!(b.as_ref(), Expr::Symbol(s) if s == q) => {
            if let Ok(Some(up)) = UniPoly::from_expr(ex, n)
                && up.degree() == Some(1)
                && up.coeff(1) == Rat::one()
            {
                if up.coeff(0) == Rat::from_i64(-1) {
                    return Expr::Symbol(ps.clone());
                }
                if up.coeff(0).is_zero() {
                    return Expr::mul(vec![Expr::Symbol(ps.clone()), Expr::Symbol(q.clone())]);
                }
            }
            e.clone()
        }
        Expr::Add(xs) => Expr::add(xs.iter().map(|c| v_rep_qpn(c, q, n, ps)).collect()),
        Expr::Mul(xs) => Expr::mul(xs.iter().map(|c| v_rep_qpn(c, q, n, ps)).collect()),
        Expr::Pow(b, ex) => Expr::pow(v_rep_qpn(b, q, n, ps), v_rep_qpn(ex, q, n, ps)),
        _ => e.clone(),
    }
}

pub(super) fn verify_secant_line(items: &[Expr], syms: &[SymbolId]) -> Option<Vec<VTuple>> {
    if syms.len() != 4 || items.len() != 5 {
        return None;
    }
    let (x1, x2) = v_neq_pair(items)?;
    let ab: Vec<SymbolId> = syms
        .iter()
        .filter(|s| *s != &x1 && *s != &x2)
        .cloned()
        .collect();
    if ab.len() != 2 {
        return None;
    }
    let (d1, l1, l2) = v_split_secant_eqs(items, &x1, &x2)?;
    for (ai, bi) in [(0, 1), (1, 0)] {
        let (a, b) = (&ab[ai], &ab[bi]);
        let Some(p1) = v_pick_poly_line(&l1.0, &l1.1, &x1, a, b) else {
            continue;
        };
        let Some(p2) = v_pick_poly_line(&l2.0, &l2.1, &x2, a, b) else {
            continue;
        };
        if p1 != p2 {
            continue;
        }
        let (_, rem) = p1.checked_div_rem(&d1).ok()?;
        let rts = v_quad_roots_rat(&d1.coeff(2), &d1.coeff(1), &d1.coeff(0))?;
        if rts.len() != 2 {
            return Some(Vec::new());
        }
        let mut out = Vec::new();
        for (r1, r2) in [(&rts[0], &rts[1]), (&rts[1], &rts[0])] {
            let env = BTreeMap::from([
                (a.clone(), v_rat_expr(&rem.coeff(1))),
                (b.clone(), v_rat_expr(&rem.coeff(0))),
                (x1.clone(), r1.clone()),
                (x2.clone(), r2.clone()),
            ]);
            if v_tuple_satisfies(items, &env) {
                v_push(&mut out, env);
            }
        }
        return Some(out);
    }
    None
}

type VSecantEqs = (UniPoly, (Expr, Expr), (Expr, Expr));

fn v_split_secant_eqs(items: &[Expr], x1: &SymbolId, x2: &SymbolId) -> Option<VSecantEqs> {
    let (mut q1, mut q2, mut l1, mut l2) = (None, None, None, None);
    for it in items {
        let Expr::Rel(RelOp::Eq, l, r) = it else {
            continue;
        };
        let fs = it.free_symbols();
        if fs.len() == 1 && fs.contains(x1) {
            q1 = UniPoly::from_expr(&v_diff(l, r), x1).ok()?;
        } else if fs.len() == 1 && fs.contains(x2) {
            q2 = UniPoly::from_expr(&v_diff(l, r), x2).ok()?;
        } else if fs.contains(x1) && !fs.contains(x2) {
            l1 = Some((l.as_ref().clone(), r.as_ref().clone()));
        } else if fs.contains(x2) && !fs.contains(x1) {
            l2 = Some((l.as_ref().clone(), r.as_ref().clone()));
        }
    }
    let (d1, d2) = (q1?, q2?);
    (d1.degree() == Some(2) && d1.monic().ok()? == d2.monic().ok()?).then_some((d1, l1?, l2?))
}

fn v_pick_poly_line(
    la: &Expr,
    lb: &Expr,
    x: &SymbolId,
    a: &SymbolId,
    b: &SymbolId,
) -> Option<UniPoly> {
    let lm = MultiPoly::from_expr(&Expr::add(vec![
        Expr::mul(vec![Expr::Symbol(a.clone()), Expr::Symbol(x.clone())]),
        Expr::Symbol(b.clone()),
    ]))
    .ok()??;
    if MultiPoly::from_expr(lb).ok()?.as_ref() == Some(&lm) {
        UniPoly::from_expr(la, x).ok()?
    } else if MultiPoly::from_expr(la).ok()?.as_ref() == Some(&lm) {
        UniPoly::from_expr(lb, x).ok()?
    } else {
        None
    }
}

fn v_push(out: &mut Vec<VTuple>, env: VTuple) {
    if !out.iter().any(|p| {
        p.len() == env.len()
            && p.iter()
                .all(|(k, v)| env.get(k).is_some_and(|w| v_const_eq(v, w)))
    }) {
        out.push(env);
    }
}
