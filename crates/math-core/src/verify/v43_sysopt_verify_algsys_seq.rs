//! Independent TCB verifier for A3 sequential/ratio/GP/Vieta-secant systems.
//! Strict TCB isolation: independent verification primitives only.
#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use crate::ast::{Answer, BaseSet, Completeness, Confidence, Expr, RelOp, Root, SymbolId};
use crate::num::{Int, Rat};
use crate::poly::multivar::MultiPoly;
use crate::poly::rational::extract_multivar_rational;
use crate::poly::unipoly::UniPoly;

use super::common::{
    VTuple, v_const_eq, v_const_rat, v_diff, v_flatten_items, v_flip_rel, v_poly_c1, v_poly_c2,
    v_quad_roots_rat, v_rat_expr, v_rootset_matches, v_sub_one, v_tuple_satisfies, v_tuples_match,
};

pub(super) fn check_seq_sys(problem: &Expr, answer: &Answer) -> Option<Confidence> {
    let Expr::System(raw) = problem else {
        return None;
    };
    let items = v_flatten_items(raw);
    let syms: Vec<SymbolId> = problem.free_symbols().into_iter().collect();
    let (vars, claimed) = match answer {
        Answer::SolutionTuples {
            vars,
            tuples,
            completeness: Completeness::Complete,
        } if vars == &syms => (vars.as_slice(), tuples.as_slice()),
        Answer::NoSolution {
            base_set: BaseSet::Real,
        } => (syms.as_slice(), &[][..]),
        _ => return None,
    };
    let expected = verify_homog_ratio(&items, vars)
        .or_else(|| verify_finite_gp(&items, vars))
        .or_else(|| super::algsys_vieta_v::verify_vieta_pow(&items, vars))
        .or_else(|| super::algsys_vieta_v::verify_inf_gp(&items, vars))
        .or_else(|| super::algsys_vieta_v::verify_secant_line(&items, vars))?;
    v_tuples_match(vars, claimed, &expected).then_some(Confidence::Proved)
}

pub(super) fn check_gp_roots(problem: &Expr, tv: &SymbolId, roots: &[Root]) -> bool {
    let Expr::System(raw) = problem else {
        return false;
    };
    let items = v_flatten_items(raw);
    let syms: Vec<SymbolId> = problem.free_symbols().into_iter().collect();
    let Some(exp_tups) = verify_finite_gp(&items, &syms) else {
        return false;
    };
    let exp: Vec<Expr> = exp_tups
        .into_iter()
        .filter_map(|t| t.get(tv).cloned())
        .collect();
    !exp.is_empty() && v_rootset_matches(roots, &exp)
}

fn verify_homog_ratio(items: &[Expr], syms: &[SymbolId]) -> Option<Vec<VTuple>> {
    if syms.len() != 3 {
        return None;
    }
    let eqs: Vec<&Expr> = items
        .iter()
        .filter(|e| matches!(e, Expr::Rel(RelOp::Eq, _, _)))
        .collect();
    if eqs.len() != 3 {
        return None;
    }
    for (di, de) in eqs.iter().enumerate() {
        let Some((dv, dr)) = v_explicit_def(de) else {
            continue;
        };
        let others: Vec<&Expr> = eqs
            .iter()
            .enumerate()
            .filter(|(i, _)| *i != di)
            .map(|(_, e)| *e)
            .collect();
        if others.iter().any(|e| e.free_symbols().contains(&dv)) {
            continue;
        }
        let rem: Vec<SymbolId> = syms.iter().filter(|s| *s != &dv).cloned().collect();
        let nums: Vec<MultiPoly> = others
            .iter()
            .map(|e| match e {
                Expr::Rel(RelOp::Eq, l, r) => extract_multivar_rational(&v_diff(l, r))
                    .ok()?
                    .map(|(n, _)| n),
                _ => None,
            })
            .collect::<Option<Vec<_>>>()?;
        for (hi, oi) in [(0, 1), (1, 0)] {
            if let Some(out) =
                v_solve_homog_pair(items, &nums[hi], &nums[oi], &rem[0], &rem[1], &dv, &dr)
            {
                return Some(out);
            }
        }
    }
    None
}

fn v_solve_homog_pair(
    items: &[Expr],
    hom: &MultiPoly,
    oth: &MultiPoly,
    u: &SymbolId,
    v: &SymbolId,
    dv: &SymbolId,
    dr: &Expr,
) -> Option<Vec<VTuple>> {
    if !v_homog_deg2(hom, u, v) {
        return None;
    }
    let (a, b, c) = (
        v_poly_c1(hom, u, 2),
        v_poly_c2(hom, u, v),
        v_poly_c1(hom, v, 2),
    );
    let mut out = Vec::new();
    for ratio in v_quad_roots_rat(&a, &b, &c)? {
        let Some(kr) = v_const_rat(&ratio) else {
            continue;
        };
        let u_sub = Expr::mul(vec![v_rat_expr(&kr), Expr::Symbol(v.clone())]);
        let Ok(Some(up)) = UniPoly::from_expr(&v_sub_one(&oth.to_expr(), u, &u_sub), v) else {
            continue;
        };
        if up.is_zero() || up.degree().unwrap_or(9) > 2 {
            continue;
        }
        for vv in v_quad_roots_rat(&up.coeff(2), &up.coeff(1), &up.coeff(0))? {
            let uv = Expr::mul(vec![v_rat_expr(&kr), vv.clone()]);
            let sv = v_sub_one(&v_sub_one(dr, u, &uv), v, &vv);
            let env = BTreeMap::from([(dv.clone(), sv), (u.clone(), uv), (v.clone(), vv)]);
            if v_tuple_satisfies(items, &env) {
                v_push(&mut out, env);
            }
        }
    }
    Some(out)
}

fn v_explicit_def(eq: &Expr) -> Option<(SymbolId, Expr)> {
    let Expr::Rel(RelOp::Eq, l, r) = eq else {
        return None;
    };
    if let Expr::Symbol(s) = l.as_ref()
        && !r.free_symbols().contains(s)
    {
        return Some((s.clone(), r.as_ref().clone()));
    }
    if let Expr::Symbol(s) = r.as_ref()
        && !l.free_symbols().contains(s)
    {
        return Some((s.clone(), l.as_ref().clone()));
    }
    None
}

fn v_homog_deg2(p: &MultiPoly, u: &SymbolId, v: &SymbolId) -> bool {
    !p.is_zero()
        && p.terms()
            .keys()
            .all(|m| m.keys().all(|k| k == u || k == v) && m.values().copied().sum::<u32>() == 2)
}

fn verify_finite_gp(items: &[Expr], syms: &[SymbolId]) -> Option<Vec<VTuple>> {
    let pos: Vec<SymbolId> = items.iter().filter_map(v_var_gt0).collect();
    if pos.len() != 2 {
        return None;
    }
    for (ai, qi) in [(0, 1), (1, 0)] {
        if let Some(ts) = check_gp_base(items, syms, &pos[ai], &pos[qi]) {
            return Some(ts);
        }
    }
    None
}

fn check_gp_base(
    items: &[Expr],
    syms: &[SymbolId],
    a1: &SymbolId,
    q: &SymbolId,
) -> Option<Vec<VTuple>> {
    let (defs, tdef, rest) = v_split_gp_items(items, a1, q)?;
    let mut meqs = Vec::with_capacity(2);
    for eq in &rest {
        let Expr::Rel(RelOp::Eq, l, r) = eq else {
            return None;
        };
        meqs.push(v_mon_eq(&v_sub_map(l, &defs), &v_sub_map(r, &defs), a1, q)?);
    }
    let ((e11, e12, r1), (e21, e22, r2)) = (&meqs[0], &meqs[1]);
    let det = e11 * e22 - e12 * e21;
    if det == 0 {
        return None;
    }
    let a1_v = v_pos_root(
        &v_spow(r1, *e22)?.checked_div(&v_spow(r2, *e12)?).ok()?,
        det,
    )?;
    let q_v = v_pos_root(
        &v_spow(r2, *e11)?.checked_div(&v_spow(r1, *e21)?).ok()?,
        det,
    )?;
    let mut env = BTreeMap::from([
        (a1.clone(), v_rat_expr(&a1_v)),
        (q.clone(), v_rat_expr(&q_v)),
    ]);
    for (v, rhs) in &defs {
        env.insert(v.clone(), v_sub_map(rhs, &env));
    }
    if let Some((tv, tr)) = tdef {
        env.insert(tv, v_sub_map(&tr, &env));
    }
    if env.len() != syms.len() {
        return None;
    }
    let chk: Vec<Expr> = items.iter()
        .filter(|it| !matches!(it, Expr::Rel(RelOp::Eq, _, r) if matches!(r.as_ref(), Expr::FuncCall { name, .. } if name.as_str() == "tuple_expr")))
        .cloned().collect();
    v_tuple_satisfies(&chk, &env).then(|| vec![env])
}

type VGpSplit = (
    BTreeMap<SymbolId, Expr>,
    Option<(SymbolId, Expr)>,
    Vec<Expr>,
);

fn v_split_gp_items(items: &[Expr], a1: &SymbolId, q: &SymbolId) -> Option<VGpSplit> {
    let (mut defs, mut tdef, mut rest) = (BTreeMap::new(), None, Vec::new());
    for it in items {
        if v_var_gt0(it).is_some() {
            continue;
        }
        let Expr::Rel(RelOp::Eq, _, _) = it else {
            return None;
        };
        if let Some((v, rhs)) = v_explicit_def(it) {
            if matches!(&rhs, Expr::FuncCall { name, order: 0, .. } if name.as_str() == "tuple_expr")
            {
                tdef = Some((v, rhs));
                continue;
            }
            if v != *a1 && v != *q && rhs.free_symbols().iter().all(|s| s == a1 || s == q) {
                defs.insert(v, rhs);
                continue;
            }
        }
        rest.push(it.clone());
    }
    (!defs.is_empty() && rest.len() == 2).then_some((defs, tdef, rest))
}

fn v_var_gt0(rel: &Expr) -> Option<SymbolId> {
    let Expr::Rel(op, l, r) = rel else {
        return None;
    };
    if *op == RelOp::Gt
        && let Expr::Symbol(s) = l.as_ref()
        && v_const_rat(r).is_some_and(|c| c.is_zero())
    {
        return Some(s.clone());
    }
    if v_flip_rel(*op) == RelOp::Gt
        && let Expr::Symbol(s) = r.as_ref()
        && v_const_rat(l).is_some_and(|c| c.is_zero())
    {
        return Some(s.clone());
    }
    None
}

fn v_sub_map(e: &Expr, m: &BTreeMap<SymbolId, Expr>) -> Expr {
    match e {
        Expr::Symbol(s) => m.get(s).cloned().unwrap_or_else(|| e.clone()),
        Expr::Add(xs) => Expr::add(xs.iter().map(|c| v_sub_map(c, m)).collect()),
        Expr::Mul(xs) => Expr::mul(xs.iter().map(|c| v_sub_map(c, m)).collect()),
        Expr::Pow(b, ex) => Expr::pow(v_sub_map(b, m), v_sub_map(ex, m)),
        Expr::FuncCall { name, order, args } => Expr::func_call(
            name.clone(),
            *order,
            args.iter().map(|c| v_sub_map(c, m)).collect(),
        ),
        _ => e.clone(),
    }
}

fn v_mon_eq(l: &Expr, r: &Expr, a1: &SymbolId, q: &SymbolId) -> Option<(i64, i64, Rat)> {
    let ((cl, al, ql), (cr, ar, qr)) = (v_pos_mon(l, a1, q)?, v_pos_mon(r, a1, q)?);
    let ratio = cr.checked_div(&cl).ok()?;
    ratio.is_positive().then_some((al - ar, ql - qr, ratio))
}

fn v_pos_mon(e: &Expr, a1: &SymbolId, q: &SymbolId) -> Option<(Rat, i64, i64)> {
    if let Some(c) = v_const_rat(e) {
        return c.is_positive().then_some((c, 0, 0));
    }
    match e {
        Expr::Symbol(s) if s == a1 => Some((Rat::one(), 1, 0)),
        Expr::Symbol(s) if s == q => Some((Rat::one(), 0, 1)),
        Expr::Pow(b, ex) => {
            let k = v_const_rat(ex).filter(Rat::is_integer)?.numer().to_i64()?;
            let (c, pa, pq) = v_pos_mon(b, a1, q)?;
            Some((v_spow(&c, k)?, pa.checked_mul(k)?, pq.checked_mul(k)?))
        }
        Expr::Mul(xs) => xs
            .iter()
            .try_fold((Rat::one(), 0i64, 0i64), |(c, pa, pq), x| {
                let (xc, xa, xq) = v_pos_mon(x, a1, q)?;
                Some((
                    c.checked_mul(&xc).ok()?,
                    pa.checked_add(xa)?,
                    pq.checked_add(xq)?,
                ))
            }),
        _ => None,
    }
}

fn v_spow(r: &Rat, k: i64) -> Option<Rat> {
    let ki = i32::try_from(k).ok()?;
    (ki.unsigned_abs() <= 16).then(|| r.checked_pow(ki).ok())?
}

fn v_pos_root(val: &Rat, deg: i64) -> Option<Rat> {
    let (v, d) = if deg < 0 {
        (Rat::one().checked_div(val).ok()?, -deg)
    } else {
        (val.clone(), deg)
    };
    let du = u32::try_from(d).ok()?;
    if !v.is_positive() || du == 0 || du > 12 {
        return None;
    }
    let root = |n: u64| -> Option<u64> {
        if n <= 1 || du == 1 {
            return Some(n);
        }
        let a = (n as f64).powf(1.0 / f64::from(du)).round() as u64;
        (a.saturating_sub(2)..=a.saturating_add(2)).find(|&c| c.checked_pow(du) == Some(n))
    };
    let nr = root(u64::try_from(v.numer().to_i64()?).ok()?)?;
    let dr = root(u64::try_from(v.denom().to_i64()?).ok()?)?;
    Rat::new(
        Int::from_i64(i64::try_from(nr).ok()?),
        Int::from_i64(i64::try_from(dr).ok()?),
    )
    .ok()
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
