//! Algebraic `QuadSurd` 2x2 `(u, v)` solvers and separable trig-atom
//! normalization rewrites.

#![forbid(unsafe_code)]

use crate::ast::{Expr, FuncKind, RelOp, SymbolId};
use crate::canon::surd::QuadSurd;
use crate::canon::{canon, canon_expand};
use crate::num::{Int, Rat};

use super::super::alg_eq::difference;
use super::super::m3_trig_eq_forms::{flatten_add, split_coefficient};
use super::ext::{
    extract_quad_coeffs, linear_2var, pi_expr, replace_expr, solve_quad_expr, sqrt_surd, sub_var,
};
use super::uv::collect_func_calls;

// ---- Separable equation normalization ----------------------------------

pub(super) fn normalize_separable_eqs(eqs: &[Expr], x: &SymbolId, y: &SymbolId) -> Vec<Expr> {
    let mut out = eqs.to_vec();
    let mut calls: Vec<(FuncKind, Expr)> = Vec::new();
    collect_func_calls(&Expr::system(out.clone()), &mut calls);
    for (k, arg) in &calls {
        if linear_2var(arg, x, y).is_none() {
            continue;
        }
        out = match k {
            FuncKind::Cos => rewrite_cos_atom(out, arg, &calls),
            FuncKind::Sin => rewrite_sin_atom(out, arg, &calls),
            FuncKind::Tan | FuncKind::Cot => rewrite_tan_atom(out, arg),
            FuncKind::Asin => rewrite_asin_atom(out, arg),
            _ => out,
        };
    }
    out
}

fn rewrite_cos_atom(mut out: Vec<Expr>, arg: &Expr, calls: &[(FuncKind, Expr)]) -> Vec<Expr> {
    let s = Expr::func(FuncKind::Sin, vec![arg.clone()]);
    let c = Expr::func(FuncKind::Cos, vec![arg.clone()]);
    if !calls
        .iter()
        .any(|(ok, oa)| *ok == FuncKind::Sin && oa == arg)
    {
        let to = Expr::add(vec![
            Expr::int(1),
            Expr::mul(vec![Expr::int(-1), Expr::pow(c.clone(), Expr::int(2))]),
        ]);
        let s2 = Expr::pow(s, Expr::int(2));
        out = out
            .into_iter()
            .map(|e| replace_expr(&e, &s2, &to))
            .collect();
    }
    if let Ok(d) = canon(&Expr::mul(vec![Expr::int(2), arg.clone()])) {
        let d_to = Expr::add(vec![
            Expr::mul(vec![Expr::int(2), Expr::pow(c, Expr::int(2))]),
            Expr::int(-1),
        ]);
        let cos2 = Expr::func(FuncKind::Cos, vec![d]);
        out = out
            .into_iter()
            .map(|e| replace_expr(&e, &cos2, &d_to))
            .collect();
    }
    out
}

fn rewrite_sin_atom(mut out: Vec<Expr>, arg: &Expr, calls: &[(FuncKind, Expr)]) -> Vec<Expr> {
    let s = Expr::func(FuncKind::Sin, vec![arg.clone()]);
    let c = Expr::func(FuncKind::Cos, vec![arg.clone()]);
    if !calls
        .iter()
        .any(|(ok, oa)| *ok == FuncKind::Cos && oa == arg)
    {
        let to = Expr::add(vec![
            Expr::int(1),
            Expr::mul(vec![Expr::int(-1), Expr::pow(s.clone(), Expr::int(2))]),
        ]);
        let c2 = Expr::pow(c, Expr::int(2));
        out = out
            .into_iter()
            .map(|e| replace_expr(&e, &c2, &to))
            .collect();
    }
    if let Ok(d) = canon(&Expr::mul(vec![Expr::int(2), arg.clone()])) {
        let d_to = Expr::add(vec![
            Expr::int(1),
            Expr::mul(vec![Expr::int(-2), Expr::pow(s, Expr::int(2))]),
        ]);
        let cos2 = Expr::func(FuncKind::Cos, vec![d]);
        out = out
            .into_iter()
            .map(|e| replace_expr(&e, &cos2, &d_to))
            .collect();
    }
    out
}

fn rewrite_tan_atom(out: Vec<Expr>, arg: &Expr) -> Vec<Expr> {
    let tan = Expr::func(FuncKind::Tan, vec![arg.clone()]);
    let cot = Expr::func(FuncKind::Cot, vec![arg.clone()]);
    let inv_tan = Expr::pow(tan, Expr::int(-1));
    out.into_iter()
        .map(|e| {
            let e = replace_expr(&e, &cot, &inv_tan);
            divide_eq_by_cos(&e, arg).unwrap_or(e)
        })
        .collect()
}

fn rewrite_asin_atom(out: Vec<Expr>, arg: &Expr) -> Vec<Expr> {
    let ac = Expr::func(FuncKind::Acos, vec![arg.clone()]);
    let Ok(half) = Rat::new(Int::one(), Int::from_i64(2)) else {
        return out;
    };
    let rw = Expr::add(vec![
        pi_expr(&half),
        Expr::mul(vec![
            Expr::int(-1),
            Expr::func(FuncKind::Asin, vec![arg.clone()]),
        ]),
    ]);
    out.into_iter()
        .map(|e| replace_expr(&e, &ac, &rw))
        .collect()
}

/// Converts `A*cos(u) + B*sin(u) = C*cos(u)` into `A + B*tan(u) - C = 0`.
fn divide_eq_by_cos(eq: &Expr, arg: &Expr) -> Option<Expr> {
    let Expr::Rel(RelOp::Eq, l, r) = eq else {
        return None;
    };
    let s = Expr::func(FuncKind::Sin, vec![arg.clone()]);
    let c = Expr::func(FuncKind::Cos, vec![arg.clone()]);
    let t = Expr::func(FuncKind::Tan, vec![arg.clone()]);
    let diff = canon_expand(&difference(l, r)).ok()?;
    let mut new_terms = Vec::new();
    let mut saw = false;
    for term in flatten_add(&diff) {
        let mut factors = match &term {
            Expr::Mul(xs) => xs.clone(),
            other => vec![other.clone()],
        };
        if let Some(pos) = factors.iter().position(|f| f == &c) {
            saw = true;
            factors.remove(pos);
            new_terms.push(match factors.len() {
                0 => Expr::int(1),
                1 => factors.remove(0),
                _ => Expr::mul(factors),
            });
        } else {
            let pos = factors.iter().position(|f| f == &s)?;
            saw = true;
            factors[pos] = t.clone();
            new_terms.push(if factors.len() == 1 {
                factors.remove(0)
            } else {
                Expr::mul(factors)
            });
        }
    }
    saw.then(|| Expr::rel(RelOp::Eq, Expr::add(new_terms), Expr::int(0)))
}

// ---- QuadSurd 2x2 algebraic solver for separable (u, v) systems --------

pub(super) fn solve_uv_surd(
    e0: &Expr,
    e1: &Expr,
    u: &SymbolId,
    v: &SymbolId,
) -> Option<Vec<(Expr, Expr)>> {
    let r0 = clear_unit_recip(&canon_expand(&eq_res(e0)?).ok()?, u, v);
    let r1 = clear_unit_recip(&canon_expand(&eq_res(e1)?).ok()?, u, v);
    solve_uv_linear_sub(&r0, &r1, u, v)
        .or_else(|| solve_uv_linear_sub(&r1, &r0, u, v))
        .or_else(|| solve_uv_linear_sub(&r0, &r1, v, u).map(swap_pairs))
        .or_else(|| solve_uv_linear_sub(&r1, &r0, v, u).map(swap_pairs))
        .or_else(|| solve_uv_diff_factor(&r0, &r1, u, v))
        .or_else(|| solve_uv_vieta(&r0, &r1, u, v))
}

fn clear_unit_recip(expr: &Expr, u: &SymbolId, v: &SymbolId) -> Expr {
    let mut cur = expr.clone();
    for sym in [u, v] {
        let inv = Expr::pow(Expr::Symbol(sym.clone()), Expr::int(-1));
        if contains_subexpr(&cur, &inv)
            && let Ok(expanded) =
                canon_expand(&Expr::mul(vec![cur.clone(), Expr::Symbol(sym.clone())]))
        {
            cur = expanded;
        }
    }
    cur
}

fn solve_uv_linear_sub(
    lin: &Expr,
    other: &Expr,
    u: &SymbolId,
    v: &SymbolId,
) -> Option<Vec<(Expr, Expr)>> {
    let (cu, cv, c0) = extract_linear_uv(lin, u, v)?;
    let zero = QuadSurd::from_rat(&Rat::zero());
    if cv.is_zero() {
        if cu.is_zero() {
            return None;
        }
        let u_val = zero.checked_sub(&c0).ok()?.checked_div(&cu).ok()?.to_expr();
        let sub = canon_expand(&sub_var(other, u, &u_val)).ok()?;
        let (qa, qb, qc) = extract_quad_coeffs(&sub, v)?;
        return Some(
            solve_quad_expr(&qa, &qb, &qc)?
                .into_iter()
                .map(|vv| (u_val.clone(), vv))
                .collect(),
        );
    }
    let slope = zero.checked_sub(&cu).ok()?.checked_div(&cv).ok()?;
    let intercept = zero.checked_sub(&c0).ok()?.checked_div(&cv).ok()?;
    let v_expr = Expr::add(vec![
        Expr::mul(vec![slope.to_expr(), Expr::Symbol(u.clone())]),
        intercept.to_expr(),
    ]);
    let sub = canon_expand(&sub_var(other, v, &v_expr)).ok()?;
    let (qa, qb, qc) = extract_quad_coeffs(&sub, u)?;
    solve_quad_expr(&qa, &qb, &qc)?
        .into_iter()
        .map(|uv| Some((uv.clone(), canon(&sub_var(&v_expr, u, &uv)).ok()?)))
        .collect()
}

fn solve_uv_diff_factor(
    r0: &Expr,
    r1: &Expr,
    u: &SymbolId,
    v: &SymbolId,
) -> Option<Vec<(Expr, Expr)>> {
    let diff = canon_expand(&difference(r0, r1)).ok()?;
    let z = QuadSurd::from_rat(&Rat::zero());
    let (mut u2_c, mut v2_c, mut u_c, mut v_c) = (z.clone(), z.clone(), z.clone(), z);
    for term in flatten_add(&diff) {
        let (c, core) = split_coefficient(&term);
        if core == Expr::pow(Expr::Symbol(u.clone()), Expr::int(2)) {
            u2_c = u2_c.checked_add(&c).ok()?;
        } else if core == Expr::pow(Expr::Symbol(v.clone()), Expr::int(2)) {
            v2_c = v2_c.checked_add(&c).ok()?;
        } else if core == Expr::Symbol(u.clone()) {
            u_c = u_c.checked_add(&c).ok()?;
        } else if core == Expr::Symbol(v.clone()) {
            v_c = v_c.checked_add(&c).ok()?;
        } else {
            return None;
        }
    }
    if u2_c.is_zero() || !u2_c.checked_add(&v2_c).ok()?.is_zero() || u_c != v_c {
        return None;
    }
    let shift = u_c.checked_div(&u2_c).ok()?;
    let b1 = Expr::add(vec![Expr::Symbol(u.clone()), Expr::Symbol(v.clone())]);
    let b2 = Expr::add(vec![
        Expr::Symbol(u.clone()),
        Expr::mul(vec![Expr::int(-1), Expr::Symbol(v.clone())]),
        shift.to_expr(),
    ]);
    let mut out = solve_uv_linear_sub(&b1, r0, u, v)?;
    out.extend(solve_uv_linear_sub(&b2, r0, u, v)?);
    Some(out)
}

fn solve_uv_vieta(r0: &Expr, r1: &Expr, u: &SymbolId, v: &SymbolId) -> Option<Vec<(Expr, Expr)>> {
    let (p0, p1) = (parse_sym_quad(r0, u, v)?, parse_sym_quad(r1, u, v)?);
    let branches: Vec<(QuadSurd, QuadSurd)> = match (p0, p1) {
        ((0, s), (1, p)) | ((1, p), (0, s)) => vec![(s, p)],
        ((0, s), (2, q)) | ((2, q), (0, s)) => {
            let p = s
                .checked_mul(&s)
                .ok()?
                .checked_sub(&q)
                .ok()?
                .checked_div(&QuadSurd::from_rat(&Rat::from_i64(2)))
                .ok()?;
            vec![(s, p)]
        }
        ((1, p), (2, q)) | ((2, q), (1, p)) => {
            let two_p = p.checked_mul(&QuadSurd::from_rat(&Rat::from_i64(2))).ok()?;
            let s_sq = q.checked_add(&two_p).ok()?;
            let Some(s) = sqrt_surd(&s_sq) else {
                return Some(Vec::new());
            };
            let neg_s = QuadSurd::from_rat(&Rat::zero()).checked_sub(&s).ok()?;
            if s.is_zero() {
                vec![(s, p)]
            } else {
                vec![(s, p.clone()), (neg_s, p)]
            }
        }
        _ => return None,
    };
    let mut out = Vec::new();
    for (sum, prod) in branches {
        let neg_s = QuadSurd::from_rat(&Rat::zero()).checked_sub(&sum).ok()?;
        for r in solve_quad_expr(&QuadSurd::from_rat(&Rat::one()), &neg_s, &prod)? {
            let other = canon(&Expr::add(vec![
                sum.to_expr(),
                Expr::mul(vec![Expr::int(-1), r.clone()]),
            ]))
            .ok()?;
            let pair = (r, other);
            if !out.contains(&pair) {
                out.push(pair);
            }
        }
    }
    Some(out)
}

fn parse_sym_quad(r: &Expr, u: &SymbolId, v: &SymbolId) -> Option<(u8, QuadSurd)> {
    let z = QuadSurd::from_rat(&Rat::zero());
    let (mut u2, mut v2, mut uv, mut u1, mut v1, mut c) = (
        z.clone(),
        z.clone(),
        z.clone(),
        z.clone(),
        z.clone(),
        z.clone(),
    );
    let prod_core = canon(&Expr::mul(vec![
        Expr::Symbol(u.clone()),
        Expr::Symbol(v.clone()),
    ]))
    .ok()?;
    for term in flatten_add(r) {
        let (k, core) = split_coefficient(&term);
        if core == Expr::int(1) {
            c = c.checked_add(&k).ok()?;
        } else if core == Expr::Symbol(u.clone()) {
            u1 = u1.checked_add(&k).ok()?;
        } else if core == Expr::Symbol(v.clone()) {
            v1 = v1.checked_add(&k).ok()?;
        } else if core == Expr::pow(Expr::Symbol(u.clone()), Expr::int(2)) {
            u2 = u2.checked_add(&k).ok()?;
        } else if core == Expr::pow(Expr::Symbol(v.clone()), Expr::int(2)) {
            v2 = v2.checked_add(&k).ok()?;
        } else if core == prod_core {
            uv = uv.checked_add(&k).ok()?;
        } else {
            return None;
        }
    }
    if u2.is_zero() && v2.is_zero() && uv.is_zero() && !u1.is_zero() && u1 == v1 {
        return Some((0, z.checked_sub(&c).ok()?.checked_div(&u1).ok()?));
    }
    if u1.is_zero() && v1.is_zero() && u2.is_zero() && v2.is_zero() && !uv.is_zero() {
        return Some((1, z.checked_sub(&c).ok()?.checked_div(&uv).ok()?));
    }
    if u1.is_zero() && v1.is_zero() && uv.is_zero() && !u2.is_zero() && u2 == v2 {
        return Some((2, z.checked_sub(&c).ok()?.checked_div(&u2).ok()?));
    }
    None
}

fn eq_res(eq: &Expr) -> Option<Expr> {
    let Expr::Rel(RelOp::Eq, l, r) = eq else {
        return None;
    };
    Some(difference(l, r))
}

fn swap_pairs(pairs: Vec<(Expr, Expr)>) -> Vec<(Expr, Expr)> {
    pairs.into_iter().map(|(a, b)| (b, a)).collect()
}

fn extract_linear_uv(
    expr: &Expr,
    u: &SymbolId,
    v: &SymbolId,
) -> Option<(QuadSurd, QuadSurd, QuadSurd)> {
    let z = QuadSurd::from_rat(&Rat::zero());
    let (mut cu, mut cv, mut c0) = (z.clone(), z.clone(), z);
    for term in flatten_add(expr) {
        let (c, core) = split_coefficient(&term);
        if core == Expr::int(1) {
            c0 = c0.checked_add(&c).ok()?;
        } else if core == Expr::Symbol(u.clone()) {
            cu = cu.checked_add(&c).ok()?;
        } else if core == Expr::Symbol(v.clone()) {
            cv = cv.checked_add(&c).ok()?;
        } else {
            return None;
        }
    }
    Some((cu, cv, c0))
}

fn contains_subexpr(expr: &Expr, target: &Expr) -> bool {
    expr == target || expr.any_child(|c| contains_subexpr(c, target))
}
