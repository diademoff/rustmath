//! Family D3 Part 5a: Higher-degree & Weierstrass trig `iff_rel` queries.
#![forbid(unsafe_code)]

use crate::ast::{Expr, FuncKind, Interval, RelOp, SymbolId};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::rational::extract_multivar_rational;
use crate::poly::unipoly::UniPoly;

use super::v43_param_ext_util::{
    as_i64, certified_uni_roots, clean_expr, diff_expr, func_call_args, mp_to_uni,
    polys_same_real_roots, sturm_roots_in_open,
};

pub(super) fn try_trig_quant_ext(
    input: &Expr,
    tv: Option<&SymbolId>,
) -> Option<(SymbolId, Vec<Interval>)> {
    try_trig_iff_higher(input, tv)
        .or_else(|| try_trig_iff_weierstrass(input, tv))
        .or_else(|| super::v43_param_ext_quant_trig_card::try_trig_card3_0_2pi(input, tv))
}

fn try_trig_iff_higher(input: &Expr, tv: Option<&SymbolId>) -> Option<(SymbolId, Vec<Interval>)> {
    let (x, param, d1, d2) = unwrap_trig_iff(input, tv)?;
    let s_sym = SymbolId::new("__tsin");
    let p1 = rewrite_pure_sin_poly(&d1, &x, &s_sym)?;
    let p2 = rewrite_pure_sin_poly(&d2, &x, &s_sym)?;
    let c1_0 = p1
        .coeffs_in(&s_sym)
        .get(&0)
        .cloned()
        .unwrap_or_else(MultiPoly::zero);
    let c2_0 = p2
        .coeffs_in(&s_sym)
        .get(&0)
        .cloned()
        .unwrap_or_else(MultiPoly::zero);
    let cand_poly = if c1_0.is_zero() && !c2_0.is_zero() {
        mp_to_uni(&c2_0, &param)?
    } else if c2_0.is_zero() && !c1_0.is_zero() {
        mp_to_uni(&c1_0, &param)?
    } else {
        return None;
    };
    let mut out = Vec::new();
    for av in certified_uni_roots(&cand_poly)? {
        if !av.b().is_zero() {
            return None;
        }
        let u1 = mp_to_uni(
            &p1.substitute_var(&param, &MultiPoly::constant(av.a().clone()))
                .ok()?,
            &s_sym,
        )?;
        let u2 = mp_to_uni(
            &p2.substitute_var(&param, &MultiPoly::constant(av.a().clone()))
                .ok()?,
            &s_sym,
        )?;
        if same_real_roots_on_unit(&u1, &u2)? {
            out.push(Interval::point(clean_expr(av.to_expr())));
        }
    }
    Some((param, out))
}

/// General polynomial-in-`(sin x, cos x, sin 2x, cos 2x)` `iff_rel` via Weierstrass `t = tan(x/2)`.
fn try_trig_iff_weierstrass(
    input: &Expr,
    tv: Option<&SymbolId>,
) -> Option<(SymbolId, Vec<Interval>)> {
    let (x, param, d1, d2) = unwrap_trig_iff(input, tv)?;
    let t_sym = SymbolId::new("__wt");
    let (q1, pi1) = weierstrass_poly(&d1, &x, &t_sym, &param)?;
    let (q2, pi2) = weierstrass_poly(&d2, &x, &t_sym, &param)?;
    let cands = weierstrass_iff_candidates(&q1, &q2, &t_sym, &param)
        .or_else(|| weierstrass_iff_candidates(&q2, &q1, &t_sym, &param))?;
    let mut out = Vec::new();
    for av in cands {
        if !av.b().is_zero() {
            return None;
        }
        let pi_eq = pi1.eval_rat(av.a()).ok()?.is_zero() == pi2.eval_rat(av.a()).ok()?.is_zero();
        if !pi_eq {
            continue;
        }
        let u1 = mp_to_uni(
            &q1.substitute_var(&param, &MultiPoly::constant(av.a().clone()))
                .ok()?,
            &t_sym,
        )?;
        let u2 = mp_to_uni(
            &q2.substitute_var(&param, &MultiPoly::constant(av.a().clone()))
                .ok()?,
            &t_sym,
        )?;
        if polys_same_real_roots(&u1, &u2)? {
            out.push(Interval::point(clean_expr(av.to_expr())));
        }
    }
    Some((param, out))
}

fn unwrap_trig_iff(
    input: &Expr,
    tv: Option<&SymbolId>,
) -> Option<(SymbolId, SymbolId, Expr, Expr)> {
    let (x, inner) = match func_call_args(input, "forall_rel", 2) {
        Some([Expr::Symbol(v), b]) => (v.clone(), b),
        Some([b, body]) => match func_call_args(b, "set_in", 2)? {
            [Expr::Symbol(v), r] if func_call_args(r, "set_R", 1).is_some() => (v.clone(), body),
            _ => return None,
        },
        _ => (SymbolId::new("x"), input),
    };
    let [Expr::Rel(RelOp::Eq, l1, r1), Expr::Rel(RelOp::Eq, l2, r2)] =
        func_call_args(inner, "iff_rel", 2)?
    else {
        return None;
    };
    let (d1, d2) = (diff_expr(l1, r1), diff_expr(l2, r2));
    let mut syms = d1.free_symbols();
    syms.extend(d2.free_symbols());
    syms.remove(&x);
    if syms.len() != 1 {
        return None;
    }
    let param = syms.into_iter().next()?;
    if tv.is_some_and(|t| t != &param) {
        return None;
    }
    Some((x, param, d1, d2))
}

fn weierstrass_poly(
    expr: &Expr,
    x: &SymbolId,
    t_sym: &SymbolId,
    param: &SymbolId,
) -> Option<(MultiPoly, UniPoly)> {
    let rw = rewrite_weierstrass_expr(expr, x, t_sym)?;
    if rw.free_symbols().contains(x) {
        return None;
    }
    let (num, den) = extract_multivar_rational(&rw).ok()??;
    if den.degree_in(param) > 0 {
        return None;
    }
    let den_u = UniPoly::from_expr(&den.to_expr(), t_sym).ok()??;
    let one_pt2 = UniPoly::from_coeffs(vec![Rat::one(), Rat::zero(), Rat::one()]).ok()?;
    let mut d_rem = den_u;
    while d_rem.degree().is_some_and(|d| d >= 2) {
        let (q, r) = d_rem.checked_div_rem(&one_pt2).ok()?;
        if !r.is_zero() {
            return None;
        }
        d_rem = q;
    }
    if d_rem.degree() != Some(0) {
        return None;
    }
    let pi_e = eval_trig_at_pi_expr(expr, x)?;
    let pi_u = UniPoly::from_expr(&pi_e, param).ok()??;
    Some((num, pi_u))
}

fn rewrite_weierstrass_expr(expr: &Expr, x: &SymbolId, t_sym: &SymbolId) -> Option<Expr> {
    if !expr.free_symbols().contains(x) {
        return Some(expr.clone());
    }
    let t = Expr::Symbol(t_sym.clone());
    let t2 = Expr::pow(t.clone(), Expr::int(2));
    let den = Expr::add(vec![Expr::int(1), t2.clone()]);
    let sin_x = Expr::mul(vec![
        Expr::int(2),
        t.clone(),
        Expr::pow(den.clone(), Expr::int(-1)),
    ]);
    let cos_x = Expr::mul(vec![
        Expr::add(vec![Expr::int(1), Expr::mul(vec![Expr::int(-1), t2])]),
        Expr::pow(den, Expr::int(-1)),
    ]);
    match expr {
        Expr::Func(FuncKind::Sin, a) if a.as_slice() == [Expr::Symbol(x.clone())] => Some(sin_x),
        Expr::Func(FuncKind::Cos, a) if a.as_slice() == [Expr::Symbol(x.clone())] => Some(cos_x),
        Expr::Func(FuncKind::Sin, a) if is_2x(a, x) => {
            Some(Expr::mul(vec![Expr::int(2), sin_x, cos_x]))
        }
        Expr::Func(FuncKind::Cos, a) if is_2x(a, x) => Some(Expr::add(vec![
            Expr::mul(vec![Expr::int(2), Expr::pow(cos_x, Expr::int(2))]),
            Expr::int(-1),
        ])),
        Expr::Add(xs) => Some(Expr::add(
            xs.iter()
                .map(|i| rewrite_weierstrass_expr(i, x, t_sym))
                .collect::<Option<Vec<_>>>()?,
        )),
        Expr::Mul(xs) => Some(Expr::mul(
            xs.iter()
                .map(|i| rewrite_weierstrass_expr(i, x, t_sym))
                .collect::<Option<Vec<_>>>()?,
        )),
        Expr::Pow(b, e) if !e.free_symbols().contains(x) => Some(Expr::pow(
            rewrite_weierstrass_expr(b, x, t_sym)?,
            e.as_ref().clone(),
        )),
        _ => None,
    }
}

fn eval_trig_at_pi_expr(expr: &Expr, x: &SymbolId) -> Option<Expr> {
    if !expr.free_symbols().contains(x) {
        return Some(expr.clone());
    }
    match expr {
        Expr::Func(FuncKind::Sin, a)
            if a.as_slice() == [Expr::Symbol(x.clone())] || is_2x(a, x) =>
        {
            Some(Expr::int(0))
        }
        Expr::Func(FuncKind::Cos, a) if a.as_slice() == [Expr::Symbol(x.clone())] => {
            Some(Expr::int(-1))
        }
        Expr::Func(FuncKind::Cos, a) if is_2x(a, x) => Some(Expr::int(1)),
        Expr::Add(xs) => Some(Expr::add(
            xs.iter()
                .map(|i| eval_trig_at_pi_expr(i, x))
                .collect::<Option<Vec<_>>>()?,
        )),
        Expr::Mul(xs) => Some(Expr::mul(
            xs.iter()
                .map(|i| eval_trig_at_pi_expr(i, x))
                .collect::<Option<Vec<_>>>()?,
        )),
        Expr::Pow(b, e) if !e.free_symbols().contains(x) => {
            Some(Expr::pow(eval_trig_at_pi_expr(b, x)?, e.as_ref().clone()))
        }
        _ => None,
    }
}

fn is_2x(args: &[Expr], x: &SymbolId) -> bool {
    args.len() == 1
        && UniPoly::from_expr(&args[0], x)
            .ok()
            .flatten()
            .is_some_and(|u| {
                u.degree() == Some(1) && u.coeff(0).is_zero() && u.coeff(1) == Rat::from_i64(2)
            })
}

/// Finds a parameter-free real root `t0` of `q_src` and extracts candidate `a` values where `q_dst(t0, a) = 0`.
fn weierstrass_iff_candidates(
    q_src: &MultiPoly,
    q_dst: &MultiPoly,
    t_sym: &SymbolId,
    param: &SymbolId,
) -> Option<Vec<QuadSurd>> {
    let mut g: Option<UniPoly> = None;
    for (_, coeff_mp) in q_src.coeffs_in(param) {
        let u = mp_to_uni(&coeff_mp, t_sym)?;
        g = Some(match g {
            None => u,
            Some(prev) => prev.checked_gcd(&u).ok()?,
        });
    }
    let common = g?;
    if common.degree().is_none_or(|d| d == 0) {
        return None;
    }
    let t_roots = certified_uni_roots(&common)?;
    let t0 = t_roots.first()?;
    let (r0, r1, d) = eval_mp_at_surd_in_param(q_dst, t_sym, t0, param)?;
    let norm = if r1.is_zero() {
        r0
    } else {
        r0.checked_mul(&r0)
            .ok()?
            .checked_sub(
                &r1.checked_mul(&r1)
                    .ok()?
                    .checked_scale(&Rat::from_int(d))
                    .ok()?,
            )
            .ok()?
    };
    if norm.is_zero() {
        return None;
    }
    certified_uni_roots(&norm)
}

/// Evaluates `mp(t0, a)` as `r0(a) + r1(a)*sqrt(d)` where `r0, r1 in Q[a]`.
fn eval_mp_at_surd_in_param(
    mp: &MultiPoly,
    t_sym: &SymbolId,
    t0: &QuadSurd,
    param: &SymbolId,
) -> Option<(UniPoly, UniPoly, crate::num::Int)> {
    let mut r0 = UniPoly::zero();
    let mut r1 = UniPoly::zero();
    let d = t0.d().clone();
    for (deg_a, coeff_t) in mp.coeffs_in(param) {
        let u = mp_to_uni(&coeff_t, t_sym)?;
        let val = u.eval_surd(t0).ok()?;
        let mut v0 = vec![Rat::zero(); deg_a as usize + 1];
        let mut v1 = vec![Rat::zero(); deg_a as usize + 1];
        v0[deg_a as usize] = val.a().clone();
        v1[deg_a as usize] = val.b().clone();
        r0 = r0.checked_add(&UniPoly::from_coeffs(v0).ok()?).ok()?;
        r1 = r1.checked_add(&UniPoly::from_coeffs(v1).ok()?).ok()?;
    }
    Some((r0, r1, d))
}

pub(super) fn rewrite_pure_sin_poly(
    expr: &Expr,
    x: &SymbolId,
    s_sym: &SymbolId,
) -> Option<MultiPoly> {
    let rw = rewrite_trig_to_sin_expr(expr, x, s_sym)?;
    if rw.free_symbols().contains(x) {
        return None;
    }
    MultiPoly::from_expr(&rw).ok()?
}

fn rewrite_trig_to_sin_expr(expr: &Expr, x: &SymbolId, s_sym: &SymbolId) -> Option<Expr> {
    if !expr.free_symbols().contains(x) {
        return Some(expr.clone());
    }
    let s = Expr::Symbol(s_sym.clone());
    let s2 = Expr::pow(s.clone(), Expr::int(2));
    match expr {
        Expr::Func(FuncKind::Sin, a) if a.as_slice() == [Expr::Symbol(x.clone())] => Some(s),
        Expr::Func(FuncKind::Cos, a) if is_2x(a, x) => Some(Expr::add(vec![
            Expr::int(1),
            Expr::mul(vec![Expr::int(-2), s2]),
        ])),
        Expr::Pow(b, e) => {
            if as_i64(e) == Some(2)
                && let Expr::Func(FuncKind::Cos, a) = b.as_ref()
                && a.as_slice() == [Expr::Symbol(x.clone())]
            {
                return Some(Expr::add(vec![
                    Expr::int(1),
                    Expr::mul(vec![Expr::int(-1), s2]),
                ]));
            }
            Some(Expr::pow(
                rewrite_trig_to_sin_expr(b, x, s_sym)?,
                e.as_ref().clone(),
            ))
        }
        Expr::Add(xs) => Some(Expr::add(
            xs.iter()
                .map(|i| rewrite_trig_to_sin_expr(i, x, s_sym))
                .collect::<Option<Vec<_>>>()?,
        )),
        Expr::Mul(xs) => Some(Expr::mul(
            xs.iter()
                .map(|i| rewrite_trig_to_sin_expr(i, x, s_sym))
                .collect::<Option<Vec<_>>>()?,
        )),
        _ => None,
    }
}

fn same_real_roots_on_unit(u1: &UniPoly, u2: &UniPoly) -> Option<bool> {
    let g = u1.checked_gcd(u2).ok()?;
    let (q1, _) = u1.checked_div_rem(&g).ok()?;
    let (q2, _) = u2.checked_div_rem(&g).ok()?;
    let (lo, hi) = (Rat::from_i64(-1), Rat::one());
    for q in [&q1, &q2] {
        let mut stripped = q.clone();
        while stripped.degree().is_some_and(|d| d >= 1) {
            let cg = stripped.checked_gcd(&g).ok()?;
            if cg.degree().is_none_or(|d| d == 0) {
                break;
            }
            stripped = stripped.checked_div_rem(&cg).ok()?.0;
        }
        if stripped.is_zero()
            || stripped.eval_rat(&lo).ok()?.is_zero()
            || stripped.eval_rat(&hi).ok()?.is_zero()
            || sturm_roots_in_open(&stripped, &lo, &hi)? > 0
        {
            return Some(false);
        }
    }
    Some(true)
}
