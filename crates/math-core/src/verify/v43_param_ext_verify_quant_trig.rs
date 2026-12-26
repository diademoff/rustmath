//! Independent verifier for Family D3 Part 5a: higher-degree & Weierstrass
//! trigonometric `iff_rel` queries.
#![forbid(unsafe_code)]

use crate::ast::{Confidence, Expr, FuncKind, RelOp, Step, SymbolId, VerifyFailure};
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::rational::extract_multivar_rational;
use crate::poly::unipoly::UniPoly;

use super::super::obligations::VerificationContext;
use super::super::sturm::real_root_count_in;
use super::v43_param_ext_verify_match::verify_param_oracle;
use super::v43_param_ext_verify_util::{
    v_as_i64, v_certified_roots, v_diff_expr, v_func_args, v_mp_to_uni, v_polys_same_real_roots,
};

pub(super) fn check_step(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Option<Result<Confidence, VerifyFailure>> {
    verify_trig_iff_higher(ctx, step)
        .or_else(|| verify_trig_iff_weierstrass(ctx, step))
        .or_else(|| super::v43_param_ext_verify_quant_trig_card::verify_trig_card3(ctx, step))
}

fn verify_trig_iff_higher(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Option<Result<Confidence, VerifyFailure>> {
    let (x, param, d1, d2) = v_unwrap_trig_iff(ctx.original_problem)?;
    let ss = SymbolId::new("__vts");
    let (p1, p2) = (v_sin_poly(&d1, &x, &ss)?, v_sin_poly(&d2, &x, &ss)?);
    let c1_0 = p1
        .coeffs_in(&ss)
        .get(&0)
        .cloned()
        .unwrap_or_else(MultiPoly::zero);
    let c2_0 = p2
        .coeffs_in(&ss)
        .get(&0)
        .cloned()
        .unwrap_or_else(MultiPoly::zero);
    let cand_p = if c1_0.is_zero() && !c2_0.is_zero() {
        v_mp_to_uni(&c2_0, &param)?
    } else if c2_0.is_zero() && !c1_0.is_zero() {
        v_mp_to_uni(&c1_0, &param)?
    } else {
        return None;
    };
    Some(verify_param_oracle(
        ctx,
        step,
        &param,
        false,
        core::slice::from_ref(&cand_p),
        &[],
        |pv| {
            if !cand_p.eval_surd(pv).ok()?.is_zero() {
                return Some(false);
            }
            if !pv.b().is_zero() {
                return None;
            }
            let u1 = v_mp_to_uni(
                &p1.substitute_var(&param, &MultiPoly::constant(pv.a().clone()))
                    .ok()?,
                &ss,
            )?;
            let u2 = v_mp_to_uni(
                &p2.substitute_var(&param, &MultiPoly::constant(pv.a().clone()))
                    .ok()?,
                &ss,
            )?;
            v_same_roots_unit(&u1, &u2)
        },
    ))
}

fn verify_trig_iff_weierstrass(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Option<Result<Confidence, VerifyFailure>> {
    let (x, param, d1, d2) = v_unwrap_trig_iff(ctx.original_problem)?;
    let ts = SymbolId::new("__vwt");
    let (q1, pi1) = v_weierstrass_poly(&d1, &x, &ts, &param)?;
    let (q2, pi2) = v_weierstrass_poly(&d2, &x, &ts, &param)?;
    let cand_p = v_weierstrass_cand_poly(&q1, &q2, &ts, &param)
        .or_else(|| v_weierstrass_cand_poly(&q2, &q1, &ts, &param))?;
    Some(verify_param_oracle(
        ctx,
        step,
        &param,
        false,
        core::slice::from_ref(&cand_p),
        &[],
        |pv| {
            if !cand_p.eval_surd(pv).ok()?.is_zero() {
                return Some(false);
            }
            if !pv.b().is_zero() {
                return None;
            }
            if pi1.eval_rat(pv.a()).ok()?.is_zero() != pi2.eval_rat(pv.a()).ok()?.is_zero() {
                return Some(false);
            }
            let u1 = v_mp_to_uni(
                &q1.substitute_var(&param, &MultiPoly::constant(pv.a().clone()))
                    .ok()?,
                &ts,
            )?;
            let u2 = v_mp_to_uni(
                &q2.substitute_var(&param, &MultiPoly::constant(pv.a().clone()))
                    .ok()?,
                &ts,
            )?;
            v_polys_same_real_roots(&u1, &u2)
        },
    ))
}

fn v_unwrap_trig_iff(input: &Expr) -> Option<(SymbolId, SymbolId, Expr, Expr)> {
    let (x, inner) = match v_func_args(input, "forall_rel", 2) {
        Some([Expr::Symbol(v), b]) => (v.clone(), b),
        Some([b, body]) => match v_func_args(b, "set_in", 2)? {
            [Expr::Symbol(v), r] if v_func_args(r, "set_R", 1).is_some() => (v.clone(), body),
            _ => return None,
        },
        _ => (SymbolId::new("x"), input),
    };
    let [Expr::Rel(RelOp::Eq, l1, r1), Expr::Rel(RelOp::Eq, l2, r2)] =
        v_func_args(inner, "iff_rel", 2)?
    else {
        return None;
    };
    let (d1, d2) = (v_diff_expr(l1, r1), v_diff_expr(l2, r2));
    let mut syms = d1.free_symbols();
    syms.extend(d2.free_symbols());
    syms.remove(&x);
    if syms.len() != 1 {
        return None;
    }
    Some((x, syms.into_iter().next()?, d1, d2))
}

fn v_weierstrass_poly(
    expr: &Expr,
    x: &SymbolId,
    ts: &SymbolId,
    param: &SymbolId,
) -> Option<(MultiPoly, UniPoly)> {
    let rw = v_rw_weierstrass(expr, x, ts)?;
    if rw.free_symbols().contains(x) {
        return None;
    }
    let (num, den) = extract_multivar_rational(&rw).ok()??;
    if den.degree_in(param) > 0 {
        return None;
    }
    let mut d_rem = UniPoly::from_expr(&den.to_expr(), ts).ok()??;
    let one_pt2 = UniPoly::from_coeffs(vec![Rat::one(), Rat::zero(), Rat::one()]).ok()?;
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
    let pi_u = UniPoly::from_expr(&v_eval_at_pi(expr, x)?, param).ok()??;
    Some((num, pi_u))
}

fn v_rw_weierstrass(expr: &Expr, x: &SymbolId, ts: &SymbolId) -> Option<Expr> {
    if !expr.free_symbols().contains(x) {
        return Some(expr.clone());
    }
    let t = Expr::Symbol(ts.clone());
    let t2 = Expr::pow(t.clone(), Expr::int(2));
    let den = Expr::add(vec![Expr::int(1), t2.clone()]);
    let sin_x = Expr::mul(vec![Expr::int(2), t, Expr::pow(den.clone(), Expr::int(-1))]);
    let cos_x = Expr::mul(vec![
        Expr::add(vec![Expr::int(1), Expr::mul(vec![Expr::int(-1), t2])]),
        Expr::pow(den, Expr::int(-1)),
    ]);
    match expr {
        Expr::Func(FuncKind::Sin, a) if a.as_slice() == [Expr::Symbol(x.clone())] => Some(sin_x),
        Expr::Func(FuncKind::Cos, a) if a.as_slice() == [Expr::Symbol(x.clone())] => Some(cos_x),
        Expr::Func(FuncKind::Sin, a) if v_is_2x(a, x) => {
            Some(Expr::mul(vec![Expr::int(2), sin_x, cos_x]))
        }
        Expr::Func(FuncKind::Cos, a) if v_is_2x(a, x) => Some(Expr::add(vec![
            Expr::mul(vec![Expr::int(2), Expr::pow(cos_x, Expr::int(2))]),
            Expr::int(-1),
        ])),
        Expr::Add(xs) => Some(Expr::add(
            xs.iter()
                .map(|i| v_rw_weierstrass(i, x, ts))
                .collect::<Option<Vec<_>>>()?,
        )),
        Expr::Mul(xs) => Some(Expr::mul(
            xs.iter()
                .map(|i| v_rw_weierstrass(i, x, ts))
                .collect::<Option<Vec<_>>>()?,
        )),
        Expr::Pow(b, e) if !e.free_symbols().contains(x) => {
            Some(Expr::pow(v_rw_weierstrass(b, x, ts)?, e.as_ref().clone()))
        }
        _ => None,
    }
}

fn v_eval_at_pi(expr: &Expr, x: &SymbolId) -> Option<Expr> {
    if !expr.free_symbols().contains(x) {
        return Some(expr.clone());
    }
    match expr {
        Expr::Func(FuncKind::Sin, a)
            if a.as_slice() == [Expr::Symbol(x.clone())] || v_is_2x(a, x) =>
        {
            Some(Expr::int(0))
        }
        Expr::Func(FuncKind::Cos, a) if a.as_slice() == [Expr::Symbol(x.clone())] => {
            Some(Expr::int(-1))
        }
        Expr::Func(FuncKind::Cos, a) if v_is_2x(a, x) => Some(Expr::int(1)),
        Expr::Add(xs) => Some(Expr::add(
            xs.iter()
                .map(|i| v_eval_at_pi(i, x))
                .collect::<Option<Vec<_>>>()?,
        )),
        Expr::Mul(xs) => Some(Expr::mul(
            xs.iter()
                .map(|i| v_eval_at_pi(i, x))
                .collect::<Option<Vec<_>>>()?,
        )),
        Expr::Pow(b, e) if !e.free_symbols().contains(x) => {
            Some(Expr::pow(v_eval_at_pi(b, x)?, e.as_ref().clone()))
        }
        _ => None,
    }
}

fn v_is_2x(a: &[Expr], x: &SymbolId) -> bool {
    a.len() == 1
        && UniPoly::from_expr(&a[0], x)
            .ok()
            .flatten()
            .is_some_and(|u| {
                u.degree() == Some(1) && u.coeff(0).is_zero() && u.coeff(1) == Rat::from_i64(2)
            })
}

fn v_weierstrass_cand_poly(
    q_src: &MultiPoly,
    q_dst: &MultiPoly,
    ts: &SymbolId,
    param: &SymbolId,
) -> Option<UniPoly> {
    let mut g: Option<UniPoly> = None;
    for (_, coeff_mp) in q_src.coeffs_in(param) {
        let u = v_mp_to_uni(&coeff_mp, ts)?;
        g = Some(match g {
            None => u,
            Some(prev) => prev.checked_gcd(&u).ok()?,
        });
    }
    let common = g?;
    if common.degree().is_none_or(|d| d == 0) {
        return None;
    }
    let t_roots = v_certified_roots(&common)?;
    let t0 = t_roots.first()?;
    let (mut r0, mut r1) = (UniPoly::zero(), UniPoly::zero());
    for (da, ct) in q_dst.coeffs_in(param) {
        let val = v_mp_to_uni(&ct, ts)?.eval_surd(t0).ok()?;
        let (mut v0, mut v1) = (
            vec![Rat::zero(); da as usize + 1],
            vec![Rat::zero(); da as usize + 1],
        );
        v0[da as usize] = val.a().clone();
        v1[da as usize] = val.b().clone();
        r0 = r0.checked_add(&UniPoly::from_coeffs(v0).ok()?).ok()?;
        r1 = r1.checked_add(&UniPoly::from_coeffs(v1).ok()?).ok()?;
    }
    let norm = if r1.is_zero() {
        r0
    } else {
        r0.checked_mul(&r0)
            .ok()?
            .checked_sub(
                &r1.checked_mul(&r1)
                    .ok()?
                    .checked_scale(&Rat::from_int(t0.d().clone()))
                    .ok()?,
            )
            .ok()?
    };
    (!norm.is_zero()).then_some(norm)
}

pub(super) fn v_sin_poly(e: &Expr, x: &SymbolId, ss: &SymbolId) -> Option<MultiPoly> {
    let rw = v_trig_to_sin(e, x, ss)?;
    if rw.free_symbols().contains(x) {
        return None;
    }
    MultiPoly::from_expr(&rw).ok()?
}

fn v_trig_to_sin(e: &Expr, x: &SymbolId, ss: &SymbolId) -> Option<Expr> {
    if !e.free_symbols().contains(x) {
        return Some(e.clone());
    }
    let s = Expr::Symbol(ss.clone());
    let s2 = Expr::pow(s.clone(), Expr::int(2));
    match e {
        Expr::Func(FuncKind::Sin, a) if a.as_slice() == [Expr::Symbol(x.clone())] => Some(s),
        Expr::Func(FuncKind::Cos, a) if v_is_2x(a, x) => Some(Expr::add(vec![
            Expr::int(1),
            Expr::mul(vec![Expr::int(-2), s2]),
        ])),
        Expr::Pow(b, p) => {
            if v_as_i64(p) == Some(2)
                && let Expr::Func(FuncKind::Cos, a) = b.as_ref()
                && a.as_slice() == [Expr::Symbol(x.clone())]
            {
                return Some(Expr::add(vec![
                    Expr::int(1),
                    Expr::mul(vec![Expr::int(-1), s2]),
                ]));
            }
            Some(Expr::pow(v_trig_to_sin(b, x, ss)?, p.as_ref().clone()))
        }
        Expr::Add(xs) => Some(Expr::add(
            xs.iter()
                .map(|i| v_trig_to_sin(i, x, ss))
                .collect::<Option<Vec<_>>>()?,
        )),
        Expr::Mul(xs) => Some(Expr::mul(
            xs.iter()
                .map(|i| v_trig_to_sin(i, x, ss))
                .collect::<Option<Vec<_>>>()?,
        )),
        _ => None,
    }
}

fn v_same_roots_unit(u1: &UniPoly, u2: &UniPoly) -> Option<bool> {
    let g = u1.checked_gcd(u2).ok()?;
    let (q1, _) = u1.checked_div_rem(&g).ok()?;
    let (q2, _) = u2.checked_div_rem(&g).ok()?;
    let (lo, hi) = (Rat::from_i64(-1), Rat::one());
    for q in [&q1, &q2] {
        let mut st = q.clone();
        while st.degree().is_some_and(|d| d >= 1) {
            let cg = st.checked_gcd(&g).ok()?;
            if cg.degree().is_none_or(|d| d == 0) {
                break;
            }
            st = st.checked_div_rem(&cg).ok()?.0;
        }
        if st.is_zero()
            || st.eval_rat(&lo).ok()?.is_zero()
            || st.eval_rat(&hi).ok()?.is_zero()
            || real_root_count_in(&st, &lo, &hi).ok()? > 0
        {
            return Some(false);
        }
    }
    Some(true)
}
