//! Independent verifier for Family D2 (abs/Chebyshev): coercive quadratic +
//! linear `abs` sum optimization and Chebyshev minimax.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{Confidence, Expr, FuncKind, RelOp, Step, SymbolId, VerifyFailure};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;

use super::super::interval_roots::compare_surds;
use super::super::obligations::VerificationContext;
use super::v43_param_ext_verify_match::verify_param_oracle;
use super::v43_param_ext_verify_opt::{v_eval_q, v_pick_ext};
pub(super) use super::v43_param_ext_verify_opt_vieta::v_vieta_ext_expected;
use super::v43_param_ext_verify_util::{
    v_as_rat, v_certified_roots, v_func_args, v_mp_to_uni, v_rel_holds,
};

#[allow(clippy::too_many_arguments)]
pub(super) fn v_verify_coercive_abs_quad(
    ctx: &VerificationContext<'_>,
    step: &Step,
    is_min: bool,
    var: &SymbolId,
    param: &SymbolId,
    body: &Expr,
    op: RelOp,
    bound: &UniPoly,
) -> Option<Result<Confidence, VerifyFailure>> {
    let (c2, c1, c0, abs_t) = v_parse_abs_quad(body, var, param)?;
    if (is_min && !c2.is_positive()) || (!is_min && !c2.is_negative()) || abs_t.is_empty() {
        return None;
    }
    let crit_polys = v_abs_quad_crit_polys(&c2, &c1, &c0, &abs_t, bound)?;
    Some(verify_param_oracle(
        ctx,
        step,
        param,
        false,
        &crit_polys,
        &[],
        |p| {
            let val = v_eval_abs_quad_opt(&c2, &c1, &c0, &abs_t, p, is_min)?;
            let bv = bound.eval_surd(p).ok()?;
            Some(v_rel_holds(op, compare_surds(&val, &bv)?))
        },
    ))
}

fn v_abs_quad_crit_polys(
    c2: &Rat,
    c1: &UniPoly,
    c0: &UniPoly,
    abs_t: &[(Rat, UniPoly)],
    bound: &UniPoly,
) -> Option<Vec<UniPoly>> {
    let bks: Vec<UniPoly> = abs_t
        .iter()
        .map(|(_, s)| s.checked_neg().ok())
        .collect::<Option<Vec<_>>>()?;
    let mut crit_polys = Vec::new();
    for i in 0..bks.len() {
        for j in (i + 1)..bks.len() {
            crit_polys.push(bks[i].checked_sub(&bks[j]).ok()?);
        }
    }
    let c2_u = UniPoly::constant(c2.clone());
    let two_c2 = c2.checked_mul(&Rat::from_i64(2)).ok()?;
    let four_c2 = c2.checked_mul(&Rat::from_i64(4)).ok()?;
    for mask in 0..(1usize << abs_t.len()) {
        let mut bp = c1.clone();
        let mut cp = c0.clone();
        for (i, (w, s)) in abs_t.iter().enumerate() {
            let sw = if (mask >> i) & 1 == 1 {
                w.clone()
            } else {
                w.neg_val()
            };
            bp = bp.checked_add(&UniPoly::constant(sw.clone())).ok()?;
            cp = cp.checked_add(&s.checked_scale(&sw).ok()?).ok()?;
        }
        crit_polys.push(
            cp.checked_sub(bound)
                .ok()?
                .checked_scale(&four_c2)
                .ok()?
                .checked_sub(&bp.checked_mul(&bp).ok()?)
                .ok()?,
        );
        for bk in &bks {
            crit_polys.push(bk.checked_scale(&two_c2).ok()?.checked_add(&bp).ok()?);
            crit_polys.push(v_eval_q(&c2_u, &bp, &cp, bk)?.checked_sub(bound).ok()?);
        }
    }
    Some(crit_polys)
}

type AbsQuadSpec = (Rat, UniPoly, UniPoly, Vec<(Rat, UniPoly)>);

fn v_parse_abs_quad(body: &Expr, var: &SymbolId, param: &SymbolId) -> Option<AbsQuadSpec> {
    let terms = match body {
        Expr::Add(xs) => xs.as_slice(),
        other => core::slice::from_ref(other),
    };
    let mut psum = MultiPoly::zero();
    let mut abs_t = Vec::new();
    for t in terms {
        if let Some((w, s)) = v_lin_abs(t, var, param) {
            abs_t.push((w, s));
        } else {
            psum = psum.checked_add(&MultiPoly::from_expr(t).ok()??).ok()?;
        }
    }
    if abs_t.len() > 3 || psum.degree_in(var) != 2 {
        return None;
    }
    let cs = psum.coeffs_in(var);
    let c2 = cs.get(&2)?.as_constant()?.clone();
    let c1 = v_mp_to_uni(cs.get(&1).unwrap_or(&MultiPoly::zero()), param)?;
    let c0 = v_mp_to_uni(cs.get(&0).unwrap_or(&MultiPoly::zero()), param)?;
    Some((c2, c1, c0, abs_t))
}

fn v_lin_abs(t: &Expr, var: &SymbolId, param: &SymbolId) -> Option<(Rat, UniPoly)> {
    let (sc, inner) = match t {
        Expr::Func(FuncKind::Abs, a) if a.len() == 1 => (Rat::one(), &a[0]),
        Expr::Mul(xs) if xs.len() == 2 => {
            match (v_as_rat(&xs[0]), &xs[1], &xs[0], v_as_rat(&xs[1])) {
                (Some(c), Expr::Func(FuncKind::Abs, a), _, _) if a.len() == 1 => (c, &a[0]),
                (_, _, Expr::Func(FuncKind::Abs, a), Some(c)) if a.len() == 1 => (c, &a[0]),
                _ => return None,
            }
        }
        _ => return None,
    };
    let mp = MultiPoly::from_expr(inner).ok()??;
    if mp.degree_in(var) != 1 {
        return None;
    }
    let cs = mp.coeffs_in(var);
    let u = cs.get(&1)?.as_constant()?.clone();
    let v = v_mp_to_uni(cs.get(&0).unwrap_or(&MultiPoly::zero()), param)?;
    Some((
        sc.checked_mul(&u.abs()).ok()?,
        v.checked_scale(&u.checked_recip().ok()?).ok()?,
    ))
}

fn v_eval_abs_quad_opt(
    c2: &Rat,
    c1: &UniPoly,
    c0: &UniPoly,
    abs_t: &[(Rat, UniPoly)],
    p: &QuadSurd,
    is_min: bool,
) -> Option<QuadSurd> {
    let b0 = c1.eval_surd(p).ok()?;
    let c0v = c0.eval_surd(p).ok()?;
    let c2s = QuadSurd::from_rat(c2);
    let two_c2 = QuadSurd::from_rat(&c2.checked_mul(&Rat::from_i64(2)).ok()?);
    let mut terms = Vec::with_capacity(abs_t.len());
    let mut bks = Vec::with_capacity(abs_t.len());
    for (w, s) in abs_t {
        let sv = s.eval_surd(p).ok()?;
        bks.push(QuadSurd::from_rat(&Rat::zero()).checked_sub(&sv).ok()?);
        terms.push((QuadSurd::from_rat(w), sv));
    }
    let mut cands: Vec<QuadSurd> = bks
        .iter()
        .map(|bk| v_eval_abs_quad_at(&c2s, &b0, &c0v, &terms, bk))
        .collect::<Option<Vec<_>>>()?;
    for mask in 0..(1usize << abs_t.len()) {
        let mut bp = b0.clone();
        for (i, (w, _)) in terms.iter().enumerate() {
            bp = if (mask >> i) & 1 == 1 {
                bp.checked_add(w).ok()?
            } else {
                bp.checked_sub(w).ok()?
            };
        }
        let v = QuadSurd::from_rat(&Rat::zero())
            .checked_sub(&bp)
            .ok()?
            .checked_div(&two_c2)
            .ok()?;
        cands.push(v_eval_abs_quad_at(&c2s, &b0, &c0v, &terms, &v)?);
    }
    v_pick_ext(&cands, is_min)
}

fn v_eval_abs_quad_at(
    c2s: &QuadSurd,
    b0: &QuadSurd,
    c0v: &QuadSurd,
    terms: &[(QuadSurd, QuadSurd)],
    x: &QuadSurd,
) -> Option<QuadSurd> {
    let mut tot = c2s
        .checked_mul(&x.checked_mul(x).ok()?)
        .ok()?
        .checked_add(&b0.checked_mul(x).ok()?)
        .ok()?
        .checked_add(c0v)
        .ok()?;
    for (w, sv) in terms {
        let d = x.checked_add(sv).ok()?;
        let ad = if d.sign_real().ok()? == Ordering::Less {
            QuadSurd::from_rat(&Rat::zero()).checked_sub(&d).ok()?
        } else {
            d
        };
        tot = tot.checked_add(&w.checked_mul(&ad).ok()?).ok()?;
    }
    Some(tot)
}

pub(super) fn v_chebyshev_expected(input: &Expr) -> Option<Expr> {
    let (is_arg, s, fx, lo, hi) = v_parse_chebyshev(input)?;
    let (lo_s, hi_s) = (QuadSurd::from_rat(&lo), QuadSurd::from_rat(&hi));
    let mut vals = vec![fx.eval_surd(&lo_s).ok()?, fx.eval_surd(&hi_s).ok()?];
    for r in v_certified_roots(&fx.derivative().ok()?)? {
        if compare_surds(&r, &lo_s)? != Ordering::Less
            && compare_surds(&r, &hi_s)? != Ordering::Greater
        {
            vals.push(fx.eval_surd(&r).ok()?);
        }
    }
    let (mn, mx) = (v_pick_ext(&vals, true)?, v_pick_ext(&vals, false)?);
    let ans = if is_arg {
        QuadSurd::from_rat(&Rat::zero())
            .checked_sub(&mn.checked_add(&mx).ok()?)
            .ok()?
            .checked_div(&QuadSurd::from_rat(&s.checked_mul(&Rat::from_i64(2)).ok()?))
            .ok()?
    } else {
        mx.checked_sub(&mn)
            .ok()?
            .checked_div(&QuadSurd::from_rat(&Rat::from_i64(2)))
            .ok()?
    };
    Some(ans.to_expr())
}

fn v_parse_chebyshev(input: &Expr) -> Option<(bool, Rat, UniPoly, Rat, Rat)> {
    let (is_arg, args) = match (
        v_func_args(input, "opt_argmin", 2),
        v_func_args(input, "opt_min", 2),
    ) {
        (Some(a), None) => (true, a),
        (None, Some(a)) => (false, a),
        _ => return None,
    };
    let a_sym = match &args[0] {
        Expr::Symbol(s) => s.clone(),
        other => match v_func_args(other, "set_in", 2)? {
            [Expr::Symbol(s), r] if v_func_args(r, "set_R", 1).is_some() => s.clone(),
            _ => return None,
        },
    };
    let [xb, Expr::Func(FuncKind::Abs, aa)] = v_func_args(&args[1], "opt_max", 2)? else {
        return None;
    };
    let [inside] = aa.as_slice() else {
        return None;
    };
    let (xs, lo, hi) = v_parse_const_iv(xb)?;
    let mp = MultiPoly::from_expr(inside).ok()??;
    if mp.degree_in(&a_sym) != 1 {
        return None;
    }
    let cs = mp.coeffs_in(&a_sym);
    let s = cs.get(&1)?.as_constant()?.clone();
    let fx = UniPoly::from_expr(
        &cs.get(&0)
            .cloned()
            .unwrap_or_else(MultiPoly::zero)
            .to_expr(),
        &xs,
    )
    .ok()??;
    Some((is_arg, s, fx, lo, hi))
}

fn v_parse_const_iv(b: &Expr) -> Option<(SymbolId, Rat, Rat)> {
    if let Some([Expr::Symbol(x), iv]) = v_func_args(b, "set_in", 2)
        && let Some([l, r]) = v_func_args(iv, "interval_cc", 2)
    {
        let (lr, rr) = (v_as_rat(l)?, v_as_rat(r)?);
        return (lr <= rr).then(|| (x.clone(), lr, rr));
    }
    if let Expr::Rel(RelOp::Le, lhs, r) = b
        && let Expr::Rel(RelOp::Le, l, mid) = lhs.as_ref()
        && let Expr::Symbol(x) = mid.as_ref()
    {
        let (lr, rr) = (v_as_rat(l)?, v_as_rat(r)?);
        return (lr <= rr).then(|| (x.clone(), lr, rr));
    }
    if let Expr::Rel(RelOp::Le, l, rhs) = b
        && let Expr::Rel(RelOp::Le, mid, r) = rhs.as_ref()
        && let Expr::Symbol(x) = mid.as_ref()
    {
        let (lr, rr) = (v_as_rat(l)?, v_as_rat(r)?);
        return (lr <= rr).then(|| (x.clone(), lr, rr));
    }
    None
}
