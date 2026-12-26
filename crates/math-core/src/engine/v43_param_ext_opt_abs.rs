//! Family D2 (abs/Chebyshev): Coercive quadratic + linear `abs` sum optimization
//! and Chebyshev minimax over compact intervals.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{Expr, FuncKind, Interval, RelOp, SymbolId};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;

use super::v43_param_ext_build::assemble_intervals;
use super::v43_param_ext_opt::{eval_quad_poly, pick_extremum};
pub(super) use super::v43_param_ext_opt_vieta::try_vieta_opt_ext;
use super::v43_param_ext_util::{
    as_rat, certified_uni_roots, clean_expr, func_call_args, mp_to_uni, rel_holds, sort_surds,
    surd_cell_samples,
};

/// Solves coercive `opt_min/max(x in R, c2*x^2 + c1(a)*x + c0(a) + sum w_i*|x - b_i(a)|) op bound(a)`.
pub(super) fn solve_coercive_abs_quad_opt(
    is_min: bool,
    var: &SymbolId,
    param: &SymbolId,
    body: &Expr,
    op: RelOp,
    bound: &UniPoly,
) -> Option<Vec<Interval>> {
    let (c2, c1, c0, abs_terms) = parse_coercive_abs_quad(body, var, param)?;
    if (is_min && !c2.is_positive()) || (!is_min && !c2.is_negative()) || abs_terms.is_empty() {
        return None;
    }
    let crit = abs_quad_crit(&c2, &c1, &c0, &abs_terms, bound)?;
    let probes = surd_cell_samples(&crit)?;
    let eval_at = |p: &QuadSurd| -> Option<bool> {
        let val = eval_abs_quad_opt(&c2, &c1, &c0, &abs_terms, p, is_min)?;
        let bv = bound.eval_surd(p).ok()?;
        Some(rel_holds(op, val.cmp_real(&bv).ok()?))
    };
    let open_h = probes.iter().map(eval_at).collect::<Option<Vec<_>>>()?;
    let pt_h = crit.iter().map(eval_at).collect::<Option<Vec<_>>>()?;
    assemble_intervals(&crit, &open_h, &pt_h)
}

type CoerciveAbsQuad = (Rat, UniPoly, UniPoly, Vec<(Rat, UniPoly)>);

fn parse_coercive_abs_quad(
    body: &Expr,
    var: &SymbolId,
    param: &SymbolId,
) -> Option<CoerciveAbsQuad> {
    let terms = match body {
        Expr::Add(xs) => xs.as_slice(),
        other => core::slice::from_ref(other),
    };
    let mut poly_sum = MultiPoly::zero();
    let mut abs_terms = Vec::new();
    for t in terms {
        if let Some((w, shift)) = extract_linear_abs_term(t, var, param) {
            abs_terms.push((w, shift));
        } else {
            let mp = MultiPoly::from_expr(t).ok()??;
            poly_sum = poly_sum.checked_add(&mp).ok()?;
        }
    }
    if abs_terms.len() > 3 || poly_sum.degree_in(var) != 2 {
        return None;
    }
    let cs = poly_sum.coeffs_in(var);
    let c2 = cs.get(&2)?.as_constant()?.clone();
    let c1 = mp_to_uni(cs.get(&1).unwrap_or(&MultiPoly::zero()), param)?;
    let c0 = mp_to_uni(cs.get(&0).unwrap_or(&MultiPoly::zero()), param)?;
    Some((c2, c1, c0, abs_terms))
}

fn extract_linear_abs_term(
    term: &Expr,
    var: &SymbolId,
    param: &SymbolId,
) -> Option<(Rat, UniPoly)> {
    let (scale, inner) = match term {
        Expr::Func(FuncKind::Abs, a) if a.len() == 1 => (Rat::one(), &a[0]),
        Expr::Mul(xs) if xs.len() == 2 => match (as_rat(&xs[0]), &xs[1], &xs[0], as_rat(&xs[1])) {
            (Some(c), Expr::Func(FuncKind::Abs, a), _, _)
            | (_, _, Expr::Func(FuncKind::Abs, a), Some(c))
                if a.len() == 1 =>
            {
                (c, &a[0])
            }
            _ => return None,
        },
        _ => return None,
    };
    let mp = MultiPoly::from_expr(inner).ok()??;
    if mp.degree_in(var) != 1 {
        return None;
    }
    let cs = mp.coeffs_in(var);
    let u = cs.get(&1)?.as_constant()?.clone();
    let v = mp_to_uni(cs.get(&0).unwrap_or(&MultiPoly::zero()), param)?;
    Some((
        scale.checked_mul(&u.abs()).ok()?,
        v.checked_scale(&u.checked_recip().ok()?).ok()?,
    ))
}

fn abs_quad_crit(
    c2: &Rat,
    c1: &UniPoly,
    c0: &UniPoly,
    abs_terms: &[(Rat, UniPoly)],
    bound: &UniPoly,
) -> Option<Vec<QuadSurd>> {
    let breaks: Vec<UniPoly> = abs_terms
        .iter()
        .map(|(_, s)| s.checked_neg().ok())
        .collect::<Option<Vec<_>>>()?;
    let mut polys = Vec::new();
    for i in 0..breaks.len() {
        for j in (i + 1)..breaks.len() {
            polys.push(breaks[i].checked_sub(&breaks[j]).ok()?);
        }
    }
    for mask in 0..(1usize << abs_terms.len()) {
        push_abs_mask_crit(c2, c1, c0, abs_terms, &breaks, bound, mask, &mut polys)?;
    }
    let mut crit = Vec::new();
    for p in &polys {
        crit.extend(certified_uni_roots(p)?);
    }
    sort_surds(crit)
}

#[allow(clippy::too_many_arguments)]
fn push_abs_mask_crit(
    c2: &Rat,
    c1: &UniPoly,
    c0: &UniPoly,
    abs_terms: &[(Rat, UniPoly)],
    breaks: &[UniPoly],
    bound: &UniPoly,
    mask: usize,
    polys: &mut Vec<UniPoly>,
) -> Option<()> {
    let mut b_p = c1.clone();
    let mut c_p = c0.clone();
    for (i, (w, s)) in abs_terms.iter().enumerate() {
        let sw = if (mask >> i) & 1 == 1 {
            w.clone()
        } else {
            w.neg_val()
        };
        b_p = b_p.checked_add(&UniPoly::constant(sw.clone())).ok()?;
        c_p = c_p.checked_add(&s.checked_scale(&sw).ok()?).ok()?;
    }
    let four_c2 = c2.checked_mul(&Rat::from_i64(4)).ok()?;
    let vert_eq = c_p
        .checked_sub(bound)
        .ok()?
        .checked_scale(&four_c2)
        .ok()?
        .checked_sub(&b_p.checked_mul(&b_p).ok()?)
        .ok()?;
    polys.push(vert_eq);
    let c2_u = UniPoly::constant(c2.clone());
    let two_c2 = c2.checked_mul(&Rat::from_i64(2)).ok()?;
    for bk in breaks {
        polys.push(bk.checked_scale(&two_c2).ok()?.checked_add(&b_p).ok()?);
        polys.push(
            eval_quad_poly(&c2_u, &b_p, &c_p, bk)?
                .checked_sub(bound)
                .ok()?,
        );
    }
    Some(())
}

fn eval_abs_quad_opt(
    c2: &Rat,
    c1: &UniPoly,
    c0: &UniPoly,
    abs_terms: &[(Rat, UniPoly)],
    p: &QuadSurd,
    is_min: bool,
) -> Option<QuadSurd> {
    let b0 = c1.eval_surd(p).ok()?;
    let c0v = c0.eval_surd(p).ok()?;
    let c2s = QuadSurd::from_rat(c2);
    let two_c2 = QuadSurd::from_rat(&c2.checked_mul(&Rat::from_i64(2)).ok()?);
    let mut bks = Vec::with_capacity(abs_terms.len());
    let mut eval_terms = Vec::with_capacity(abs_terms.len());
    for (w, s) in abs_terms {
        let sv = s.eval_surd(p).ok()?;
        bks.push(QuadSurd::from_rat(&Rat::zero()).checked_sub(&sv).ok()?);
        eval_terms.push((QuadSurd::from_rat(w), sv));
    }
    let mut cands = Vec::new();
    for bk in &bks {
        cands.push(eval_abs_quad_at(&c2s, &b0, &c0v, &eval_terms, bk)?);
    }
    for mask in 0..(1usize << abs_terms.len()) {
        let mut bp = b0.clone();
        for (i, (w, _)) in eval_terms.iter().enumerate() {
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
        cands.push(eval_abs_quad_at(&c2s, &b0, &c0v, &eval_terms, &v)?);
    }
    pick_extremum(&cands, is_min)
}

fn eval_abs_quad_at(
    c2s: &QuadSurd,
    b0: &QuadSurd,
    c0v: &QuadSurd,
    eval_terms: &[(QuadSurd, QuadSurd)],
    x: &QuadSurd,
) -> Option<QuadSurd> {
    let mut tot = c2s
        .checked_mul(&x.checked_mul(x).ok()?)
        .ok()?
        .checked_add(&b0.checked_mul(x).ok()?)
        .ok()?
        .checked_add(c0v)
        .ok()?;
    for (w, sv) in eval_terms {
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

/// Chebyshev minimax: `opt_argmin(a, opt_max(lo<=x<=hi, |f(x) + s*a|))` -> `-(M+m)/(2s)`.
pub(super) fn try_chebyshev_minimax(input: &Expr) -> Option<Expr> {
    let (is_arg, args) = match (
        func_call_args(input, "opt_argmin", 2),
        func_call_args(input, "opt_min", 2),
    ) {
        (Some(a), None) => (true, a),
        (None, Some(a)) => (false, a),
        _ => return None,
    };
    let a_sym = unwrap_real_sym(&args[0])?;
    let [x_bind, Expr::Func(FuncKind::Abs, abs_args)] = func_call_args(&args[1], "opt_max", 2)?
    else {
        return None;
    };
    let [inside] = abs_args.as_slice() else {
        return None;
    };
    let (x_sym, lo, hi) = parse_const_interval_binder(x_bind)?;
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
        &x_sym,
    )
    .ok()??;
    let (min_v, max_v) = poly_min_max_on_const_iv(&fx, &lo, &hi)?;
    let res = if is_arg {
        let two_s = QuadSurd::from_rat(&s.checked_mul(&Rat::from_i64(2)).ok()?);
        QuadSurd::from_rat(&Rat::zero())
            .checked_sub(&min_v.checked_add(&max_v).ok()?)
            .ok()?
            .checked_div(&two_s)
            .ok()?
    } else {
        max_v
            .checked_sub(&min_v)
            .ok()?
            .checked_div(&QuadSurd::from_rat(&Rat::from_i64(2)))
            .ok()?
    };
    Some(clean_expr(res.to_expr()))
}

fn unwrap_real_sym(e: &Expr) -> Option<SymbolId> {
    match e {
        Expr::Symbol(s) => Some(s.clone()),
        other => match func_call_args(other, "set_in", 2)? {
            [Expr::Symbol(s), r] if func_call_args(r, "set_R", 1).is_some() => Some(s.clone()),
            _ => None,
        },
    }
}

fn parse_const_interval_binder(binder: &Expr) -> Option<(SymbolId, Rat, Rat)> {
    if let Some([Expr::Symbol(x), iv]) = func_call_args(binder, "set_in", 2)
        && let Some([l, r]) = func_call_args(iv, "interval_cc", 2)
    {
        let (lr, rr) = (as_rat(l)?, as_rat(r)?);
        return (lr <= rr).then(|| (x.clone(), lr, rr));
    }
    if let Expr::Rel(RelOp::Le, lhs, r) = binder
        && let Expr::Rel(RelOp::Le, l, mid) = lhs.as_ref()
        && let Expr::Symbol(x) = mid.as_ref()
    {
        let (lr, rr) = (as_rat(l)?, as_rat(r)?);
        return (lr <= rr).then(|| (x.clone(), lr, rr));
    }
    if let Expr::Rel(RelOp::Le, l, rhs) = binder
        && let Expr::Rel(RelOp::Le, mid, r) = rhs.as_ref()
        && let Expr::Symbol(x) = mid.as_ref()
    {
        let (lr, rr) = (as_rat(l)?, as_rat(r)?);
        return (lr <= rr).then(|| (x.clone(), lr, rr));
    }
    None
}

fn poly_min_max_on_const_iv(fx: &UniPoly, lo: &Rat, hi: &Rat) -> Option<(QuadSurd, QuadSurd)> {
    let (lo_s, hi_s) = (QuadSurd::from_rat(lo), QuadSurd::from_rat(hi));
    let mut vals = vec![fx.eval_surd(&lo_s).ok()?, fx.eval_surd(&hi_s).ok()?];
    for r in certified_uni_roots(&fx.derivative().ok()?)? {
        if r.cmp_real(&lo_s).ok()? != Ordering::Less && r.cmp_real(&hi_s).ok()? != Ordering::Greater
        {
            vals.push(fx.eval_surd(&r).ok()?);
        }
    }
    Some((pick_extremum(&vals, true)?, pick_extremum(&vals, false)?))
}
