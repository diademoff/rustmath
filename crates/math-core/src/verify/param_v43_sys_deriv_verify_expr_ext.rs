//! Independent TCB verifier for extended `Answer::Expr` results:
//! Chebyshev minimax `opt_argmin` and Vieta root-expression optimization.
//!
//! Strict TCB boundary: independent polynomial, surd, and exact-eval verification only.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{Expr, FuncKind, RelOp, SymbolId};
use crate::canon::surd::QuadSurd;
use crate::num::{Int, Rat};
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;

use super::super::{exact_eval, interval_roots};
use super::expr::pick_opt_surd;
use super::num::{VRad, certified_tcb_roots, v_const_rat, v_int_to_rat, v_rat_to_expr};
use super::opt::v_compact_endpoints;
use super::parse::{v_func_args, v_parse_binder};
use super::roots::v_rational_rel_set;
use super::setop::{VRBound, VRealSet};
use super::subst::{v_eq_multipoly, v_replace_exact, v_subst};

pub(super) fn verify_chebyshev_opt(problem: &Expr, claimed: &Expr) -> bool {
    let Some(got) = exact_eval::constant_expr_value(claimed) else {
        return false;
    };
    let Some([ab, inner]) = v_func_args(problem, "opt_argmin", 2) else {
        return false;
    };
    let Some((a_sym, _)) = v_parse_binder(ab, None) else {
        return false;
    };
    let Some([xb, abs_e]) = v_func_args(inner, "opt_max", 2) else {
        return false;
    };
    let Some((x_sym, x_dom)) = v_parse_binder(xb, None) else {
        return false;
    };
    let Some((lo, hi)) = v_compact_endpoints(&x_dom) else {
        return false;
    };
    let Some((g_e, c_a)) = v_chebyshev_linear_split(abs_e, &a_sym) else {
        return false;
    };
    let Some((mn, mx)) = v_g_minmax(&g_e, &x_sym, &lo, &hi) else {
        return false;
    };
    let Ok(avg) = mn
        .checked_add(&mx)
        .and_then(|s| s.checked_div(&QuadSurd::from_rat(&Rat::from_i64(2))))
    else {
        return false;
    };
    let Ok(exp) = QuadSurd::from_rat(&Rat::zero())
        .checked_sub(&avg)
        .and_then(|n| n.checked_div(&QuadSurd::from_rat(&c_a)))
    else {
        return false;
    };
    interval_roots::compare_surds(&got, &exp) == Some(Ordering::Equal)
}

fn v_chebyshev_linear_split(abs_e: &Expr, a_sym: &SymbolId) -> Option<(Expr, Rat)> {
    let Expr::Func(FuncKind::Abs, args) = abs_e else {
        return None;
    };
    if args.len() != 1 {
        return None;
    }
    let g_e = v_subst(&args[0], a_sym, &Expr::int(0));
    let c_a = v_const_rat(&Expr::add(vec![
        v_subst(&args[0], a_sym, &Expr::int(1)),
        Expr::mul(vec![Expr::int(-1), g_e.clone()]),
    ]))?;
    if c_a.is_zero() {
        return None;
    }
    let two_ca = c_a.checked_mul(&Rat::from_i64(2)).ok()?;
    let at2 = v_subst(&args[0], a_sym, &Expr::int(2));
    let lin2 = Expr::add(vec![g_e.clone(), v_rat_to_expr(&two_ca)]);
    super::super::eval::eval_diff_is_zero(&at2, &lin2).then_some((g_e, c_a))
}

fn v_g_minmax(g: &Expr, x: &SymbolId, lo: &Rat, hi: &Rat) -> Option<(QuadSurd, QuadSurd)> {
    let (poly, a, b) = if let Ok(Some(u)) = UniPoly::from_expr(g, x) {
        (u, lo.clone(), hi.clone())
    } else {
        let u_s = SymbolId::new("__vu3");
        let cb = Expr::func(FuncKind::Root, vec![Expr::int(3), Expr::Symbol(x.clone())]);
        let sub = v_subst(
            &v_replace_exact(g, &cb, &Expr::Symbol(u_s.clone())),
            x,
            &Expr::pow(Expr::Symbol(u_s.clone()), Expr::int(3)),
        );
        let cbrt = |r: &Rat| {
            r.is_integer()
                .then(|| r.numer().to_i64())
                .flatten()
                .and_then(|n| (-20..=20i64).find(|&k| k * k * k == n))
                .map(v_int_to_rat)
        };
        (UniPoly::from_expr(&sub, &u_s).ok()??, cbrt(lo)?, cbrt(hi)?)
    };
    let (ls, hs) = (QuadSurd::from_rat(&a), QuadSurd::from_rat(&b));
    let mut pts = vec![ls.clone(), hs.clone()];
    for rt in certified_tcb_roots(&poly.derivative().ok()?)? {
        if interval_roots::compare_surds(&rt, &ls)? != Ordering::Less
            && interval_roots::compare_surds(&rt, &hs)? != Ordering::Greater
        {
            pts.push(rt);
        }
    }
    let vals: Vec<_> = pts
        .iter()
        .map(|p| poly.eval_surd(p).ok())
        .collect::<Option<Vec<_>>>()?;
    Some((pick_opt_surd(&vals, true)?, pick_opt_surd(&vals, false)?))
}

pub(super) fn verify_vieta_opt(problem: &Expr, claimed: &Expr) -> bool {
    let Some(got) = exact_eval::constant_expr_value(claimed) else {
        return false;
    };
    let Some((obj, disc, is_min, is_arg)) = extract_v_vieta(problem) else {
        return false;
    };
    let d_s: Vec<_> = disc.coeffs().iter().map(QuadSurd::from_rat).collect();
    let Some(dom) = v_rational_rel_set(&d_s, &[QuadSurd::from_rat(&Rat::one())], RelOp::Ge) else {
        return false;
    };
    if dom.is_empty() {
        return false;
    }
    let unb = dom
        .ivs
        .iter()
        .any(|iv| matches!(iv.lo, VRBound::NegInf) || matches!(iv.hi, VRBound::PosInf));
    if unb
        && !obj.leading_coeff().is_some_and(|l| {
            obj.degree() == Some(2) && ((is_min && l.is_positive()) || (!is_min && l.is_negative()))
        })
    {
        return false;
    }
    let (Some(mut cands), Some(dr)) = (
        certified_tcb_roots(&disc),
        obj.derivative().ok().and_then(|d| certified_tcb_roots(&d)),
    ) else {
        return false;
    };
    cands.extend(dr);
    let Some((bp, bv)) = v_vieta_best_cand(&obj, &dom, &cands, is_min) else {
        return false;
    };
    let exp = if is_arg { bp } else { bv };
    interval_roots::compare_surds(&got, &exp) == Some(Ordering::Equal)
}

fn v_vieta_best_cand(
    obj: &UniPoly,
    dom: &VRealSet,
    cands: &[QuadSurd],
    is_min: bool,
) -> Option<(QuadSurd, QuadSurd)> {
    let mut best: Option<(QuadSurd, QuadSurd)> = None;
    for pt in cands {
        if dom.contains(&VRad::from_surd(pt.clone())) != Some(true) {
            continue;
        }
        let v = obj.eval_surd(pt).ok()?;
        let better = match &best {
            None => true,
            Some((_, bv)) => {
                interval_roots::compare_surds(&v, bv)
                    == Some(if is_min {
                        Ordering::Less
                    } else {
                        Ordering::Greater
                    })
            }
        };
        if better {
            best = Some((pt.clone(), v));
        }
    }
    best
}

fn extract_v_vieta(problem: &Expr) -> Option<(UniPoly, UniPoly, bool, bool)> {
    if let Some([oe, se]) = v_func_args(problem, "eval_where", 2) {
        return extract_v_vieta_eval_where(oe, se);
    }
    extract_v_vieta_root_set(problem)
}

fn v_parse_vieta_opt(e: &Expr) -> Option<(bool, bool, SymbolId, &Expr)> {
    for (t, im, ia) in [
        ("opt_min", true, false),
        ("opt_max", false, false),
        ("opt_argmin", true, true),
        ("opt_argmax", false, true),
    ] {
        if let Some([b, o]) = v_func_args(e, t, 2) {
            return Some((im, ia, v_parse_binder(b, None)?.0, o));
        }
    }
    None
}

fn v_vieta_sym_obj(
    obj: &Expr,
    x: &SymbolId,
    y: &SymbolId,
    s: &UniPoly,
    p: &UniPoly,
) -> Option<UniPoly> {
    let mp = MultiPoly::from_expr(obj).ok()??;
    if mp
        == MultiPoly::var(x.clone())
            .checked_mul(&MultiPoly::var(y.clone()))
            .ok()?
    {
        return Some(p.clone());
    }
    if mp
        == MultiPoly::var(x.clone())
            .checked_add(&MultiPoly::var(y.clone()))
            .ok()?
    {
        return Some(s.clone());
    }
    let s2 = MultiPoly::var(x.clone())
        .checked_pow(2)
        .ok()?
        .checked_add(&MultiPoly::var(y.clone()).checked_pow(2).ok()?)
        .ok()?;
    (mp == s2)
        .then(|| {
            s.checked_mul(s)
                .ok()?
                .checked_sub(&p.checked_scale(&Rat::from_i64(2)).ok()?)
                .ok()
        })
        .flatten()
}

fn extract_v_vieta_eval_where(oe: &Expr, se: &Expr) -> Option<(UniPoly, UniPoly, bool, bool)> {
    let (im, ia, a, obj) = v_parse_vieta_opt(oe)?;
    let Expr::System(eqs) = se else { return None };
    if eqs.len() != 2 {
        return None;
    }
    let (x, y) = (SymbolId::new("x"), SymbolId::new("y"));
    let r0 = v_eq_multipoly(&eqs[0])?
        .checked_sub(
            &MultiPoly::var(x.clone())
                .checked_add(&MultiPoly::var(y.clone()))
                .ok()?,
        )
        .ok()?;
    let r1 = v_eq_multipoly(&eqs[1])?
        .checked_sub(
            &MultiPoly::var(x.clone())
                .checked_pow(2)
                .ok()?
                .checked_add(&MultiPoly::var(y.clone()).checked_pow(2).ok()?)
                .ok()?,
        )
        .ok()?;
    if r0.degree_in(&x) != 0
        || r0.degree_in(&y) != 0
        || r1.degree_in(&x) != 0
        || r1.degree_in(&y) != 0
    {
        return None;
    }
    let (sp, qp) = (
        UniPoly::from_expr(&r0.checked_neg().ok()?.to_expr(), &a).ok()??,
        UniPoly::from_expr(&r1.checked_neg().ok()?.to_expr(), &a).ok()??,
    );
    let s2 = sp.checked_mul(&sp).ok()?;
    let pp = s2
        .checked_sub(&qp)
        .ok()?
        .checked_scale(&Rat::new(Int::one(), Int::from_i64(2)).ok()?)
        .ok()?;
    Some((
        v_vieta_sym_obj(obj, &x, &y, &sp, &pp)?,
        qp.checked_scale(&Rat::from_i64(2))
            .ok()?
            .checked_sub(&s2)
            .ok()?,
        im,
        ia,
    ))
}

fn extract_v_vieta_root_set(problem: &Expr) -> Option<(UniPoly, UniPoly, bool, bool)> {
    let Expr::System(items) = problem else {
        return None;
    };
    if items.len() != 2 {
        return None;
    }
    let Expr::Rel(RelOp::Eq, l, r) = &items[0] else {
        return None;
    };
    let [Expr::Symbol(x1), Expr::Symbol(x2)] = v_func_args(l, "set_list", 2)? else {
        return None;
    };
    let [xb, eq] = v_func_args(r, "set_builder", 2)? else {
        return None;
    };
    let ((x, _), (im, ia, a, obj)) = (v_parse_binder(xb, None)?, v_parse_vieta_opt(&items[1])?);
    let mp = v_eq_multipoly(eq)?;
    let cs = mp.coeffs_in(&x);
    if mp.degree_in(&x) != 2 || cs.get(&2)?.as_constant() != Some(&Rat::one()) {
        return None;
    }
    let bu = UniPoly::from_expr(
        &cs.get(&1)
            .cloned()
            .unwrap_or_else(MultiPoly::zero)
            .to_expr(),
        &a,
    )
    .ok()??;
    let cu = UniPoly::from_expr(
        &cs.get(&0)
            .cloned()
            .unwrap_or_else(MultiPoly::zero)
            .to_expr(),
        &a,
    )
    .ok()??;
    Some((
        v_vieta_sym_obj(obj, x1, x2, &bu.checked_neg().ok()?, &cu)?,
        bu.checked_mul(&bu)
            .ok()?
            .checked_sub(&cu.checked_scale(&Rat::from_i64(4)).ok()?)
            .ok()?,
        im,
        ia,
    ))
}
