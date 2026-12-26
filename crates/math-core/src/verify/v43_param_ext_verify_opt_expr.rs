//! Independent verifier for Family D2 (bare opt): bare parametric
//! `opt_min`/`opt_max`/`tuple_expr` case splits and monotone rational opt.
#![forbid(unsafe_code)]

use core::cmp::Ordering;
use std::collections::BTreeMap;

use crate::ast::{Confidence, Expr, SymbolId, VerifyFailure};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::rational::extract_multivar_rational;
use crate::poly::unipoly::UniPoly;

use super::super::interval_roots::{compare_surds, sorted_critical};
use super::super::obligations::VerificationContext;
use super::v43_param_ext_verify_match::{
    decode_param_constraints, expr_equiv_ext, region_witnesses_tcb,
};
use super::v43_param_ext_verify_opt::{v_eval_q, v_parse_compact_binder, v_pick_ext};
use super::v43_param_ext_verify_util::{
    v_certified_roots, v_func_args, v_mp_to_uni, v_rat_expr, v_subst,
};

pub(super) fn is_bare_opt_or_tuple(expr: &Expr) -> bool {
    if let Some([a, b]) = v_func_args(expr, "tuple_expr", 2) {
        return is_bare_opt(a) && is_bare_opt(b);
    }
    is_bare_opt(expr)
}

fn is_bare_opt(expr: &Expr) -> bool {
    v_func_args(expr, "opt_min", 2).is_some() || v_func_args(expr, "opt_max", 2).is_some()
}

pub(super) fn verify_bare_opt_expr(
    ctx: &VerificationContext<'_>,
    claimed: &Expr,
) -> Option<Result<Confidence, VerifyFailure>> {
    if let Some(exp) = v_monotone_rat_expected(ctx.original_problem) {
        return Some(if expr_equiv_ext(claimed, &exp) {
            Ok(Confidence::Proved)
        } else {
            Err(VerifyFailure::NonZeroResidual)
        });
    }
    let (items, claimed_items): (Vec<&Expr>, Vec<&Expr>) =
        if let Some([e1, e2]) = v_func_args(ctx.original_problem, "tuple_expr", 2) {
            let [c1, c2] = v_func_args(claimed, "tuple_expr", 2)? else {
                return Some(Err(VerifyFailure::NonZeroResidual));
            };
            (vec![e1, e2], vec![c1, c2])
        } else {
            (vec![ctx.original_problem], vec![claimed])
        };
    let (param, extra_crit, parsed) = parse_bare_opt_items(&items)?;
    let pc = decode_param_constraints(ctx.active_domain, &param)?;
    let wits = region_witnesses_tcb(&pc, &extra_crit)?;
    for (pt, _) in &wits {
        for (idx, (is_min, var, lo, hi, mp)) in parsed.iter().enumerate() {
            let exp_val = v_eval_bare_opt_at(mp, var, &param, lo, hi, pt, *is_min)?;
            let cl_u = UniPoly::from_expr(claimed_items[idx], &param).ok()??;
            let got_val = cl_u.eval_surd(pt).ok()?;
            if compare_surds(&exp_val, &got_val)? != Ordering::Equal {
                return Some(Err(VerifyFailure::NonZeroResidual));
            }
        }
    }
    Some(Ok(Confidence::Proved))
}

type ParsedBareOpt = (bool, SymbolId, UniPoly, UniPoly, MultiPoly);

fn parse_bare_opt_items(items: &[&Expr]) -> Option<(SymbolId, Vec<QuadSurd>, Vec<ParsedBareOpt>)> {
    let mut param_opt: Option<SymbolId> = None;
    let mut extra_crit = Vec::new();
    let mut parsed = Vec::new();
    for &it in items {
        let (is_min, args) = match (v_func_args(it, "opt_min", 2), v_func_args(it, "opt_max", 2)) {
            (Some(a), None) => (true, a),
            (None, Some(a)) => (false, a),
            _ => return None,
        };
        let (var, lo, hi, param) = v_parse_compact_binder(&args[0], &args[1], &Expr::int(0), None)?;
        if param_opt.as_ref().is_some_and(|p| p != &param) {
            return None;
        }
        param_opt = Some(param.clone());
        let mp = MultiPoly::from_expr(&args[1]).ok()??;
        extra_crit.extend(v_bare_opt_crits(&mp, &var, &param, &lo, &hi)?);
        parsed.push((is_min, var, lo, hi, mp));
    }
    Some((param_opt?, extra_crit, parsed))
}

fn v_bare_opt_crits(
    mp: &MultiPoly,
    var: &SymbolId,
    param: &SymbolId,
    lo: &UniPoly,
    hi: &UniPoly,
) -> Option<Vec<QuadSurd>> {
    let mut polys = vec![hi.checked_sub(lo).ok()?];
    let deg = mp.degree_in(var);
    let cs = mp.coeffs_in(var);
    if deg <= 2 {
        push_quad_opt_crits(&cs, param, lo, hi, &mut polys)?;
    } else if deg == 4
        && cs.get(&3).is_none_or(MultiPoly::is_zero)
        && cs.get(&1).is_none_or(MultiPoly::is_zero)
    {
        push_biquad_opt_crits(&cs, param, lo, hi, &mut polys)?;
    } else if deg == 3 && cs.get(&1).is_none_or(MultiPoly::is_zero) {
        push_cubic_opt_crits(&cs, param, lo, hi, &mut polys)?;
    } else {
        return None;
    }
    let mut out = Vec::new();
    for p in &polys {
        out.extend(v_certified_roots(p)?);
    }
    sorted_critical(out)
}

fn push_quad_opt_crits(
    cs: &BTreeMap<u32, MultiPoly>,
    param: &SymbolId,
    lo: &UniPoly,
    hi: &UniPoly,
    polys: &mut Vec<UniPoly>,
) -> Option<()> {
    let c2 = v_mp_to_uni(cs.get(&2).unwrap_or(&MultiPoly::zero()), param)?;
    let c1 = v_mp_to_uni(cs.get(&1).unwrap_or(&MultiPoly::zero()), param)?;
    let c0 = v_mp_to_uni(cs.get(&0).unwrap_or(&MultiPoly::zero()), param)?;
    let two = Rat::from_i64(2);
    polys.push(
        c2.checked_mul(lo)
            .ok()?
            .checked_scale(&two)
            .ok()?
            .checked_add(&c1)
            .ok()?,
    );
    polys.push(
        c2.checked_mul(hi)
            .ok()?
            .checked_scale(&two)
            .ok()?
            .checked_add(&c1)
            .ok()?,
    );
    polys.push(
        v_eval_q(&c2, &c1, &c0, lo)?
            .checked_sub(&v_eval_q(&c2, &c1, &c0, hi)?)
            .ok()?,
    );
    Some(())
}

fn push_biquad_opt_crits(
    cs: &BTreeMap<u32, MultiPoly>,
    param: &SymbolId,
    lo: &UniPoly,
    hi: &UniPoly,
    polys: &mut Vec<UniPoly>,
) -> Option<()> {
    let c4 = v_mp_to_uni(cs.get(&4).unwrap_or(&MultiPoly::zero()), param)?;
    let c2 = v_mp_to_uni(cs.get(&2).unwrap_or(&MultiPoly::zero()), param)?;
    let (l, r) = (lo.coeff(0), hi.coeff(0));
    let t_hi = l.checked_mul(&l).ok()?.max(r.checked_mul(&r).ok()?);
    polys.push(c2.clone());
    polys.push(
        c4.checked_scale(&t_hi.checked_mul(&Rat::from_i64(2)).ok()?)
            .ok()?
            .checked_add(&c2)
            .ok()?,
    );
    polys.push(c4.checked_scale(&t_hi).ok()?.checked_add(&c2).ok()?);
    Some(())
}

fn push_cubic_opt_crits(
    cs: &BTreeMap<u32, MultiPoly>,
    param: &SymbolId,
    lo: &UniPoly,
    hi: &UniPoly,
    polys: &mut Vec<UniPoly>,
) -> Option<()> {
    let c3 = cs.get(&3)?.as_constant()?.clone();
    let c2 = v_mp_to_uni(cs.get(&2).unwrap_or(&MultiPoly::zero()), param)?;
    let c0 = v_mp_to_uni(cs.get(&0).unwrap_or(&MultiPoly::zero()), param)?;
    let s1 = UniPoly::zero();
    let s2 = c2
        .checked_scale(
            &Rat::from_i64(-2)
                .checked_div(&c3.checked_mul(&Rat::from_i64(3)).ok()?)
                .ok()?,
        )
        .ok()?;
    polys.push(s2.checked_sub(lo).ok()?);
    polys.push(hi.checked_sub(&s2).ok()?);
    polys.push(lo.clone());
    polys.push(hi.clone());
    let eval_f = |x: &UniPoly| -> Option<UniPoly> {
        let x2 = x.checked_mul(x).ok()?;
        let x3 = x2.checked_mul(x).ok()?;
        x3.checked_scale(&c3)
            .ok()?
            .checked_add(&c2.checked_mul(&x2).ok()?)
            .ok()?
            .checked_add(&c0)
            .ok()
    };
    let vals = [eval_f(lo)?, eval_f(hi)?, eval_f(&s1)?, eval_f(&s2)?];
    for i in 0..vals.len() {
        for j in (i + 1)..vals.len() {
            polys.push(vals[i].checked_sub(&vals[j]).ok()?);
        }
    }
    Some(())
}

fn v_eval_bare_opt_at(
    mp: &MultiPoly,
    var: &SymbolId,
    param: &SymbolId,
    lo: &UniPoly,
    hi: &UniPoly,
    p: &QuadSurd,
    is_min: bool,
) -> Option<QuadSurd> {
    let lv = lo.eval_surd(p).ok()?;
    let hv = hi.eval_surd(p).ok()?;
    if compare_surds(&lv, &hv)? == Ordering::Greater {
        return None;
    }
    let sub = v_subst(&mp.to_expr(), param, &p.to_expr());
    let fx = UniPoly::from_expr(&sub, var).ok()??;
    let mut vals = vec![fx.eval_surd(&lv).ok()?, fx.eval_surd(&hv).ok()?];
    for r in v_certified_roots(&fx.derivative().ok()?)? {
        if compare_surds(&r, &lv)? != Ordering::Less && compare_surds(&r, &hv)? != Ordering::Greater
        {
            vals.push(fx.eval_surd(&r).ok()?);
        }
    }
    v_pick_ext(&vals, is_min)
}

fn v_monotone_rat_expected(input: &Expr) -> Option<Expr> {
    let (is_min, args) = match (
        v_func_args(input, "opt_min", 2),
        v_func_args(input, "opt_max", 2),
    ) {
        (Some(a), None) => (true, a),
        (None, Some(a)) => (false, a),
        _ => return None,
    };
    let (var, lo, hi, param) = v_parse_compact_binder(&args[0], &args[1], &Expr::int(0), None)?;
    if lo.degree().unwrap_or(0) > 0 || hi.degree().unwrap_or(0) > 0 {
        return None;
    }
    let (lr, hr) = (lo.coeff(0), hi.coeff(0));
    if lr >= hr {
        return None;
    }
    let terms = match &args[1] {
        Expr::Add(xs) => xs.as_slice(),
        other => core::slice::from_ref(other),
    };
    let mut dir: Option<i8> = None;
    for t in terms {
        let (num, den) = extract_multivar_rational(t).ok()??;
        if num.degree_in(&var) != 0 || den.degree_in(&var) != 1 {
            return None;
        }
        let du = UniPoly::from_expr(&den.to_expr(), &var).ok()??;
        let sl = du.coeff(1);
        let pole = du.coeff(0).neg_val().checked_div(&sl).ok()?;
        if pole >= lr && pole <= hr {
            return None;
        }
        let nu = UniPoly::from_expr(&num.to_expr(), &param).ok()??;
        let ns = if nu.degree() == Some(0) {
            if nu.coeff(0).is_positive() { 1 } else { -1 }
        } else if nu.degree() == Some(2) && nu.coeff(1).is_zero() && nu.coeff(0).is_zero() {
            if nu.coeff(2).is_positive() { 1 } else { -1 }
        } else {
            return None;
        };
        let d = if (ns > 0) ^ sl.is_positive() { 1 } else { -1 };
        if dir.is_some_and(|prev| prev != d) {
            return None;
        }
        dir = Some(d);
    }
    let pick = if (dir? < 0) == is_min { hr } else { lr };
    Some(v_subst(&args[1], &var, &v_rat_expr(&pick)))
}
