//! Independent TCB verification kernels for Part B 0-param specialized and
//! 1-param factored polynomial/rational branches (`IntervalSet`, `NoSolution`, `RootSet`).
//!
//! Strict TCB boundary: zero `engine`, `canon::canon`, or `poly::factor` imports.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{Domain, Endpoint, Expr, Interval, RelOp, Root, SymbolId, VerifyFailure};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::rational::extract_multivar_rational;
use crate::poly::unipoly::UniPoly;

use super::super::exact_eval;
use super::super::sym_surd::SymQuadSurd;
use super::super::sym_surd_check::{sym_expr, zero_constraints};
use super::chart::factored_rat_set_tcb;
use super::ir::{VBound, VIv, VRadical, VSet};
use super::part_b::{VFactored, expr_symbols};
use super::part_b_multi::{
    verify_empty_multiparam, verify_intervals_multiparam, verify_roots_multiparam,
};
use super::part_b_region::{extract_1d_region, region_witnesses_and_guard_check};

/// Verifies `Answer::IntervalSet` on a Part B factored branch.
pub(super) fn check_intervals_factored(
    vf: &VFactored,
    domain: &Domain,
    intervals: &[Interval],
) -> Option<VerifyFailure> {
    if vf.op == RelOp::Eq || intervals.is_empty() || intervals.len() > 64 {
        return Some(VerifyFailure::IntervalSignMismatch);
    }
    let ok = match vf.params.len() {
        0 => verify_intervals_0param(vf, intervals),
        1 => verify_intervals_1param(vf, domain, &vf.params[0], intervals),
        2..=3 => verify_intervals_multiparam(vf, domain, intervals),
        _ => None,
    };
    if ok == Some(true) {
        None
    } else {
        Some(VerifyFailure::IntervalSignMismatch)
    }
}

/// Verifies `Answer::NoSolution` on a Part B factored branch.
pub(super) fn check_empty_factored(vf: &VFactored, domain: &Domain) -> Option<bool> {
    match vf.params.len() {
        0 => Some(eval_factored_x_set(vf, None)?.is_empty()),
        1 => {
            let param = &vf.params[0];
            let region = extract_1d_region(domain, param)?;
            let witnesses = region_witnesses_and_guard_check(vf, param, &region)?;
            for w in &witnesses {
                if !eval_factored_x_set(vf, Some((param, w)))?.is_empty() {
                    return Some(false);
                }
            }
            Some(true)
        }
        2..=3 => verify_empty_multiparam(vf, domain),
        _ => None,
    }
}

/// Verifies `Answer::RootSet` on a Part B factored equation branch.
pub(super) fn check_roots_factored(
    vf: &VFactored,
    domain: &Domain,
    roots: &[Root],
) -> Option<VerifyFailure> {
    if vf.op != RelOp::Eq || roots.is_empty() || roots.len() > 16 {
        return Some(VerifyFailure::VietaMismatch);
    }
    let ok = match vf.params.len() {
        0 => verify_roots_at(vf, None, roots),
        1 => {
            let param = &vf.params[0];
            let Some(region) = extract_1d_region(domain, param) else {
                return Some(VerifyFailure::VietaMismatch);
            };
            let Some(witnesses) = region_witnesses_and_guard_check(vf, param, &region) else {
                return Some(VerifyFailure::VietaMismatch);
            };
            let zeros = zero_constraints(domain);
            for r in roots {
                if !endpoint_matches_some_factor(vf, &r.expr, &zeros) {
                    return Some(VerifyFailure::NonZeroResidual);
                }
            }
            witnesses
                .iter()
                .all(|w| verify_roots_at(vf, Some((param, w)), roots) == Some(true))
                .then_some(true)
        }
        2..=3 => verify_roots_multiparam(vf, domain, roots),
        _ => None,
    };
    if ok == Some(true) {
        None
    } else {
        Some(VerifyFailure::VietaMismatch)
    }
}

fn verify_intervals_0param(vf: &VFactored, intervals: &[Interval]) -> Option<bool> {
    let expected = eval_factored_x_set(vf, None)?;
    let claimed = eval_claimed_intervals_at(intervals, None)?;
    expected.equals(&claimed)
}

fn verify_intervals_1param(
    vf: &VFactored,
    domain: &Domain,
    param: &SymbolId,
    intervals: &[Interval],
) -> Option<bool> {
    let region = extract_1d_region(domain, param)?;
    let witnesses = region_witnesses_and_guard_check(vf, param, &region)?;
    let zeros = zero_constraints(domain);
    for iv in intervals {
        for ep in [iv.lower().endpoint(), iv.upper().endpoint()] {
            if let Endpoint::Finite(e) = ep
                && !endpoint_matches_some_factor(vf, e, &zeros)
            {
                return Some(false);
            }
        }
    }
    for w in &witnesses {
        let expected = eval_factored_x_set(vf, Some((param, w)))?;
        let claimed = eval_claimed_intervals_at(intervals, Some((param, w)))?;
        if !expected.equals(&claimed)? {
            return Some(false);
        }
    }
    Some(true)
}

fn endpoint_matches_some_factor(vf: &VFactored, ep_expr: &Expr, zeros: &[MultiPoly]) -> bool {
    let Some(ep_sym) = sym_expr(ep_expr) else {
        return false;
    };
    for f in &vf.factors {
        let Ok(term) = SymQuadSurd::from_poly(f.c1.clone()).checked_mul(&ep_sym) else {
            continue;
        };
        let Ok(res) = term.checked_add(&SymQuadSurd::from_poly(f.c0.clone())) else {
            continue;
        };
        if res.is_zero_mod(zeros).unwrap_or(false) {
            return true;
        }
    }
    false
}

fn eval_factored_x_set(vf: &VFactored, sub: Option<(&SymbolId, &QuadSurd)>) -> Option<VSet> {
    if vf.zero_den {
        return Some(VSet::empty());
    }
    let mut nums: Vec<(Vec<QuadSurd>, u32)> = Vec::new();
    let mut dens: Vec<(Vec<QuadSurd>, u32)> = Vec::new();
    let scale = QuadSurd::from_rat(&vf.lead_scale);
    if !scale.is_zero() {
        nums.push((vec![scale], 1));
    } else {
        nums.push((Vec::new(), 1));
    }
    if vf.zero_num {
        nums.push((Vec::new(), 1));
    }
    for (p, mult) in &vf.lead_factors {
        let v = eval_mp_at(p, sub)?;
        let vec_v = if v.is_zero() { Vec::new() } else { vec![v] };
        if *mult > 0 {
            nums.push((vec_v, mult.unsigned_abs()));
        } else {
            dens.push((vec_v, mult.unsigned_abs()));
        }
    }
    for f in &vf.factors {
        let mut poly = vec![eval_mp_at(&f.c0, sub)?, eval_mp_at(&f.c1, sub)?];
        while poly.last().is_some_and(QuadSurd::is_zero) {
            poly.pop();
        }
        if f.mult > 0 {
            nums.push((poly, f.mult.unsigned_abs()));
        } else {
            dens.push((poly, f.mult.unsigned_abs()));
        }
    }
    factored_rat_set_tcb(vf.op, &nums, &dens)
}

fn eval_claimed_intervals_at(
    intervals: &[Interval],
    sub: Option<(&SymbolId, &QuadSurd)>,
) -> Option<VSet> {
    let mut raw = Vec::with_capacity(intervals.len());
    for iv in intervals {
        let lo = eval_bound_at(iv.lower().endpoint(), iv.lower().is_inclusive(), sub)?;
        let hi = eval_bound_at(iv.upper().endpoint(), iv.upper().is_inclusive(), sub)?;
        raw.push(VIv { lo, hi });
    }
    let set = VSet::from_raw(raw.clone())?;
    if set.ivs != raw {
        return None;
    }
    Some(set)
}

fn eval_bound_at(ep: &Endpoint, incl: bool, sub: Option<(&SymbolId, &QuadSurd)>) -> Option<VBound> {
    match ep {
        Endpoint::NegInf => (!incl).then_some(VBound::NegInf),
        Endpoint::PosInf => (!incl).then_some(VBound::PosInf),
        Endpoint::Finite(expr) => {
            let val = eval_rat_expr_at(expr, sub)?;
            Some(VBound::Finite {
                val: VRadical::from_surd(val),
                incl,
            })
        }
    }
}

fn eval_mp_at(mp: &MultiPoly, sub: Option<(&SymbolId, &QuadSurd)>) -> Option<QuadSurd> {
    if mp.is_zero() {
        return Some(QuadSurd::from_rat(&Rat::zero()));
    }
    match sub {
        None => Some(QuadSurd::from_rat(mp.as_constant()?)),
        Some((p, val)) => UniPoly::from_expr(&mp.to_expr(), p)
            .ok()??
            .eval_surd(val)
            .ok(),
    }
}

fn eval_rat_expr_at(expr: &Expr, sub: Option<(&SymbolId, &QuadSurd)>) -> Option<QuadSurd> {
    let Some((p, _)) = sub else {
        return exact_eval::constant_expr_value(expr);
    };
    let syms = expr_symbols(expr);
    if syms.is_empty() {
        return exact_eval::constant_expr_value(expr);
    }
    if syms.len() != 1 || !syms.contains(p) {
        return None;
    }
    let (num, den) = extract_multivar_rational(expr).ok()??;
    let nv = eval_mp_at(&num, sub)?;
    let dv = eval_mp_at(&den, sub)?;
    if dv.is_zero() {
        return None;
    }
    nv.checked_div(&dv).ok()
}

fn verify_roots_at(
    vf: &VFactored,
    sub: Option<(&SymbolId, &QuadSurd)>,
    roots: &[Root],
) -> Option<bool> {
    let Some(expected) = expected_roots_at(vf, sub)? else {
        return Some(false);
    };
    if expected.len() != roots.len() {
        return Some(false);
    }
    let mut claimed = Vec::with_capacity(roots.len());
    for r in roots {
        let v = eval_rat_expr_at(&r.expr, sub)?;
        if claimed
            .iter()
            .any(|(prev, _): &(QuadSurd, u32)| prev.cmp_real(&v).ok() == Some(Ordering::Equal))
        {
            return Some(false);
        }
        claimed.push((v, u32::from(r.multiplicity)));
    }
    Some(expected.iter().all(|(ev, em)| {
        claimed
            .iter()
            .any(|(cv, cm)| cv.cmp_real(ev).ok() == Some(Ordering::Equal) && cm == em)
    }))
}

fn expected_roots_at(
    vf: &VFactored,
    sub: Option<(&SymbolId, &QuadSurd)>,
) -> Option<Option<Vec<(QuadSurd, u32)>>> {
    if vf.zero_den || vf.zero_num {
        return Some(None);
    }
    for (p, _) in &vf.lead_factors {
        if eval_mp_at(p, sub)?.is_zero() {
            return Some(None);
        }
    }
    let mut mult_map: Vec<(QuadSurd, u32, u32)> = Vec::new();
    let neg = QuadSurd::from_rat(&Rat::from_i64(-1));
    for f in &vf.factors {
        let (c1, c0) = (eval_mp_at(&f.c1, sub)?, eval_mp_at(&f.c0, sub)?);
        if c1.is_zero() {
            if c0.is_zero() {
                return Some(None);
            }
            continue;
        }
        let r = c0.checked_mul(&neg).ok()?.checked_div(&c1).ok()?;
        let (nm, dm) = if f.mult > 0 {
            (f.mult.unsigned_abs(), 0)
        } else {
            (0, f.mult.unsigned_abs())
        };
        if let Some((_, pn, pd)) = mult_map
            .iter_mut()
            .find(|(v, _, _)| v.cmp_real(&r).ok() == Some(Ordering::Equal))
        {
            *pn += nm;
            *pd += dm;
        } else {
            mult_map.push((r, nm, dm));
        }
    }
    Some(Some(
        mult_map
            .into_iter()
            .filter(|(_, nm, dm)| *nm > 0 && *dm == 0)
            .map(|(v, nm, _)| (v, nm))
            .collect(),
    ))
}
