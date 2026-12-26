//! Independent TCB claimed-answer extraction and critical-point cell-scan
//! verification for `param_v43_sys_deriv_verify`.
//!
//! Strict TCB boundary: independent polynomial, surd, and exact-eval verification only.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{
    Answer, BaseSet, Completeness, Confidence, Endpoint, Expr, Interval, MathConst, Obligation,
    Step, StepKind, SymbolId, VerifyFailure,
};
use crate::canon::surd::QuadSurd;
use crate::poly::unipoly::UniPoly;

use super::super::obligations::VerificationContext;
use super::super::{exact_eval, interval_roots, interval_scan};
use super::num::{VRad, certified_tcb_roots, v_int_to_rat};
use super::setop::{VRBound, VRealSet};

#[derive(Clone, Debug)]
pub(super) enum ClaimedBound {
    NegInf,
    PosInf,
    Finite { val: QuadSurd, incl: bool },
}

#[derive(Clone, Debug)]
pub(super) struct ClaimedIv {
    pub(super) lo: ClaimedBound,
    pub(super) hi: ClaimedBound,
}

#[derive(Clone, Debug)]
pub(super) enum ClaimedSet {
    Empty,
    Points(Vec<QuadSurd>),
    Intervals(Vec<ClaimedIv>),
}

pub(super) fn mismatch_failure(obligation: &Obligation) -> VerifyFailure {
    match obligation {
        Obligation::NoSolutionProof => VerifyFailure::NoSolutionUnproved,
        Obligation::DomainFilter { .. } => VerifyFailure::InvalidConclusion,
        Obligation::ExprIdentity => VerifyFailure::NonZeroResidual,
        _ => VerifyFailure::IntervalSignMismatch,
    }
}

pub(super) fn param_step_shape_ok(ctx: &VerificationContext<'_>, step: &Step) -> bool {
    step.kind == StepKind::Conclusion
        && ctx.active_domain.base_set == BaseSet::Real
        && step.before == *ctx.original_problem
        && matches!(
            step.obligation,
            Obligation::IntervalSignProof
                | Obligation::NoSolutionProof
                | Obligation::DomainFilter { .. }
        )
}

/// Checks if the claimed answer is strictly the single ray `(-inf, pi^2 / 2)`.
pub(super) fn is_claimed_neg_ray_pi_sq_half(
    answer: Option<&Answer>,
    obligation: &Obligation,
    param: &SymbolId,
) -> bool {
    let Some(Answer::IntervalSet { var, intervals }) = answer else {
        return false;
    };
    if var != param || !matches!(obligation, Obligation::IntervalSignProof) || intervals.len() != 1
    {
        return false;
    }
    let iv = &intervals[0];
    if !matches!(iv.lower().endpoint(), Endpoint::NegInf) || iv.upper().is_inclusive() {
        return false;
    }
    let Endpoint::Finite(hi_e) = iv.upper().endpoint() else {
        return false;
    };
    let expected = Expr::mul(vec![
        Expr::rat(1, 2),
        Expr::pow(Expr::Const(MathConst::Pi), Expr::int(2)),
    ]);
    super::super::eval::equivalent(hi_e, &expected)
}

/// Verifies an independent TCB truth oracle `oracle(p)` against `ctx.answer`
/// across ALL critical points (problem + claimed endpoints) and ALL open-cell midpoints.
pub(super) fn verify_oracle_against_claimed<F>(
    ctx: &VerificationContext<'_>,
    step: &Step,
    param: &SymbolId,
    param_is_int: bool,
    crit_polys: &[UniPoly],
    mut oracle: F,
) -> Result<Confidence, VerifyFailure>
where
    F: FnMut(&QuadSurd) -> Option<bool>,
{
    let fail = mismatch_failure(&step.obligation);
    if !param_step_shape_ok(ctx, step) {
        return Err(fail);
    }
    let claimed =
        extract_claimed(ctx.answer, &step.obligation, param).ok_or_else(|| fail.clone())?;
    let mut crit = Vec::new();
    for poly in crit_polys {
        crit.extend(certified_tcb_roots(poly).ok_or_else(|| fail.clone())?);
    }
    add_claimed_points(&claimed, &mut crit);
    let crit = interval_roots::sorted_critical(crit).ok_or_else(|| fail.clone())?;
    if crit.len() > 144 {
        return Err(fail);
    }
    if param_is_int {
        return verify_int_param_oracle(&claimed, &crit, oracle, fail);
    }
    let probes = interval_scan::cell_samples(&crit).ok_or_else(|| fail.clone())?;
    for pt in crit.iter().chain(probes.iter()) {
        let expected = oracle(pt).ok_or_else(|| fail.clone())?;
        let got = point_in_claimed(&claimed, pt).ok_or_else(|| fail.clone())?;
        if expected != got {
            return Err(fail);
        }
    }
    Ok(Confidence::Proved)
}

fn verify_int_param_oracle<F>(
    claimed: &ClaimedSet,
    crit: &[QuadSurd],
    mut oracle: F,
    fail: VerifyFailure,
) -> Result<Confidence, VerifyFailure>
where
    F: FnMut(&QuadSurd) -> Option<bool>,
{
    let claimed_ints = match claimed {
        ClaimedSet::Empty => Vec::new(),
        ClaimedSet::Points(pts) => extract_distinct_i64_points(pts).ok_or_else(|| fail.clone())?,
        ClaimedSet::Intervals(_) => return Err(fail),
    };
    let probes = interval_scan::cell_samples(crit).ok_or_else(|| fail.clone())?;
    let open_in: Vec<bool> = probes
        .iter()
        .map(&mut oracle)
        .collect::<Option<Vec<_>>>()
        .ok_or_else(|| fail.clone())?;
    let pt_in: Vec<bool> = crit
        .iter()
        .map(&mut oracle)
        .collect::<Option<Vec<_>>>()
        .ok_or_else(|| fail.clone())?;
    let rads: Vec<VRad> = crit.iter().cloned().map(VRad::from_surd).collect();
    let cont_set = VRealSet::from_cells(&rads, &pt_in, &open_in).ok_or_else(|| fail.clone())?;
    let expected_ints = enumerate_vset_ints(&cont_set, 64).ok_or_else(|| fail.clone())?;
    if claimed_ints == expected_ints {
        Ok(Confidence::Proved)
    } else {
        Err(fail)
    }
}

fn extract_distinct_i64_points(pts: &[QuadSurd]) -> Option<Vec<i64>> {
    let mut out = Vec::with_capacity(pts.len());
    for p in pts {
        if !p.b().is_zero() || !p.a().is_integer() {
            return None;
        }
        out.push(p.a().numer().to_i64()?);
    }
    out.sort_unstable();
    out.dedup();
    Some(out)
}

fn enumerate_vset_ints(set: &VRealSet, limit: usize) -> Option<Vec<i64>> {
    let mut out = Vec::new();
    for iv in &set.ivs {
        let (
            VRBound::Finite { val: lo, incl: li },
            VRBound::Finite {
                val: hi,
                incl: hi_i,
            },
        ) = (&iv.lo, &iv.hi)
        else {
            return None;
        };
        let c = super::num::ceil_vrad_i64(lo)?;
        let first = if !*li
            && super::num::cmp_vrad(lo, &VRad::from_rat(&v_int_to_rat(c)))? == Ordering::Equal
        {
            c.checked_add(1)?
        } else {
            c
        };
        let f = super::num::floor_vrad_i64(hi)?;
        let last = if !*hi_i
            && super::num::cmp_vrad(hi, &VRad::from_rat(&v_int_to_rat(f)))? == Ordering::Equal
        {
            f.checked_sub(1)?
        } else {
            f
        };
        for k in first..=last {
            if out.len() >= limit {
                return None;
            }
            out.push(k);
        }
    }
    Some(out)
}

pub(super) fn extract_claimed(
    answer: Option<&Answer>,
    obligation: &Obligation,
    param: &SymbolId,
) -> Option<ClaimedSet> {
    match (answer?, obligation) {
        (
            Answer::NoSolution {
                base_set: BaseSet::Real,
            },
            Obligation::NoSolutionProof,
        ) => Some(ClaimedSet::Empty),
        (
            Answer::RootSet {
                roots,
                completeness: Completeness::Complete,
            },
            Obligation::DomainFilter { .. },
        ) if !roots.is_empty() => {
            let mut vals = Vec::with_capacity(roots.len());
            for r in roots {
                vals.push(exact_eval::constant_expr_value(&r.expr)?);
            }
            Some(ClaimedSet::Points(vals))
        }
        (Answer::IntervalSet { var, intervals }, Obligation::IntervalSignProof)
            if var == param && !intervals.is_empty() =>
        {
            let mut out = Vec::with_capacity(intervals.len());
            for iv in intervals {
                out.push(parse_claimed_iv(iv)?);
            }
            Some(ClaimedSet::Intervals(out))
        }
        _ => None,
    }
}

fn parse_claimed_iv(iv: &Interval) -> Option<ClaimedIv> {
    let lo = match iv.lower().endpoint() {
        Endpoint::NegInf => ClaimedBound::NegInf,
        Endpoint::PosInf => return None,
        Endpoint::Finite(e) => ClaimedBound::Finite {
            val: exact_eval::constant_expr_value(e)?,
            incl: iv.lower().is_inclusive(),
        },
    };
    let hi = match iv.upper().endpoint() {
        Endpoint::PosInf => ClaimedBound::PosInf,
        Endpoint::NegInf => return None,
        Endpoint::Finite(e) => ClaimedBound::Finite {
            val: exact_eval::constant_expr_value(e)?,
            incl: iv.upper().is_inclusive(),
        },
    };
    if let (
        ClaimedBound::Finite { val: lv, incl: li },
        ClaimedBound::Finite {
            val: hv,
            incl: hi_i,
        },
    ) = (&lo, &hi)
    {
        match interval_roots::compare_surds(lv, hv)? {
            Ordering::Greater => return None,
            Ordering::Equal if !(*li && *hi_i) => return None,
            _ => {}
        }
    }
    Some(ClaimedIv { lo, hi })
}

fn add_claimed_points(claimed: &ClaimedSet, out: &mut Vec<QuadSurd>) {
    match claimed {
        ClaimedSet::Empty => {}
        ClaimedSet::Points(pts) => out.extend(pts.iter().cloned()),
        ClaimedSet::Intervals(ivs) => {
            for iv in ivs {
                if let ClaimedBound::Finite { val, .. } = &iv.lo {
                    out.push(val.clone());
                }
                if let ClaimedBound::Finite { val, .. } = &iv.hi {
                    out.push(val.clone());
                }
            }
        }
    }
}

fn point_in_claimed(claimed: &ClaimedSet, pt: &QuadSurd) -> Option<bool> {
    match claimed {
        ClaimedSet::Empty => Some(false),
        ClaimedSet::Points(pts) => {
            for p in pts {
                if interval_roots::compare_surds(pt, p)? == Ordering::Equal {
                    return Some(true);
                }
            }
            Some(false)
        }
        ClaimedSet::Intervals(ivs) => {
            for iv in ivs {
                let above = match &iv.lo {
                    ClaimedBound::NegInf => true,
                    ClaimedBound::PosInf => false,
                    ClaimedBound::Finite { val, incl } => {
                        match interval_roots::compare_surds(pt, val)? {
                            Ordering::Greater => true,
                            Ordering::Equal => *incl,
                            Ordering::Less => false,
                        }
                    }
                };
                let below = match &iv.hi {
                    ClaimedBound::PosInf => true,
                    ClaimedBound::NegInf => false,
                    ClaimedBound::Finite { val, incl } => {
                        match interval_roots::compare_surds(pt, val)? {
                            Ordering::Less => true,
                            Ordering::Equal => *incl,
                            Ordering::Greater => false,
                        }
                    }
                };
                if above && below {
                    return Some(true);
                }
            }
            Some(false)
        }
    }
}
