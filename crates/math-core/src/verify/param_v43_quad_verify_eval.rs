//! Independent TCB Part A critical-point cell scan and exact claimed-answer
//! point-set equality verifier.
//!
//! Strict TCB boundary: zero `engine`, `canon::canon`, or `poly::factor` imports.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{
    Answer, BaseSet, Completeness, Confidence, Endpoint, Interval, Obligation, Step, StepKind,
    SymbolId, VerifyFailure,
};
use crate::canon::surd::QuadSurd;

use super::super::obligations::VerificationContext;
use super::super::{exact_eval, interval_roots, interval_scan};
use super::alg::certified_tcb_roots;
use super::eval_crit::collect_vnode_crit;
use super::eval_node::eval_vtask_at;
use super::parse::parse_vtask_tcb;

#[derive(Clone, Debug)]
enum ClaimedBound {
    NegInf,
    PosInf,
    Finite { val: QuadSurd, incl: bool },
}

#[derive(Clone, Debug)]
struct ClaimedIv {
    lo: ClaimedBound,
    hi: ClaimedBound,
}

#[derive(Clone, Debug)]
enum ClaimedSet {
    Empty,
    Points(Vec<QuadSurd>),
    Intervals(Vec<ClaimedIv>),
}

/// Independently verifies a Part A parametric quantifier/cardinality/inclusion conclusion step.
pub(super) fn verify_part_a(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Result<Confidence, VerifyFailure> {
    let fail = mismatch_failure(&step.obligation);
    if !step_shape_ok(ctx, step) {
        return Err(fail);
    }
    let task = parse_vtask_tcb(ctx.original_problem).ok_or_else(|| fail.clone())?;
    let claimed =
        extract_claimed(ctx.answer, &step.obligation, &task.param).ok_or_else(|| fail.clone())?;
    let mut crit_polys = Vec::new();
    task.param_dom
        .parameter_cuts(&mut crit_polys)
        .ok_or_else(|| fail.clone())?;
    collect_vnode_crit(&task.node, &mut crit_polys).ok_or_else(|| fail.clone())?;
    let mut crit = Vec::new();
    for poly in &crit_polys {
        crit.extend(certified_tcb_roots(poly).ok_or_else(|| fail.clone())?);
    }
    add_claimed_points(&claimed, &mut crit);
    let crit = interval_roots::sorted_critical(crit).ok_or_else(|| fail.clone())?;
    if crit.len() > 128 {
        return Err(fail);
    }
    let probes = interval_scan::cell_samples(&crit).ok_or_else(|| fail.clone())?;
    for pt in crit.iter().chain(probes.iter()) {
        let expected = eval_vtask_at(&task, pt).ok_or_else(|| fail.clone())?;
        let got = point_in_claimed(&claimed, pt).ok_or_else(|| fail.clone())?;
        if expected != got {
            return Err(fail);
        }
    }
    Ok(Confidence::Proved)
}

fn step_shape_ok(ctx: &VerificationContext<'_>, step: &Step) -> bool {
    ctx.active_domain.base_set == BaseSet::Real
        && ctx.active_domain.constraints.is_empty()
        && step.kind == StepKind::Conclusion
        && step.before == step.after
        && step.detail.is_none()
        && step.substeps.is_empty()
        && step.args.is_empty()
}

fn mismatch_failure(obl: &Obligation) -> VerifyFailure {
    match obl {
        Obligation::NoSolutionProof => VerifyFailure::NoSolutionUnproved,
        Obligation::DomainFilter { .. } | Obligation::RootIsolation { .. } => {
            VerifyFailure::VietaMismatch
        }
        _ => VerifyFailure::IntervalSignMismatch,
    }
}

fn extract_claimed(
    answer: Option<&Answer>,
    obl: &Obligation,
    param: &SymbolId,
) -> Option<ClaimedSet> {
    match (answer?, obl) {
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
            Obligation::DomainFilter { discarded },
        ) if discarded.is_empty() && !roots.is_empty() && roots.len() <= 64 => {
            let mut vals = Vec::with_capacity(roots.len());
            for r in roots {
                if r.multiplicity != 1 {
                    return None;
                }
                let val = exact_eval::constant_expr_value(&r.expr)?;
                if vals
                    .iter()
                    .any(|prev| interval_roots::compare_surds(prev, &val) == Some(Ordering::Equal))
                {
                    return None;
                }
                vals.push(val);
            }
            Some(ClaimedSet::Points(vals))
        }
        (Answer::IntervalSet { var, intervals }, Obligation::IntervalSignProof)
            if var == param && !intervals.is_empty() && intervals.len() <= 64 =>
        {
            parse_claimed_intervals(intervals)
        }
        _ => None,
    }
}

fn parse_claimed_intervals(intervals: &[Interval]) -> Option<ClaimedSet> {
    let mut parsed = Vec::with_capacity(intervals.len());
    for iv in intervals {
        let lo = parse_bound(iv.lower().endpoint(), iv.lower().is_inclusive())?;
        let hi = parse_bound(iv.upper().endpoint(), iv.upper().is_inclusive())?;
        if !claimed_iv_nonempty(&lo, &hi)? {
            return None;
        }
        if let Some(prev) = parsed.last()
            && !strictly_disjoint_and_uncoalesced(prev, &lo)?
        {
            return None;
        }
        parsed.push(ClaimedIv { lo, hi });
    }
    Some(ClaimedSet::Intervals(parsed))
}

fn parse_bound(ep: &Endpoint, incl: bool) -> Option<ClaimedBound> {
    match ep {
        Endpoint::NegInf => (!incl).then_some(ClaimedBound::NegInf),
        Endpoint::PosInf => (!incl).then_some(ClaimedBound::PosInf),
        Endpoint::Finite(expr) => Some(ClaimedBound::Finite {
            val: exact_eval::constant_expr_value(expr)?,
            incl,
        }),
    }
}

fn claimed_iv_nonempty(lo: &ClaimedBound, hi: &ClaimedBound) -> Option<bool> {
    match (lo, hi) {
        (ClaimedBound::PosInf, _) | (_, ClaimedBound::NegInf) => Some(false),
        (ClaimedBound::NegInf, _) | (_, ClaimedBound::PosInf) => Some(true),
        (ClaimedBound::Finite { val: l, incl: li }, ClaimedBound::Finite { val: r, incl: ri }) => {
            Some(match interval_roots::compare_surds(l, r)? {
                Ordering::Less => true,
                Ordering::Equal => *li && *ri,
                Ordering::Greater => false,
            })
        }
    }
}

fn strictly_disjoint_and_uncoalesced(prev: &ClaimedIv, next_lo: &ClaimedBound) -> Option<bool> {
    match (&prev.hi, next_lo) {
        (ClaimedBound::PosInf, _) | (_, ClaimedBound::NegInf) => Some(false),
        (ClaimedBound::NegInf, _) | (_, ClaimedBound::PosInf) => Some(true),
        (ClaimedBound::Finite { val: a, incl: ia }, ClaimedBound::Finite { val: b, incl: ib }) => {
            Some(match interval_roots::compare_surds(a, b)? {
                Ordering::Less => true,
                Ordering::Equal => !*ia && !*ib,
                Ordering::Greater => false,
            })
        }
    }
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
            for r in pts {
                if interval_roots::compare_surds(pt, r)? == Ordering::Equal {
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
