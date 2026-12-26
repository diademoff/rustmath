//! Independent TCB 1D parameter region extraction and critical-point exclusion
//! check for Part B factored parametric branches.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{Constraint, Domain, SymbolId};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;

use super::super::{interval_roots, interval_scan};
use super::alg::certified_tcb_roots;
use super::part_b::VFactored;

/// Exact 1D parameter region decoded independently from `Domain::constraints`.
#[derive(Clone, Debug)]
pub(super) enum ParamRegion1D {
    Point(Rat),
    Open {
        lo: Option<Rat>,
        hi: Option<Rat>,
    },
    QuadZero {
        roots: Vec<QuadSurd>,
    },
    QuadSign {
        poly: UniPoly,
        want: Ordering,
        roots: Vec<QuadSurd>,
    },
}

struct RegionAccum {
    lo: Option<Rat>,
    hi: Option<Rat>,
    eq_pt: Option<Rat>,
    quad_guard: Option<(UniPoly, Ordering)>,
}

/// Extracts the exact 1D parameter region from `domain.constraints` for parameter `param`.
pub(super) fn extract_1d_region(domain: &Domain, param: &SymbolId) -> Option<ParamRegion1D> {
    let mut acc = RegionAccum {
        lo: None,
        hi: None,
        eq_pt: None,
        quad_guard: None,
    };
    for c in &domain.constraints {
        let (expr, want) = match c {
            Constraint::Zero(e) => (e, Ordering::Equal),
            Constraint::Positive(e) => (e, Ordering::Greater),
            Constraint::Negative(e) => (e, Ordering::Less),
            Constraint::NonZero(_) | Constraint::NonNegative(_) => continue,
        };
        let syms = expr.free_symbols();
        if syms.len() != 1 || !syms.contains(param) {
            continue;
        }
        let uni = UniPoly::from_expr(expr, param).ok()??;
        record_1d_constraint(&uni, want, &mut acc)?;
    }
    finalize_1d_region(acc)
}

fn record_1d_constraint(uni: &UniPoly, want: Ordering, acc: &mut RegionAccum) -> Option<()> {
    match uni.degree()? {
        1 => {
            let a = uni.coeff(1);
            let root = uni.coeff(0).neg_val().checked_div(&a).ok()?;
            let dir = if a.is_negative() {
                want.reverse()
            } else {
                want
            };
            match dir {
                Ordering::Equal => {
                    if acc.eq_pt.as_ref().is_some_and(|p| p != &root) {
                        return None;
                    }
                    acc.eq_pt = Some(root);
                }
                Ordering::Greater => {
                    if acc.lo.as_ref().is_none_or(|cur| &root > cur) {
                        acc.lo = Some(root);
                    }
                }
                Ordering::Less => {
                    if acc.hi.as_ref().is_none_or(|cur| &root < cur) {
                        acc.hi = Some(root);
                    }
                }
            }
            Some(())
        }
        2 => {
            if acc.quad_guard.is_some() {
                return None;
            }
            acc.quad_guard = Some((uni.clone(), want));
            Some(())
        }
        _ => None,
    }
}

fn finalize_1d_region(acc: RegionAccum) -> Option<ParamRegion1D> {
    if let Some((q, want)) = acc.quad_guard {
        if acc.eq_pt.is_some() || acc.lo.is_some() || acc.hi.is_some() {
            return None;
        }
        let roots = certified_tcb_roots(&q)?;
        if roots.len() != 2 {
            return None;
        }
        return Some(match want {
            Ordering::Equal => ParamRegion1D::QuadZero { roots },
            other => ParamRegion1D::QuadSign {
                poly: q,
                want: other,
                roots,
            },
        });
    }
    if let Some(p) = acc.eq_pt {
        return Some(ParamRegion1D::Point(p));
    }
    if acc.lo.is_some() || acc.hi.is_some() {
        if let (Some(l), Some(h)) = (&acc.lo, &acc.hi)
            && l >= h
        {
            return None;
        }
        return Some(ParamRegion1D::Open {
            lo: acc.lo,
            hi: acc.hi,
        });
    }
    None
}

/// Computes all witnesses (one per connected component of `region`) and verifies
/// that NO critical parameter point of `vf` falls strictly inside `region`.
pub(super) fn region_witnesses_and_guard_check(
    vf: &VFactored,
    param: &SymbolId,
    region: &ParamRegion1D,
) -> Option<Vec<QuadSurd>> {
    let crit = collect_factored_crit_1d(vf, param)?;
    match region {
        ParamRegion1D::Point(p) => Some(vec![QuadSurd::from_rat(p)]),
        ParamRegion1D::Open { lo, hi } => {
            for c in &crit {
                let above = lo.as_ref().is_none_or(|l| {
                    interval_roots::compare_surds(c, &QuadSurd::from_rat(l))
                        == Some(Ordering::Greater)
                });
                let below = hi.as_ref().is_none_or(|h| {
                    interval_roots::compare_surds(c, &QuadSurd::from_rat(h)) == Some(Ordering::Less)
                });
                if above && below {
                    return None;
                }
            }
            let w = match (lo, hi) {
                (Some(l), Some(h)) => l.checked_add(h).ok()?.checked_div(&Rat::from_i64(2)).ok()?,
                (Some(l), None) => l.checked_add(&Rat::one()).ok()?,
                (None, Some(h)) => h.checked_sub(&Rat::one()).ok()?,
                (None, None) => Rat::zero(),
            };
            Some(vec![QuadSurd::from_rat(&w)])
        }
        ParamRegion1D::QuadZero { roots } => Some(roots.clone()),
        ParamRegion1D::QuadSign { poly, want, roots } => {
            for c in &crit {
                if poly.eval_surd(c).ok()?.sign_real().ok()? == *want {
                    return None;
                }
            }
            let samples = interval_scan::cell_samples(roots)?;
            let mut out = Vec::new();
            for s in samples {
                if poly.eval_surd(&s).ok()?.sign_real().ok()? == *want {
                    out.push(s);
                }
            }
            (!out.is_empty()).then_some(out)
        }
    }
}

fn collect_factored_crit_1d(vf: &VFactored, param: &SymbolId) -> Option<Vec<QuadSurd>> {
    let mut polys = Vec::new();
    let mut push = |mp: &MultiPoly| -> Option<()> {
        let u = UniPoly::from_expr(&mp.to_expr(), param).ok()??;
        if u.degree().is_some_and(|d| d >= 1) && !polys.contains(&u) {
            polys.push(u);
        }
        Some(())
    };
    for (p, _) in &vf.lead_factors {
        push(p)?;
    }
    for f in &vf.factors {
        push(&f.c1)?;
        if f.c1.as_constant().is_none() {
            push(&f.c0)?;
        }
    }
    for i in 0..vf.factors.len() {
        for j in (i + 1)..vf.factors.len() {
            let cross = vf.factors[i]
                .c0
                .checked_mul(&vf.factors[j].c1)
                .ok()?
                .checked_sub(&vf.factors[j].c0.checked_mul(&vf.factors[i].c1).ok()?)
                .ok()?;
            push(&cross)?;
        }
    }
    let mut pts = Vec::new();
    for p in &polys {
        pts.extend(certified_tcb_roots(p)?);
    }
    interval_roots::sorted_critical(pts)
}
