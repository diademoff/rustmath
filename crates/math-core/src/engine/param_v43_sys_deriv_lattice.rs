//! Complete a real cell decomposition for comparisons of integer counts.
//! On an open cell every active endpoint is a continuous branch and inclusion
//! flags are fixed. A branch can leave its current unit interval only through
//! one of the two neighboring integers. Record those encounters and repeat.
//! The budget bounds work, never the portion of the lattice being asserted.

use super::super::{ineq_extra::sorted_roots, param_projection::intersection_cut};
use super::cad::{Query1D, witnesses};
use super::num::{BiPoly, RadNum, cmp_rad};
use super::parse::VarDom;
use super::roots::{certified_roots, outer_samples, push_crit_poly};
use super::setop::RealSet;
use crate::canon::interval::real_set::Bound::Finite;
use crate::canon::interval::real_set::LatticePoint;
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::{UniPoly, parameter::linear_factors};
use core::cmp::Ordering;
use std::collections::BTreeSet;

pub(super) fn refine(
    query: &Query1D,
    domain: &VarDom,
    polys: &[&BiPoly],
    ends: &[&UniPoly],
    cuts: &mut Vec<UniPoly>,
) -> Option<()> {
    let count = match query {
        Query1D::CardCmp { target, .. } => *target,
        _ => 0,
    };
    let width = i64::try_from(count).ok()?.checked_add(1)?;
    let widths = width_cuts(polys, ends, width);
    if let Some(extra) = &widths {
        for p in extra {
            push_crit_poly(cuts, p.clone());
        }
    }
    let mut processed = BTreeSet::new();
    let mut roots = Vec::new();
    let mut scanned = 0;
    for _ in 0..32 {
        for cut in &cuts[scanned..] {
            roots.extend(certified_roots(cut)?);
        }
        roots = sorted_roots(roots).ok()?;
        if roots.len() > 112 {
            return None;
        }
        scanned = cuts.len();
        for p in outer_samples(&roots)? {
            if !domain.contains_real(&p)? {
                continue;
            }
            for (set, _, _) in witnesses(query, &p)? {
                if saturated(&set, widths.as_ref().map(|_| width))? {
                    continue;
                }
                for iv in set.ivs {
                    for end in [iv.lo, iv.hi] {
                        let Finite { val, .. } = end else { return None };
                        let (k, _) = val.integer_part()?;
                        for n in [k, k.checked_add(1)?] {
                            if processed.insert(n) {
                                add_crossings(n, polys, ends, cuts)?;
                            }
                        }
                    }
                }
            }
        }
        if cuts.len() == scanned {
            return Some(());
        }
    }
    None
}

fn add_crossings(
    n: i64,
    polys: &[&BiPoly],
    ends: &[&UniPoly],
    cuts: &mut Vec<UniPoly>,
) -> Option<()> {
    let k = UniPoly::constant(Rat::from_i64(n));
    for bp in polys {
        push_crit_poly(cuts, bp.eval_at_x_poly(&k)?);
    }
    for end in ends {
        push_crit_poly(cuts, end.checked_sub(&k).ok()?);
    }
    Some(())
}

/// When all boundaries split into lines, project the shifted intersections
/// too. This certifies the sign of (right - left - width) on each cell.
fn width_cuts(polys: &[&BiPoly], ends: &[&UniPoly], width: i64) -> Option<Vec<UniPoly>> {
    let mut lines = Vec::new();
    for bp in polys {
        lines.extend(linear_factors(&bp.coeffs)?);
    }
    for end in ends {
        lines.push([end.checked_scale(&Rat::from_i64(-1)).ok()?, UniPoly::one()]);
    }
    let mut cuts = Vec::new();
    for [b, a] in &lines {
        let shifted = [
            b.checked_add(&a.checked_scale(&Rat::from_i64(width)).ok()?)
                .ok()?,
            a.clone(),
        ];
        for other in &lines {
            push_crit_poly(&mut cuts, intersection_cut(&shifted, other)?);
        }
    }
    Some(cuts)
}

/// A ray or a component wider than m+1 already has more than m integers.
/// At equality an open interval may have only m, so require a closed end.
fn saturated(set: &RealSet, width: Option<i64>) -> Option<bool> {
    for iv in &set.ivs {
        let (Finite { val: l, incl: li }, Finite { val: r, incl: ri }) = (&iv.lo, &iv.hi) else {
            return Some(true);
        };
        if let Some(n) = width {
            let shifted = RadNum {
                base: l.base.checked_add(&QuadSurd::integer(n)).ok()?,
                ..l.clone()
            };
            match cmp_rad(&shifted, r)? {
                Ordering::Less => return Some(true),
                Ordering::Equal if *li || *ri => return Some(true),
                _ => {}
            }
        }
    }
    Some(false)
}
