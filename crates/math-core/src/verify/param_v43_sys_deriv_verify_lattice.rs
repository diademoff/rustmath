//! Check lattice counts using the equations of the *active* endpoints.
//! The real projection already excludes collisions and multiplicity changes.
//! Thus an endpoint coinciding identically with a fixed integer remains there.
//! Otherwise its two nearest integer barriers must have no crossing inside
//! the cell. Every new cut is also tested as a singleton by the claim checker.

use super::super::{interval_roots::sorted_critical, interval_scan::cell_samples};
use super::cad::{VQuery1D, v_eval_pred_1d};
use super::num::{VBiPoly, VRad, certified_tcb_roots, cmp_vrad, push_crit, sign_poly_at_vrad};
use super::parse::VVarDom;
use super::setop::VRealSet;
use crate::canon::interval::real_set::Bound::Finite;
use crate::canon::interval::real_set::LatticePoint;
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::{UniPoly, parameter::linear_factors};

pub(super) fn certify(
    q: &VQuery1D,
    domain: &VVarDom,
    polys: &[&VBiPoly],
    ends: &[&UniPoly],
    cuts: &mut Vec<UniPoly>,
) -> Option<()> {
    let count = if let VQuery1D::CardCmp { target, .. } = q {
        *target
    } else {
        0
    };
    let gap = i64::try_from(count).ok()?.checked_add(1)?;
    let mut edges = polys.to_vec();
    let bounds = ends
        .iter()
        .map(|p| VBiPoly::from_coeffs(vec![(*p).clone(), UniPoly::constant(Rat::from_i64(-1))]))
        .collect::<Vec<_>>();
    edges.extend(&bounds);
    let known_gap = separate_widths(&edges, gap, cuts).map(|()| gap);
    let mut split = Vec::new();
    let mut first = 0;
    for _ in 0..40 {
        for cut in &cuts[first..] {
            split.extend(certified_tcb_roots(cut)?);
        }
        split = sorted_critical(split)?;
        if split.len() > 144 {
            return None;
        }
        first = cuts.len();
        for p in cell_samples(&split)? {
            if !domain.contains_real(&p)? {
                continue;
            }
            for set in counted_sets(q, &p)? {
                if enough(&set, known_gap)? {
                    continue;
                }
                for iv in set.ivs {
                    for end in [iv.lo, iv.hi] {
                        let Finite { val, .. } = end else { return None };
                        check_barriers(&val, &p, &edges, cuts)?;
                    }
                }
            }
        }
        if cuts.len() == first {
            return Some(());
        }
    }
    None
}

fn counted_sets(q: &VQuery1D, p: &QuadSurd) -> Option<Vec<VRealSet>> {
    let mut sets = Vec::new();
    for (dom, pred) in q.operands()? {
        let d = dom.eval_at(p, VRad::from_surd)?;
        let good = v_eval_pred_1d(pred, p)?;
        if matches!(q, VQuery1D::ForAll { .. }) {
            return Some(vec![d.diff(&good)?]);
        }
        sets.push(d.intersect(&good)?);
    }
    let [a, b] = sets.as_slice() else {
        return Some(sets);
    };
    let missing = a.diff(b)?;
    match q {
        VQuery1D::SetEq { .. } => Some(vec![missing.union(&b.diff(a)?)?]),
        VQuery1D::SetSubset { nonempty: true, .. } => Some(vec![missing, a.clone()]),
        VQuery1D::SetSubset { .. } => Some(vec![missing]),
        _ => None,
    }
}

fn check_barriers(
    v: &VRad,
    p: &QuadSurd,
    edges: &[&VBiPoly],
    cuts: &mut Vec<UniPoly>,
) -> Option<()> {
    let (floor, exact) = v.integer_part()?;
    for edge in edges {
        let coeffs = edge.eval_param(p)?;
        if coeffs.len() < 2 || !sign_poly_at_vrad(&coeffs, v)?.is_eq() {
            continue;
        }
        let at = |n| edge.eval_at_x_poly(&UniPoly::constant(Rat::from_i64(n)));
        push_crit(cuts, at(floor)?);
        if !exact {
            push_crit(cuts, at(floor.checked_add(1)?)?);
        }
        return Some(());
    }
    None
}

/// Two roots n/d and m/e are separated by k exactly when ne-md = k de.
/// Each denominator is a leading coefficient, already a real projection cut.
fn separate_widths(edges: &[&VBiPoly], k: i64, cuts: &mut Vec<UniPoly>) -> Option<()> {
    let mut fractions = Vec::new();
    for edge in edges {
        fractions.extend(linear_factors(&edge.coeffs)?);
    }
    let mut extra = Vec::new();
    for [n, d] in &fractions {
        for [m, e] in &fractions {
            let ne = n.checked_mul(e).ok()?;
            let md = m.checked_mul(d).ok()?;
            let kde = e
                .checked_mul(d)
                .ok()?
                .checked_scale(&Rat::from_i64(k))
                .ok()?;
            push_crit(
                &mut extra,
                ne.checked_sub(&md).ok()?.checked_sub(&kde).ok()?,
            );
        }
    }
    for cut in extra {
        push_crit(cuts, cut);
    }
    Some(())
}

fn enough(set: &VRealSet, known_gap: Option<i64>) -> Option<bool> {
    for iv in &set.ivs {
        let (Finite { val: a, incl: l }, Finite { val: b, incl: r }) = (&iv.lo, &iv.hi) else {
            return Some(true);
        };
        if let Some(k) = known_gap {
            let mut last = b.clone();
            last.base = last.base.checked_sub(&QuadSurd::integer(k)).ok()?;
            let order = cmp_vrad(a, &last)?;
            if order.is_lt() || (order.is_eq() && (*l || *r)) {
                return Some(true);
            }
        }
    }
    Some(false)
}
