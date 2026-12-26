//! Independent TCB multi-parameter (2..=3 monic linear factors) branch verifier
//! using symbolic sign certificates over `Domain`.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{Domain, Endpoint, Interval, RelOp, Root};
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;

use super::super::sym_surd::{Sign, SymQuadSurd};
use super::super::sym_surd_check::{sign_of, sym_expr, zero_constraints};
use super::alg::rel_holds;
use super::part_b::VFactored;

#[derive(Clone, Debug)]
struct OrderedGroup {
    root: MultiPoly,
    num_mult: u32,
    den_mult: u32,
}

pub(super) fn verify_intervals_multiparam(
    vf: &VFactored,
    domain: &Domain,
    intervals: &[Interval],
) -> Option<bool> {
    let (lead, groups) = order_multiparam_groups(vf, domain)?;
    let expected = multiparam_cells(vf.op, lead, &groups);
    if expected.len() != intervals.len() {
        return Some(false);
    }
    let zeros = zero_constraints(domain);
    for (iv, (lo_i, lo_inc, hi_i, hi_inc)) in intervals.iter().zip(&expected) {
        if iv.lower().is_inclusive() != *lo_inc || iv.upper().is_inclusive() != *hi_inc {
            return Some(false);
        }
        if !match_sym_ep(iv.lower().endpoint(), *lo_i, true, &groups, &zeros)
            || !match_sym_ep(iv.upper().endpoint(), *hi_i, false, &groups, &zeros)
        {
            return Some(false);
        }
    }
    Some(true)
}

pub(super) fn verify_empty_multiparam(vf: &VFactored, domain: &Domain) -> Option<bool> {
    let (lead, groups) = order_multiparam_groups(vf, domain)?;
    Some(multiparam_cells(vf.op, lead, &groups).is_empty())
}

pub(super) fn verify_roots_multiparam(
    vf: &VFactored,
    domain: &Domain,
    roots: &[Root],
) -> Option<bool> {
    let (lead, groups) = order_multiparam_groups(vf, domain)?;
    if lead == Ordering::Equal {
        return Some(false);
    }
    let zeros = zero_constraints(domain);
    let expected: Vec<&OrderedGroup> = groups
        .iter()
        .filter(|g| g.num_mult > 0 && g.den_mult == 0)
        .collect();
    if expected.len() != roots.len() {
        return Some(false);
    }
    let mut used = vec![false; expected.len()];
    for r in roots {
        let sym = sym_expr(&r.expr)?;
        let pos = expected.iter().enumerate().position(|(i, g)| {
            !used[i]
                && u32::from(r.multiplicity) == g.num_mult
                && sym
                    .checked_sub(&SymQuadSurd::from_poly(g.root.clone()))
                    .ok()
                    .is_some_and(|d| d.is_zero_mod(&zeros).unwrap_or(false))
        })?;
        used[pos] = true;
    }
    Some(true)
}

fn order_multiparam_groups(
    vf: &VFactored,
    domain: &Domain,
) -> Option<(Ordering, Vec<OrderedGroup>)> {
    if vf.zero_den || !vf.lead_factors.is_empty() {
        return None;
    }
    let mut lead = if vf.zero_num {
        Ordering::Equal
    } else {
        vf.lead_scale.cmp(&Rat::zero())
    };
    let mut groups: Vec<OrderedGroup> = Vec::new();
    for f in &vf.factors {
        let c1 = f.c1.as_constant()?;
        if c1.is_negative() && f.mult.unsigned_abs() % 2 == 1 {
            lead = lead.reverse();
        }
        let r_mp =
            f.c0.checked_neg()
                .ok()?
                .checked_scale(&c1.checked_recip().ok()?)
                .ok()?;
        let (nm, dm) = if f.mult > 0 {
            (f.mult.unsigned_abs(), 0)
        } else {
            (0, f.mult.unsigned_abs())
        };
        insert_ordered_group(&mut groups, r_mp, nm, dm, domain)?;
    }
    Some((lead, groups))
}

fn insert_ordered_group(
    groups: &mut Vec<OrderedGroup>,
    root: MultiPoly,
    nm: u32,
    dm: u32,
    domain: &Domain,
) -> Option<()> {
    for idx in 0..groups.len() {
        let diff = root.checked_sub(&groups[idx].root).ok()?;
        match sign_of(domain, &diff)? {
            Sign::Zero => {
                groups[idx].num_mult += nm;
                groups[idx].den_mult += dm;
                return Some(());
            }
            Sign::Negative => {
                groups.insert(
                    idx,
                    OrderedGroup {
                        root,
                        num_mult: nm,
                        den_mult: dm,
                    },
                );
                return Some(());
            }
            Sign::Positive => continue,
            _ => return None,
        }
    }
    groups.push(OrderedGroup {
        root,
        num_mult: nm,
        den_mult: dm,
    });
    Some(())
}

fn multiparam_cells(
    op: RelOp,
    lead: Ordering,
    groups: &[OrderedGroup],
) -> Vec<(Option<usize>, bool, Option<usize>, bool)> {
    let mut open = Vec::with_capacity(groups.len() + 1);
    let mut pts = Vec::with_capacity(groups.len());
    if lead == Ordering::Equal {
        let holds = rel_holds(op, Ordering::Equal);
        open.resize(groups.len() + 1, holds);
        for g in groups {
            pts.push(holds && g.den_mult == 0);
        }
    } else {
        let odd = groups
            .iter()
            .filter(|g| (g.num_mult + g.den_mult) % 2 == 1)
            .count();
        let mut cur = if odd % 2 == 1 { lead.reverse() } else { lead };
        open.push(rel_holds(op, cur));
        for g in groups {
            pts.push(g.den_mult == 0 && rel_holds(op, Ordering::Equal));
            if (g.num_mult + g.den_mult) % 2 == 1 {
                cur = cur.reverse();
            }
            open.push(rel_holds(op, cur));
        }
    }
    coalesce_sym_cells(groups.len(), &open, &pts)
}

fn coalesce_sym_cells(
    n: usize,
    open: &[bool],
    pts: &[bool],
) -> Vec<(Option<usize>, bool, Option<usize>, bool)> {
    let mut out = Vec::new();
    let mut cur_lo: Option<(Option<usize>, bool)> = open[0].then_some((None, false));
    for i in 0..n {
        match (cur_lo.take(), pts[i], open[i + 1]) {
            (Some(lo), true, true) => cur_lo = Some(lo),
            (Some((l, li)), true, false) => out.push((l, li, Some(i), true)),
            (Some((l, li)), false, true) => {
                out.push((l, li, Some(i), false));
                cur_lo = Some((Some(i), false));
            }
            (Some((l, li)), false, false) => out.push((l, li, Some(i), false)),
            (None, true, true) => cur_lo = Some((Some(i), true)),
            (None, true, false) => out.push((Some(i), true, Some(i), true)),
            (None, false, true) => cur_lo = Some((Some(i), false)),
            (None, false, false) => {}
        }
    }
    if let Some((l, li)) = cur_lo {
        out.push((l, li, None, false));
    }
    out
}

fn match_sym_ep(
    ep: &Endpoint,
    idx: Option<usize>,
    is_lo: bool,
    groups: &[OrderedGroup],
    zeros: &[MultiPoly],
) -> bool {
    match (ep, idx) {
        (Endpoint::NegInf, None) if is_lo => true,
        (Endpoint::PosInf, None) if !is_lo => true,
        (Endpoint::Finite(expr), Some(i)) => {
            let Some(sym) = sym_expr(expr) else {
                return false;
            };
            let target = SymQuadSurd::from_poly(groups[i].root.clone());
            sym.checked_sub(&target)
                .ok()
                .is_some_and(|d| d.is_zero_mod(zeros).unwrap_or(false))
        }
        _ => false,
    }
}
