//! Multi-parameter ordering-tree case split for 2..=3 monic linear factors
//! `(x - r_i)^{m_i}` in Part B.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{Condition, Expr, Guard, RelOp, Report, Solution};
use crate::canon::canon;
use crate::canon::interval::canonical_guard;
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;

use super::cases::FactoredParam;
use super::cases_build::{RawBranch, RootGroup, answer_from_sign_chart, finalize_conditional};

/// Builds a complete ternary ordering tree for 2..=3 monic linear factors.
pub(super) fn solve_multi_param(problem: &Expr, fp: &FactoredParam) -> Option<(Solution, Report)> {
    if !fp.lead_factors.is_empty() || fp.factors.len() < 2 || fp.factors.len() > 3 {
        return None;
    }
    let mut lead_sign = fp.lead_scale.cmp(&Rat::zero());
    let mut sym_roots: Vec<(MultiPoly, Expr, u32, u32)> = Vec::new();
    for f in &fp.factors {
        let c1 = f.c1.as_constant()?;
        if c1.is_negative() && f.mult.unsigned_abs() % 2 == 1 {
            lead_sign = lead_sign.reverse();
        }
        let r_mp =
            f.c0.checked_neg()
                .ok()?
                .checked_scale(&c1.checked_recip().ok()?)
                .ok()?;
        let r_expr = canon(&r_mp.to_expr()).ok()?;
        let (nm, dm) = if f.mult > 0 {
            (f.mult.unsigned_abs(), 0)
        } else {
            (0, f.mult.unsigned_abs())
        };
        sym_roots.push((r_mp, r_expr, nm, dm));
    }
    let mut branches = Vec::new();
    let init = vec![vec![0usize]];
    build_order_tree(
        fp,
        lead_sign,
        &sym_roots,
        1,
        init,
        Vec::new(),
        &mut branches,
    )?;
    finalize_conditional(problem, &fp.var, fp.op, branches)
}

#[allow(clippy::too_many_arguments)]
fn build_order_tree(
    fp: &FactoredParam,
    lead_sign: Ordering,
    roots: &[(MultiPoly, Expr, u32, u32)],
    next_idx: usize,
    ordered_groups: Vec<Vec<usize>>,
    guards: Vec<Guard>,
    out: &mut Vec<RawBranch>,
) -> Option<()> {
    if next_idx == roots.len() {
        let mut rg = Vec::with_capacity(ordered_groups.len());
        for grp in &ordered_groups {
            let (mut nm, mut dm) = (0, 0);
            for &k in grp {
                nm += roots[k].2;
                dm += roots[k].3;
            }
            rg.push(RootGroup {
                expr: roots[grp[0]].1.clone(),
                num_mult: nm,
                den_mult: dm,
            });
        }
        let (ans, obl) = answer_from_sign_chart(fp.op, &fp.var, lead_sign, &rg)?;
        out.push(RawBranch {
            condition: Condition::from_guards(guards),
            answer: ans,
            obligation: obl,
        });
        return Some(());
    }
    insert_into_groups(
        fp,
        lead_sign,
        roots,
        next_idx,
        0,
        ordered_groups,
        guards,
        out,
    )
}

#[allow(clippy::too_many_arguments)]
fn insert_into_groups(
    fp: &FactoredParam,
    lead_sign: Ordering,
    roots: &[(MultiPoly, Expr, u32, u32)],
    idx: usize,
    pos: usize,
    groups: Vec<Vec<usize>>,
    guards: Vec<Guard>,
    out: &mut Vec<RawBranch>,
) -> Option<()> {
    if pos == groups.len() {
        let mut next = groups;
        next.push(vec![idx]);
        return build_order_tree(fp, lead_sign, roots, idx + 1, next, guards, out);
    }
    let pivot = groups[pos][0];
    let diff = roots[idx].0.checked_sub(&roots[pivot].0).ok()?;
    if diff.is_zero() {
        let mut eq_g = groups;
        eq_g[pos].push(idx);
        return build_order_tree(fp, lead_sign, roots, idx + 1, eq_g, guards, out);
    }
    if let Some(c) = diff.as_constant() {
        if c.is_negative() {
            let mut lt_g = groups;
            lt_g.insert(pos, vec![idx]);
            return build_order_tree(fp, lead_sign, roots, idx + 1, lt_g, guards, out);
        }
        return insert_into_groups(fp, lead_sign, roots, idx, pos + 1, groups, guards, out);
    }
    let diff_e = diff.to_expr();
    let mut g_lt = guards.clone();
    g_lt.push(canonical_guard(RelOp::Lt, diff_e.clone(), Expr::int(0)).ok()?);
    let mut lt_groups = groups.clone();
    lt_groups.insert(pos, vec![idx]);
    build_order_tree(fp, lead_sign, roots, idx + 1, lt_groups, g_lt, out)?;
    let mut g_eq = guards.clone();
    g_eq.push(canonical_guard(RelOp::Eq, diff_e.clone(), Expr::int(0)).ok()?);
    let mut eq_groups = groups.clone();
    eq_groups[pos].push(idx);
    build_order_tree(fp, lead_sign, roots, idx + 1, eq_groups, g_eq, out)?;
    let mut g_gt = guards;
    g_gt.push(canonical_guard(RelOp::Gt, diff_e, Expr::int(0)).ok()?);
    insert_into_groups(fp, lead_sign, roots, idx, pos + 1, groups, g_gt, out)
}
