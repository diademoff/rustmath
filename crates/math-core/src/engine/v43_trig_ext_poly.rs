//! Pure periodic 1-variable trigonometric equation solver entrypoint:
//! linearization, sum-to-product grouping, angle utilities, and dispatch
//! to tangent, substitution, single-atom, bivariate, and Weierstrass routes.

#![forbid(unsafe_code)]

use crate::ast::{Expr, FuncKind, RelOp, SymbolId};
use crate::canon::{canon, canon_expand};
use crate::num::{Int, Rat};

use super::super::poly_extract::rat_expr;
use super::common::{
    AngleLin, Family, PeriodUnit, compute_period, diff_expr, flatten_mul, fold_trig_consts,
    is_circ, linear_angle, map_expr, neg_expr, pi_expr, prod_expr, sum_expr,
};
use super::ms::{Ms, ms_from_expr, ms_i64, ms_mul, ms_neg, ms_to_expr};
use super::ms_poly::lift_trig_value;
use super::nested::{try_nested_trig_eq, try_pair_factor_extract};
use super::poly_lin::{LinTerm, parse_lin_terms, try_basic_or_equal};
use super::poly_sc::try_bivariate_sc_factor;
use super::poly_sub::{try_sin_pm_cos_subst, try_single_atom_ms_poly};
use super::poly_tan::try_tan_identities;
use super::poly_weier::{filter_and_dedup, try_weierstrass_eq};

pub(super) use super::poly_lin::linearize_trig;

/// Solves a purely periodic 1-variable trig equation `left = right`, returning
/// domain-filtered, deduplicated `Family` branches (`Vec::new()` for empty set).
pub(super) fn solve_periodic_eq(eq: &Expr, var: &SymbolId) -> Option<Vec<Family>> {
    let Expr::Rel(RelOp::Eq, left, right) = eq else {
        return None;
    };
    let diff = diff_expr(&fold_trig_consts(left), &fold_trig_consts(right));
    let prob_per = compute_period(&diff, var)?;
    let raw = try_tan_identities(&diff, var)
        .or_else(|| try_nested_trig_eq(&diff, var))
        .or_else(|| try_pair_factor_extract(&diff, var))
        .or_else(|| try_linearized_routes(&diff, var))
        .or_else(|| try_sin_pm_cos_subst(&diff, var))
        .or_else(|| try_single_atom_ms_poly(&diff, var))
        .or_else(|| try_bivariate_sc_factor(&diff, var))
        .or_else(|| try_weierstrass_eq(&diff, var))?;
    filter_and_dedup(eq, var, &prob_per, raw)
}

fn try_linearized_routes(diff: &Expr, var: &SymbolId) -> Option<Vec<Family>> {
    let norm = linearize_trig(diff, var);
    let expanded = canon_expand(&fold_trig_consts(&norm)).ok()?;
    if let Some(fams) = try_basic_or_equal(&expanded, var) {
        return Some(fams);
    }
    if let Some(fams) = try_sum_to_product_group(&expanded, var) {
        return Some(fams);
    }
    if expanded != *diff
        && let Some(fams) = try_single_atom_ms_poly(&expanded, var)
    {
        return Some(fams);
    }
    None
}

fn try_sum_to_product_group(expanded: &Expr, var: &SymbolId) -> Option<Vec<Family>> {
    let (terms, csum) = parse_lin_terms(expanded, var)?;
    if !csum.is_empty() || !(3..=6).contains(&terms.len()) {
        return None;
    }
    for i in 0..terms.len() {
        for j in (i + 1)..terms.len() {
            let Some((fk_c, ang_c, fk_o, ang_o, scale)) = pair_sum_to_prod(&terms[i], &terms[j])
            else {
                continue;
            };
            let rest: Vec<&LinTerm> = terms
                .iter()
                .enumerate()
                .filter(|&(idx, _)| idx != i && idx != j)
                .map(|(_, t)| t)
                .collect();
            for (common, other) in [
                ((fk_c, &ang_c), (fk_o, &ang_o)),
                ((fk_o, &ang_o), (fk_c, &ang_c)),
            ] {
                if let Some(fams) = finish_group_factor(&rest, common, other, &scale, var) {
                    return Some(fams);
                }
            }
        }
    }
    None
}

fn finish_group_factor(
    rest: &[&LinTerm],
    common: (FuncKind, &AngleLin),
    other: (FuncKind, &AngleLin),
    scale: &Ms,
    var: &SymbolId,
) -> Option<Vec<Family>> {
    let mut q_terms = vec![Expr::mul(vec![
        ms_to_expr(scale),
        Expr::func(other.0, vec![build_angle_expr(other.1, var)]),
    ])];
    if rest.len() == 1 {
        if rest[0].kind != common.0 || !same_angle(&rest[0].ang, common.1) {
            return None;
        }
        q_terms.push(ms_to_expr(&rest[0].coeff));
    } else if rest.len() == 2 {
        let (fc, ac, fo, ao, sc2) = pair_sum_to_prod(rest[0], rest[1])?;
        let (fk, ang) = if fc == common.0 && same_angle(&ac, common.1) {
            (fo, ao)
        } else if fo == common.0 && same_angle(&ao, common.1) {
            (fc, ac)
        } else {
            return None;
        };
        q_terms.push(Expr::mul(vec![
            ms_to_expr(&sc2),
            Expr::func(fk, vec![build_angle_expr(&ang, var)]),
        ]));
    } else {
        return None;
    }
    let mut out = lift_trig_value(common.0, &Expr::int(0), common.1)?;
    let q_eq = Expr::rel(RelOp::Eq, sum_expr(q_terms), Expr::int(0));
    out.extend(solve_periodic_eq(&q_eq, var)?);
    Some(out)
}

fn pair_sum_to_prod(
    t1: &LinTerm,
    t2: &LinTerm,
) -> Option<(FuncKind, AngleLin, FuncKind, AngleLin, Ms)> {
    if t1.kind != t2.kind {
        return None;
    }
    let same = t1.coeff == t2.coeff;
    if !same && t1.coeff != ms_neg(&t2.coeff) {
        return None;
    }
    let (m_ang, d_ang) = half_sum_diff(&t1.ang, &t2.ang)?;
    let (fm, fd, sgn) = match (t1.kind, same) {
        (FuncKind::Sin, true) => (FuncKind::Sin, FuncKind::Cos, 2),
        (FuncKind::Sin, false) => (FuncKind::Cos, FuncKind::Sin, 2),
        (FuncKind::Cos, true) => (FuncKind::Cos, FuncKind::Cos, 2),
        _ => (FuncKind::Sin, FuncKind::Sin, -2),
    };
    Some((fm, m_ang, fd, d_ang, ms_mul(&t1.coeff, &ms_i64(sgn))?))
}

fn half_sum_diff(a: &AngleLin, b: &AngleLin) -> Option<(AngleLin, AngleLin)> {
    let half = Rat::new(Int::one(), Int::from_i64(2)).ok()?;
    let (ms, ds) = match (&a.slope, &b.slope) {
        (PeriodUnit::Rat(s1), PeriodUnit::Rat(s2)) => (
            PeriodUnit::Rat(s1.checked_add(s2).ok()?.checked_mul(&half).ok()?),
            PeriodUnit::Rat(s1.checked_sub(s2).ok()?.checked_mul(&half).ok()?),
        ),
        (PeriodUnit::Pi(s1), PeriodUnit::Pi(s2)) => (
            PeriodUnit::Pi(s1.checked_add(s2).ok()?.checked_mul(&half).ok()?),
            PeriodUnit::Pi(s1.checked_sub(s2).ok()?.checked_mul(&half).ok()?),
        ),
        _ => return None,
    };
    let is_z = |s: &PeriodUnit| match s {
        PeriodUnit::Rat(r) | PeriodUnit::Pi(r) => r.is_zero(),
    };
    if is_z(&ms) || is_z(&ds) {
        return None;
    }
    let mb = canon(&Expr::mul(vec![
        Expr::rat(1, 2),
        Expr::add(vec![a.shift.clone(), b.shift.clone()]),
    ]))
    .ok()?;
    let db = canon(&Expr::mul(vec![
        Expr::rat(1, 2),
        diff_expr(&a.shift, &b.shift),
    ]))
    .ok()?;
    Some((
        AngleLin {
            slope: ms,
            shift: mb,
        },
        AngleLin {
            slope: ds,
            shift: db,
        },
    ))
}

pub(super) fn same_angle(a: &AngleLin, b: &AngleLin) -> bool {
    a.slope == b.slope && canon(&diff_expr(&a.shift, &b.shift)).ok() == Some(Expr::int(0))
}

pub(super) fn build_angle_expr(ang: &AngleLin, var: &SymbolId) -> Expr {
    let kx = match &ang.slope {
        PeriodUnit::Rat(r) if r.is_one() => Expr::Symbol(var.clone()),
        PeriodUnit::Rat(r) => Expr::mul(vec![rat_expr(r), Expr::Symbol(var.clone())]),
        PeriodUnit::Pi(r) => Expr::mul(vec![pi_expr(r), Expr::Symbol(var.clone())]),
    };
    if ang.shift == Expr::int(0) {
        kx
    } else {
        Expr::add(vec![kx, ang.shift.clone()])
    }
}

pub(super) fn find_base_angle(expr: &Expr, var: &SymbolId) -> Option<AngleLin> {
    let mut angles = Vec::new();
    let _ = map_expr(expr, &mut |e| {
        if let Expr::Func(k, a) = e
            && is_circ(*k)
            && a.len() == 1
            && let Some(lin) = linear_angle(&a[0], var)
        {
            angles.push(lin);
        }
        None
    });
    let mag = |s: &PeriodUnit| match s {
        PeriodUnit::Rat(r) | PeriodUnit::Pi(r) => r.abs(),
    };
    let mut best = angles
        .into_iter()
        .min_by(|a, b| mag(&a.slope).cmp(&mag(&b.slope)))?;
    match &best.slope {
        PeriodUnit::Rat(r) if r.is_negative() => {
            best.slope = PeriodUnit::Rat(r.neg_val());
            best.shift = canon(&neg_expr(best.shift)).ok()?;
        }
        PeriodUnit::Pi(r) if r.is_negative() => {
            best.slope = PeriodUnit::Pi(r.neg_val());
            best.shift = canon(&neg_expr(best.shift)).ok()?;
        }
        _ => {}
    }
    Some(best)
}

pub(super) fn split_ms_coeff(term: &Expr) -> Option<(Ms, Expr)> {
    let mut facs = Vec::new();
    flatten_mul(term, &mut facs);
    let (mut c, mut rest) = (ms_i64(1), Vec::new());
    for f in facs {
        if let Some(m) = ms_from_expr(&f, 0) {
            c = ms_mul(&c, &m)?;
        } else {
            rest.push(f);
        }
    }
    Some((c, prod_expr(rest)))
}
