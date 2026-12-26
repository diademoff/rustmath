//! Independent TCB verification for upgraded single log-atom substitutions (reciprocal
//! variable bases, commensurate constant factors, radicals, `QuadSurd` `t`-roots, monotone
//! exponential atoms), cross-exp-log steps, and substituted variable-base/cross-exp-log roots.
#![forbid(unsafe_code)]

#[path = "log_atom_subst_verify_helpers.rs"]
mod helpers;

use core::cmp::Ordering;

use crate::ast::{Domain, Expr, RelOp, Step, SymbolId, VerifyFailure};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;

use self::helpers::{
    AtomCtx, PrimeVec, base_pow_surd_tcb, find_atom_tcb, frac_roots_sturm, replace_log_atom_tcb,
    solve_surd_poly_t, surd_pow_eq,
};
use super::domain_filter::rel_parts;
use super::exp_log_ext_verify::{
    base_log_ratio_domain, eval_const_exp_log, log_parts, parse_pow_log_side_tcb,
    reduced_ratio_pair, split_eq_pair, strip_pos_root, substituted_exp_log_zero, surd_log_ratio,
};
use super::exp_subst_common::opaque_diff_is_zero;
use super::exp_subst_eval::{
    eval_const_exp_rat, rat_expr, scale_vec, substituted_exp_surd_equal, vec_to_const_rat,
};
use super::solution::difference_expr;
use super::{domain_check, eval, exact_eval, interval_scan, rational_eval};

fn solve_t_roots_rad_or_log(tl: &Expr, tr: &Expr, t_sym: &SymbolId) -> Option<Vec<QuadSurd>> {
    if let Some((rad, rhs)) = interval_scan::isolated_single_sqrt(tl, tr)
        .or_else(|| interval_scan::isolated_single_sqrt(tr, tl))
    {
        let rs = frac_roots_sturm(&rad, &Expr::pow(rhs.clone(), Expr::int(2)), t_sym)?;
        let nonneg = |e: &Expr, r: &QuadSurd| {
            exact_eval::eval_at_point(e, t_sym, r)
                .and_then(|v| v.sign_real().ok())
                .is_some_and(|s| s != Ordering::Less)
        };
        return Some(
            rs.into_iter()
                .filter(|r| nonneg(&rad, r) && nonneg(&rhs, r))
                .collect(),
        );
    }
    if let Some((a, b, c)) = super::radical_imply::split_two_sqrts(tl, tr) {
        let rs = frac_roots_sturm(
            &interval_scan::sqrt_sum_square(&a, &b, &c),
            &Expr::int(0),
            t_sym,
        )?;
        return Some(
            rs.into_iter()
                .filter(|r| super::radical_empty::satisfies_at_surd(tl, tr, t_sym, r) == Some(true))
                .collect(),
        );
    }
    let (el, er) = super::log_eq_reduce_verify::exponentiate_same_base_tcb(tl, tr)?;
    let rs = frac_roots_sturm(&el, &er, t_sym)?;
    let mut args = Vec::new();
    for side in [tl, tr] {
        collect_log_args(side, &mut args);
    }
    Some(
        rs.into_iter()
            .filter(|r| {
                args.iter().all(|a| {
                    exact_eval::eval_at_point(a, t_sym, r).and_then(|v| v.sign_real().ok())
                        == Some(Ordering::Greater)
                })
            })
            .collect(),
    )
}

fn solve_t_roots_tcb(
    tl: &Expr,
    tr: &Expr,
    t_sym: &SymbolId,
    denoms: &[Expr],
) -> Option<Vec<QuadSurd>> {
    let rs = frac_roots_sturm(tl, tr, t_sym)
        .or_else(|| solve_surd_poly_t(tl, tr, t_sym))
        .or_else(|| solve_t_roots_rad_or_log(tl, tr, t_sym))?;
    let mut out = Vec::new();
    for r in rs {
        if !denoms
            .iter()
            .any(|d| exact_eval::eval_at_point(d, t_sym, &r).is_some_and(|v| v.is_zero()))
            && !out.contains(&r)
        {
            out.push(r);
        }
    }
    Some(out)
}

fn collect_log_args(expr: &Expr, out: &mut Vec<Expr>) {
    if let Some((a, _)) = log_parts(expr) {
        out.push(a.clone());
    }
    match expr {
        Expr::Add(xs) | Expr::Mul(xs) | Expr::Func(_, xs) => {
            xs.iter().for_each(|x| collect_log_args(x, out))
        }
        Expr::Pow(a, b) | Expr::Rel(_, a, b) => {
            collect_log_args(a, out);
            collect_log_args(b, out);
        }
        _ => {}
    }
}

fn negate_clean(expr: &Expr) -> Expr {
    if let Expr::Mul(items) = expr
        && let [Expr::Int(n), rest @ ..] = items.as_slice()
        && n.to_i64() == Some(-1)
    {
        return match rest {
            [] => Expr::int(1),
            [only] => only.clone(),
            _ => Expr::mul(rest.to_vec()),
        };
    }
    Expr::mul(vec![Expr::int(-1), expr.clone()])
}

fn extract_claimed_roots(al: &Expr, ar: &Expr, var: &SymbolId) -> Option<Vec<Expr>> {
    if matches!(al, Expr::Symbol(s) if s == var) && !ar.free_symbols().contains(var) {
        return Some(vec![ar.clone()]);
    }
    if !matches!(ar, Expr::Int(v) if v.is_zero()) {
        return None;
    }
    let fs = match al {
        Expr::Mul(xs) => xs.as_slice(),
        o => core::slice::from_ref(o),
    };
    let mut out = Vec::with_capacity(fs.len());
    for f in fs {
        if matches!(f, Expr::Symbol(s) if s == var) {
            out.push(Expr::int(0));
            continue;
        }
        let Expr::Add(items) = f else { return None };
        let (mut has_x, mut root) = (false, None);
        for it in items {
            if matches!(it, Expr::Symbol(s) if s == var) && !has_x {
                has_x = true;
            } else if !it.free_symbols().contains(var) && root.is_none() {
                root = Some(negate_clean(it));
            } else {
                return None;
            }
        }
        if !has_x {
            return None;
        }
        out.push(root?);
    }
    (!out.is_empty()).then_some(out)
}

fn bijective_match<A, B>(expected: &[A], claimed: &[B], eq: impl Fn(&A, &B) -> bool) -> bool {
    if expected.len() != claimed.len() {
        return false;
    }
    let mut used = vec![false; claimed.len()];
    expected.iter().all(|e| {
        if let Some(i) = claimed
            .iter()
            .enumerate()
            .position(|(i, c)| !used[i] && eq(e, c))
        {
            used[i] = true;
            true
        } else {
            false
        }
    })
}

fn parse_monotone_exp_atom(atom: &Expr, var: &SymbolId) -> Option<(Rat, Rat)> {
    let items = match atom {
        Expr::Add(xs) => xs.as_slice(),
        o => core::slice::from_ref(o),
    };
    let (mut c_exp, mut d_shift) = (None, Rat::zero());
    for it in items {
        if let Some(r) = eval_const_exp_rat(it, 0) {
            d_shift = d_shift.checked_add(&r).ok()?;
            continue;
        }
        if c_exp.is_some() {
            return None;
        }
        let fs = match it {
            Expr::Mul(xs) => xs.as_slice(),
            o => core::slice::from_ref(o),
        };
        let (mut coeff, mut pow) = (Rat::one(), None);
        for f in fs {
            if let Some(r) = eval_const_exp_rat(f, 0) {
                coeff = coeff.checked_mul(&r).ok()?;
            } else if let Expr::Pow(b, e) = f
                && pow.is_none()
            {
                pow = Some((b.as_ref(), e.as_ref()));
            } else {
                return None;
            }
        }
        let (b, e) = pow?;
        if !exact_eval::valid_exp_base(b) || coeff.is_zero() {
            return None;
        }
        if crate::poly::unipoly::UniPoly::from_expr(e, var)
            .ok()
            .flatten()?
            .degree()
            != Some(1)
        {
            return None;
        }
        c_exp = Some(coeff);
    }
    Some((c_exp?, d_shift))
}

fn check_monotone_exp_roots(
    atom_arg: &Expr,
    vals: &[Rat],
    al: &Expr,
    ar: &Expr,
    var: &SymbolId,
) -> Option<VerifyFailure> {
    let (Some((c_exp, d_shift)), Some(claimed)) = (
        parse_monotone_exp_atom(atom_arg, var),
        extract_claimed_roots(al, ar, var),
    ) else {
        return Some(VerifyFailure::NonZeroResidual);
    };
    let solvable: Vec<&Rat> = vals
        .iter()
        .filter(|v| {
            v.checked_sub(&d_shift)
                .and_then(|n| n.checked_div(&c_exp))
                .is_ok_and(|q| q.is_positive())
        })
        .collect();
    let ok = bijective_match(&solvable, &claimed, |v, r| {
        substituted_exp_log_zero(
            &domain_check::substitute_expr(atom_arg, var, r),
            &rat_expr(v),
        )
    });
    (!ok).then_some(VerifyFailure::NonZeroResidual)
}

fn check_nonvar_atom_roots(
    atom_arg: &Expr,
    bp: &PrimeVec,
    t_roots: &[QuadSurd],
    al: &Expr,
    ar: &Expr,
    var: &SymbolId,
) -> Option<VerifyFailure> {
    let Some(vals) = t_roots
        .iter()
        .map(|r| {
            r.b()
                .is_zero()
                .then(|| scale_vec(bp, r.a()).and_then(|s| vec_to_const_rat(&s)))
                .flatten()
        })
        .collect::<Option<Vec<_>>>()
    else {
        return Some(VerifyFailure::NonZeroResidual);
    };
    let fs: Vec<Expr> = vals
        .iter()
        .map(|v| {
            Expr::add(vec![
                atom_arg.clone(),
                Expr::mul(vec![Expr::int(-1), rat_expr(v)]),
            ])
        })
        .collect();
    let expected = if fs.len() == 1 {
        fs[0].clone()
    } else {
        Expr::mul(fs)
    };
    if rational_eval::numerators_equal((&expected, &Expr::int(0)), (al, ar))
        || opaque_diff_is_zero(&difference_expr(al, ar), &expected)
    {
        return None;
    }
    check_monotone_exp_roots(atom_arg, &vals, al, ar, var)
}

/// Independently verifies upgraded `log_atom_subst` steps (`ApplyInjective::LogSameBase`).
pub(crate) fn check_log_atom_subst_step(step: &Step) -> Option<VerifyFailure> {
    let (Some((RelOp::Eq, bl, br)), Some((RelOp::Eq, al, ar))) =
        (rel_parts(&step.before), rel_parts(&step.after))
    else {
        return Some(VerifyFailure::NonZeroResidual);
    };
    let mut syms = bl.free_symbols();
    syms.extend(br.free_symbols());
    let Some(var) = (syms.len() == 1).then(|| syms.into_iter().next()).flatten() else {
        return Some(VerifyFailure::NonZeroResidual);
    };
    let Some((atom_arg, bp, atom_pos)) = find_atom_tcb(&step.before, &var) else {
        return Some(VerifyFailure::NonZeroResidual);
    };
    let (t_sym, mut denoms) = (SymbolId::new("__t_tcb"), Vec::new());
    let ac = AtomCtx {
        var: &var,
        arg: &atom_arg,
        bp: &bp,
        pos: atom_pos,
        t_sym: &t_sym,
    };
    let (Some(tl), Some(tr)) = (
        replace_log_atom_tcb(bl, &ac, &mut denoms),
        replace_log_atom_tcb(br, &ac, &mut denoms),
    ) else {
        return Some(VerifyFailure::NonZeroResidual);
    };
    let Some(t_roots) = solve_t_roots_tcb(&tl, &tr, &t_sym, &denoms).filter(|v| !v.is_empty())
    else {
        return Some(VerifyFailure::NonZeroResidual);
    };
    if matches!(&atom_arg, Expr::Symbol(s) if *s == var) {
        let Some(exp_x) = t_roots
            .iter()
            .map(|r| base_pow_surd_tcb(&bp, r))
            .collect::<Option<Vec<_>>>()
        else {
            return Some(VerifyFailure::NonZeroResidual);
        };
        let Some(claimed) = extract_claimed_roots(al, ar, &var) else {
            return Some(VerifyFailure::NonZeroResidual);
        };
        return (!bijective_match(&exp_x, &claimed, |e, c| {
            eval::eval_diff_is_zero(c, e) || substituted_exp_surd_equal(c, e)
        }))
        .then_some(VerifyFailure::NonZeroResidual);
    }
    check_nonvar_atom_roots(&atom_arg, &bp, &t_roots, al, ar, &var)
}

fn check_log_lift_pair_zero(ls: &Expr, os: &Expr) -> Option<bool> {
    let (arg, base) = log_parts(ls)?;
    let c = eval_const_exp_rat(os, 0)?;
    if !c.denom().to_i64().is_some_and(|d| (1..=4).contains(&d))
        || c.numer().abs().to_i64().is_none_or(|n| n > 8)
    {
        return None;
    }
    let ((u, ae), (v, be)) = (strip_pos_root(arg), strip_pos_root(&base));
    let (uv, vv) = (eval_const_exp_log(&u, 0)?, eval_const_exp_log(&v, 0)?);
    if uv.sign_real().ok() != Some(Ordering::Greater)
        || vv.sign_real().ok() != Some(Ordering::Greater)
        || vv == eval::one_surd()
    {
        return None;
    }
    if c.is_zero() {
        return Some(uv == eval::one_surd());
    }
    let (m, n) = be
        .checked_mul(&c)
        .ok()
        .and_then(|r2| reduced_ratio_pair(&ae, &r2, 6))?;
    surd_pow_eq(&uv, m, &vv, n).then_some(true)
}

pub(super) fn substituted_log_lift_or_cross_zero(left: &Expr, right: &Expr) -> bool {
    for (ls, os) in [(left, right), (right, left)] {
        if let Some(hit) = check_log_lift_pair_zero(ls, os) {
            return hit;
        }
    }
    let (l, r) = split_eq_pair(left, right);
    let (Some((p, k1, r1, b1)), Some((q, k2, r2, b2))) =
        (parse_pow_log_side_tcb(&l), parse_pow_log_side_tcb(&r))
    else {
        return false;
    };
    let Some(ratio) = base_log_ratio_domain(&b1, &b2, &Domain::real()).or_else(|| {
        let (v1, v2) = (eval_const_exp_log(&b1, 0)?, eval_const_exp_log(&b2, 0)?);
        (v1.sign_real().ok() == Some(Ordering::Greater)
            && v2.sign_real().ok() == Some(Ordering::Greater)
            && v1 != eval::one_surd()
            && v2 != eval::one_surd())
        .then(|| surd_log_ratio(&v1, &v2))
        .flatten()
    }) else {
        return false;
    };
    let Some((n1, n2)) = k2
        .checked_mul(&ratio)
        .ok()
        .and_then(|e2| reduced_ratio_pair(&k1, &e2, 4))
    else {
        return false;
    };
    let (Some(pv), Some(qv), Some(r1v), Some(r2v)) = (
        eval_const_exp_log(&p, 0),
        eval_const_exp_log(&q, 0),
        eval_const_exp_log(&r1, 0),
        eval_const_exp_log(&r2, 0),
    ) else {
        return false;
    };
    if [&pv, &qv, &r1v, &r2v]
        .iter()
        .any(|v| v.sign_real().ok() != Some(Ordering::Greater))
    {
        return false;
    }
    let one = eval::one_surd();
    [
        (&r1v, &qv, &pv, &r2v),
        (&pv, &r2v, &r1v, &qv),
        (&pv, &qv, &r1v, &r2v),
        (&r1v, &r2v, &pv, &qv),
    ]
    .iter()
    .any(|&(c1, c2, a, b)| (*c1 == one && *c2 == one) || (*c1 == *c2 && surd_pow_eq(a, n1, b, n2)))
}
