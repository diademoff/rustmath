//! Factorable mixed poly-exp extraction and interval sign evaluation for `ineq_exp_v43`.
#![forbid(unsafe_code)]

use core::cmp::Ordering;
use std::collections::BTreeMap;

use super::super::exp_eq_v43_helpers::{
    PrimeVec, PvCtx, PvPoly, base_primes, flatten_add_signed, flatten_mul, parse_pv_frac, pv_const,
    pv_frac_pow, pv_mul_poly, pv_poly_to_unipoly, surd_prime_vec,
};
use super::super::exp_log_ext::push_unique;
use super::super::exp_subst_common::{
    add_scaled_vec, has_var_exp, scale_vec, vec_ratio, vec_to_const_rat,
};
use super::super::ineq_extra::{finish, flip_op, holds, roots_of, sorted_roots};
use super::super::ineq_varbase::poly_pow;
use super::super::kernels::KernelOutcome;
use super::super::poly_extract::{num_error, rat_expr};
use super::{
    FactoredExp, MixedPt, build_intervals, collect_neg_guards, int_exp, is_bare_x, lift_log,
    pv_frac_to_unis, root_mult, samples_for, sort_and_merge_pts, unit_base_scale, with_calc,
};
use crate::ast::{Constraint, Expr, Interval, RelOp, SymbolId, Unsupported};
use crate::canon::{canon, surd::QuadSurd};
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

struct MulAcc {
    p_num: UniPoly,
    p_den: UniPoly,
    p_poles: Vec<UniPoly>,
    en_pv: PvPoly,
    ed_pv: PvPoly,
}

fn flatten_mul_pow(expr: &Expr, exp: i64, out: &mut Vec<(Expr, i64)>) {
    match expr {
        Expr::Mul(xs) => xs.iter().for_each(|x| flatten_mul_pow(x, exp, out)),
        Expr::Pow(b, e) if !b.free_symbols().is_empty() => {
            if let Some(k) = int_exp(e)
                && let Some(n) = exp.checked_mul(k)
            {
                flatten_mul_pow(b, n, out);
            } else {
                out.push((expr.clone(), exp));
            }
        }
        _ => out.push((expr.clone(), exp)),
    }
}

fn push_mul_factor(
    f: Expr,
    ki: i32,
    var: &SymbolId,
    ctx: &mut PvCtx<'_>,
    acc: &mut MulAcc,
) -> Result<bool, Unsupported> {
    if has_var_exp(&f, var) {
        let Some(frac) = parse_pv_frac(&f, ctx) else {
            return Ok(false);
        };
        let Some((fn_p, fd_p)) = pv_frac_pow(&frac, ki) else {
            return Ok(false);
        };
        if ki < 0 {
            ctx.den_polys.push(frac.0);
            push_unique(&mut ctx.guards, Constraint::non_zero(f.clone()));
        }
        collect_neg_guards(&f, var, &mut ctx.guards);
        let (Some(nn), Some(nd)) = (
            pv_mul_poly(&acc.en_pv, &fn_p),
            pv_mul_poly(&acc.ed_pv, &fd_p),
        ) else {
            return Ok(false);
        };
        (acc.en_pv, acc.ed_pv) = (nn, nd);
        return Ok(true);
    }
    let Some(p) = UniPoly::from_expr(&f, var)? else {
        return Ok(false);
    };
    let pp = poly_pow(&p, ki.unsigned_abs())?;
    if ki > 0 {
        acc.p_num = acc.p_num.checked_mul(&pp)?;
    } else if !p.is_zero() {
        acc.p_poles.push(p);
        push_unique(&mut ctx.guards, Constraint::non_zero(f));
        acc.p_den = acc.p_den.checked_mul(&pp)?;
    } else {
        return Ok(false);
    }
    Ok(true)
}

fn eval_mul_factors(
    flat: Vec<(Expr, i64)>,
    var: &SymbolId,
    op: RelOp,
) -> Result<Option<FactoredExp>, Unsupported> {
    let zero = Rat::zero();
    let mut ctx = PvCtx {
        var,
        delta: &zero,
        shared: None,
        guards: Vec::new(),
        den_polys: Vec::new(),
    };
    let mut acc = MulAcc {
        p_num: UniPoly::one(),
        p_den: UniPoly::one(),
        p_poles: Vec::new(),
        en_pv: pv_const(Rat::one()),
        ed_pv: pv_const(Rat::one()),
    };
    for (f, k) in flat {
        let Some(ki) = i32::try_from(k)
            .ok()
            .filter(|n| (1..=4).contains(&n.unsigned_abs()))
        else {
            return Ok(None);
        };
        if !push_mul_factor(f, ki, var, &mut ctx, &mut acc)? {
            return Ok(None);
        }
    }
    if !ctx.shared.as_ref().is_some_and(is_bare_x) {
        return Ok(None);
    }
    let Some((unit, e_num, e_den, e_poles)) =
        pv_frac_to_unis(&acc.en_pv, &acc.ed_pv, &ctx.den_polys)
    else {
        return Ok(None);
    };
    let guards = ctx.guards;
    let ok = (acc.p_num.degree().unwrap_or(0) >= 1 || acc.p_den.degree().unwrap_or(0) >= 1)
        && (e_num.degree().unwrap_or(0) >= 1 || e_den.degree().unwrap_or(0) >= 1);
    Ok(ok.then_some(FactoredExp {
        op,
        p_num: acc.p_num,
        p_den: acc.p_den,
        p_poles: acc.p_poles,
        e_num,
        e_den,
        e_poles,
        unit,
        shift: zero,
        guards,
    }))
}

pub(super) fn extract_factored_mul(
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Result<Option<FactoredExp>, Unsupported> {
    let (op, target) = if super::super::exp_subst_common::eval_const_rat(right) == Some(Rat::zero())
    {
        (op, left)
    } else if super::super::exp_subst_common::eval_const_rat(left) == Some(Rat::zero()) {
        (flip_op(op), right)
    } else {
        return Ok(None);
    };
    let mut flat = Vec::new();
    flatten_mul_pow(target, 1, &mut flat);
    if flat.len() < 2 {
        return Ok(None);
    }
    eval_mul_factors(flat, var, op)
}

fn collect_sum_groups(
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Result<Option<BTreeMap<PrimeVec, UniPoly>>, Unsupported> {
    let mut raw = Vec::new();
    flatten_add_signed(left, Rat::one(), &mut raw);
    flatten_add_signed(right, Rat::from_i64(-1), &mut raw);
    let mut groups: BTreeMap<PrimeVec, UniPoly> = BTreeMap::new();
    for (s, term) in raw {
        let mut factors = Vec::new();
        flatten_mul(&term, &mut factors);
        let (mut p_acc, mut ev, mut c_acc) = (UniPoly::one(), BTreeMap::new(), s);
        for f in factors {
            if let Expr::Pow(b, e) = f
                && b.free_symbols().is_empty()
                && e.free_symbols().contains(var)
            {
                let (Some(bp), Ok(Some(ep))) = (base_primes(b), UniPoly::from_expr(e, var)) else {
                    return Ok(None);
                };
                if ep.degree() != Some(1) {
                    return Ok(None);
                }
                if !ep.coeff(0).is_zero() {
                    let Some(sc) = scale_vec(&bp, &ep.coeff(0)).and_then(|v| vec_to_const_rat(&v))
                    else {
                        return Ok(None);
                    };
                    c_acc = c_acc.checked_mul(&sc).map_err(num_error)?;
                }
                let Some(()) = add_scaled_vec(&mut ev, &bp, &ep.coeff(1)) else {
                    return Ok(None);
                };
            } else if let Some(p) = UniPoly::from_expr(f, var)? {
                p_acc = p_acc.checked_mul(&p)?;
            } else {
                return Ok(None);
            }
        }
        let slot = groups.entry(ev).or_insert_with(UniPoly::zero);
        *slot = slot.checked_add(&p_acc.checked_scale(&c_acc)?)?;
    }
    groups.retain(|_, p| !p.is_zero());
    Ok(Some(groups))
}

pub(super) fn extract_factored_sum(
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Result<Option<FactoredExp>, Unsupported> {
    let Some(groups) = collect_sum_groups(left, right, var)? else {
        return Ok(None);
    };
    let Some(q) = (groups.len() >= 2)
        .then(|| groups.values().next().cloned())
        .flatten()
    else {
        return Ok(None);
    };
    let Some(ql) = q.leading_coeff().filter(|_| q.degree().unwrap_or(0) >= 1) else {
        return Ok(None);
    };
    let mut e_pv = BTreeMap::new();
    for (v, p) in &groups {
        let r = p
            .leading_coeff()
            .ok_or(Unsupported::OutOfScope("zero"))?
            .checked_div(ql)
            .map_err(num_error)?;
        if q.checked_scale(&r)? != *p {
            return Ok(None);
        }
        e_pv.insert(v.clone(), r);
    }
    let Some((e_num, unit)) = pv_poly_to_unipoly(&e_pv) else {
        return Ok(None);
    };
    Ok(Some(FactoredExp {
        op,
        p_num: q,
        p_den: UniPoly::one(),
        p_poles: Vec::new(),
        e_num,
        e_den: UniPoly::one(),
        e_poles: Vec::new(),
        unit,
        shift: Rat::zero(),
        guards: Vec::new(),
    }))
}

fn collect_exp_pts(
    f: &FactoredExp,
    e_roots: Vec<QuadSurd>,
    pts: &mut Vec<MixedPt>,
) -> Result<bool, Unsupported> {
    for r in sorted_roots(e_roots)? {
        let (mn, md) = (root_mult(&f.e_num, &r)?, root_mult(&f.e_den, &r)?);
        let is_pole = md > 0
            || f.e_poles
                .iter()
                .any(|p| p.eval_surd(&r).is_ok_and(|v| v.is_zero()));
        let (e_flip, is_zero) = ((mn + md) % 2 == 1, !is_pole && mn > 0);
        if let Some(k) = surd_prime_vec(&r).and_then(|pv| vec_ratio(&pv, &f.unit)) {
            let x = k.checked_add(&f.shift).map_err(num_error)?;
            let (surd, log_t) = if f.shift.is_zero() {
                (Some(QuadSurd::from_rat(&x)), None)
            } else {
                (None, Some((r, None)))
            };
            pts.push(MixedPt {
                surd,
                log_t,
                expr: rat_expr(&x),
                is_p: false,
                e_flip,
                is_pole,
                is_zero,
            });
        } else {
            let Some((lx, cmp_info)) = lift_log(&r, &f.unit)? else {
                return Ok(false);
            };
            let expr = if f.shift.is_zero() {
                lx
            } else {
                canon(&Expr::add(vec![lx, rat_expr(&f.shift)]))?
            };
            pts.push(MixedPt {
                surd: None,
                log_t: Some((r, cmp_info)),
                expr,
                is_p: false,
                e_flip,
                is_pole,
                is_zero,
            });
        }
    }
    Ok(true)
}

pub(super) fn finish_factored(
    current: &Expr,
    problem: &Expr,
    var: &SymbolId,
    f: FactoredExp,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let (mut p_crit, mut e_roots) = (Vec::new(), Vec::new());
    for p in [&f.p_num, &f.p_den].into_iter().chain(&f.p_poles) {
        if !p.is_zero() {
            p_crit.extend(roots_of(p)?);
        }
    }
    for p in [&f.e_num, &f.e_den].into_iter().chain(&f.e_poles) {
        if !p.is_zero() {
            for r in roots_of(p)? {
                if r.sign_real()? == Ordering::Greater {
                    e_roots.push(r);
                }
            }
        }
    }
    let p_crit = sorted_roots(p_crit)?;
    let mut pts: Vec<MixedPt> = Vec::new();
    for s in &p_crit {
        let is_pole = f.p_den.eval_surd(s)?.is_zero()
            || f.p_poles
                .iter()
                .any(|p| p.eval_surd(s).is_ok_and(|v| v.is_zero()));
        pts.push(MixedPt {
            surd: Some(s.clone()),
            log_t: None,
            expr: s.to_expr(),
            is_p: true,
            e_flip: false,
            is_pole,
            is_zero: !is_pole && f.p_num.eval_surd(s)?.is_zero(),
        });
    }
    if !collect_exp_pts(&f, e_roots, &mut pts)? {
        return Ok(None);
    }
    let Some(ivs) = eval_factored_ivs(&f, &p_crit, pts)? else {
        return Ok(None);
    };
    let base_e = unit_base_scale(&f.unit).map_or_else(|| Expr::int(2), |(b, _)| rat_expr(&b));
    Ok(with_calc(
        finish(current, var, ivs, f.guards)?,
        problem,
        current,
        Expr::pow(base_e, Expr::Symbol(var.clone())),
    ))
}

fn eval_factored_ivs(
    f: &FactoredExp,
    p_crit: &[QuadSurd],
    pts: Vec<MixedPt>,
) -> Result<Option<Vec<Interval>>, Unsupported> {
    let Some(merged) = sort_and_merge_pts(pts) else {
        return Ok(None);
    };
    let mut p_signs = Vec::new();
    for s in samples_for(p_crit)? {
        let (ds, ns) = (
            f.p_den.eval_surd(&s)?.sign_real()?,
            f.p_num.eval_surd(&s)?.sign_real()?,
        );
        p_signs.push(if ds == Ordering::Less {
            ns.reverse()
        } else {
            ns
        });
    }
    let (e_zero, e_neg) = (
        f.e_num.is_zero(),
        f.e_num.leading_coeff().is_some_and(Rat::is_negative)
            != f.e_den.leading_coeff().is_some_and(Rat::is_negative),
    );
    let cell_ok: Vec<bool> = (0..=merged.len())
        .map(|idx| {
            let (pi, flips) = (
                merged[..idx].iter().filter(|m| m.is_p).count(),
                merged[idx..].iter().filter(|m| m.e_flip).count(),
            );
            holds(
                f.op,
                if e_zero {
                    Ordering::Equal
                } else if (flips % 2 == 1) ^ e_neg {
                    p_signs[pi].reverse()
                } else {
                    p_signs[pi]
                },
            )
        })
        .collect();
    let pt_ok: Vec<bool> = merged
        .iter()
        .map(|m| !m.is_pole && (m.is_zero || e_zero) && holds(f.op, Ordering::Equal))
        .collect();
    build_intervals(&merged, &cell_ok, &pt_ok, |m| Ok(Some(m.expr.clone())))
}
