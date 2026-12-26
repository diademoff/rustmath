//! Homogeneous multi-base substitution solver for `ineq_exp_v43`.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use super::super::exp_eq_v43_helpers::{
    ExpSlot, PrimeVec, PvCtx, collect_shift_deltas, flatten_add_signed, parse_pv_frac, pv_frac_add,
    surd_prime_vec,
};
use super::super::exp_log_ext::push_unique;
use super::super::exp_subst_common::{eval_const_rat, vec_ratio};
use super::super::ineq_extra::{finish, holds, roots_of, sorted_roots};
use super::super::kernels::KernelOutcome;
use super::super::poly_extract::{num_error, rat_expr};
use super::{
    FactoredExp, build_intervals, cmp_log_rat, collect_neg_guards, factored, int_exp, is_bare_x,
    pv_frac_to_unis, root_mult, samples_for, unit_base_scale, with_calc,
};
use crate::ast::{Constraint, Expr, FuncKind, Interval, RelOp, SymbolId, Unsupported};
use crate::canon::{canon, surd::QuadSurd};
use crate::num::Rat;
use crate::poly::{rational::extract_rational, unipoly::UniPoly};

struct ExpSubst {
    deg: u32,
    nonneg_y: bool,
    is_sqrt: bool,
    u_num: UniPoly,
    u_den: UniPoly,
    guards: Vec<Constraint>,
}

fn parse_rad6(expr: &Expr, var: &SymbolId) -> Option<(Rat, usize)> {
    if let Some(r) = eval_const_rat(expr) {
        return Some((r, 0));
    }
    match expr {
        Expr::Symbol(s) if s == var => Some((Rat::one(), 6)),
        Expr::Func(FuncKind::Sqrt, a) if a.len() == 1 && a[0] == Expr::Symbol(var.clone()) => {
            Some((Rat::one(), 3))
        }
        Expr::Func(FuncKind::Root, a) if a.len() == 2 && a[1] == Expr::Symbol(var.clone()) => {
            match int_exp(&a[0])? {
                2 => Some((Rat::one(), 3)),
                3 => Some((Rat::one(), 2)),
                6 => Some((Rat::one(), 1)),
                _ => None,
            }
        }
        Expr::Pow(b, e) if **b == Expr::Symbol(var.clone()) => {
            let d = eval_const_rat(e)?
                .checked_mul(&Rat::from_i64(6))
                .ok()
                .and_then(|r| r.is_integer().then(|| r.numer().to_i64()).flatten())?;
            usize::try_from(d)
                .ok()
                .filter(|&k| k <= 6)
                .map(|k| (Rat::one(), k))
        }
        Expr::Mul(xs) => xs.iter().try_fold((Rat::one(), 0usize), |(c, d), x| {
            let (xc, xd) = parse_rad6(x, var)?;
            if d + xd <= 6 {
                Some((c.checked_mul(&xc).ok()?, d + xd))
            } else {
                None
            }
        }),
        _ => None,
    }
}

pub(super) fn try_pv_exp(
    current: &Expr,
    problem: &Expr,
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let mut deltas = vec![Rat::zero()];
    collect_shift_deltas(left, var, &mut deltas);
    collect_shift_deltas(right, var, &mut deltas);
    for delta in deltas {
        if let Some(out) = try_pv_delta(current, problem, op, left, right, var, delta)? {
            return Ok(Some(out));
        }
    }
    Ok(None)
}

fn try_pv_delta(
    current: &Expr,
    problem: &Expr,
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
    delta: Rat,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let mut ctx = PvCtx {
        var,
        delta: &delta,
        shared: None,
        guards: Vec::new(),
        den_polys: Vec::new(),
    };
    let (Some(lf), Some(rf)) = (
        parse_pv_frac(left, &mut ctx),
        parse_pv_frac(right, &mut ctx),
    ) else {
        return Ok(None);
    };
    let (Some(slot), Some((np, dp))) = (ctx.shared, pv_frac_add(&lf, &rf, -1)) else {
        return Ok(None);
    };
    let Some((unit, e_num, e_den, e_poles)) = pv_frac_to_unis(&np, &dp, &ctx.den_polys) else {
        return Ok(None);
    };
    collect_neg_guards(left, var, &mut ctx.guards);
    collect_neg_guards(right, var, &mut ctx.guards);
    let guards = ctx.guards;
    if is_bare_x(&slot) {
        return factored::finish_factored(
            current,
            problem,
            var,
            FactoredExp {
                op,
                p_num: UniPoly::one(),
                p_den: UniPoly::one(),
                p_poles: Vec::new(),
                e_num,
                e_den,
                e_poles,
                unit,
                shift: delta,
                guards,
            },
        );
    }
    if delta.is_zero() && e_den.degree().unwrap_or(0) == 0 && e_poles.is_empty() {
        let neg = e_num.leading_coeff().is_some_and(Rat::is_negative)
            != e_den.leading_coeff().is_some_and(Rat::is_negative);
        return solve_homog_slot(current, problem, op, &e_num, neg, &unit, &slot, guards, var);
    }
    Ok(None)
}

fn opaque_to_subst(
    u: &Expr,
    var: &SymbolId,
    mut guards: Vec<Constraint>,
) -> Result<Option<ExpSubst>, Unsupported> {
    if let Expr::Func(FuncKind::Sqrt, a) = u
        && a.len() == 1
        && a[0] != Expr::Symbol(var.clone())
        && let Some(rf) = extract_rational(&canon(&a[0])?, var)?
        && rf.denom.degree().unwrap_or(0) == 0
        && let Some(d0) = rf.denom.leading_coeff()
    {
        let neg = Rat::from_i64(-1);
        let (u_num, u_den) = if d0.is_negative() {
            (rf.numer.checked_scale(&neg)?, rf.denom.checked_scale(&neg)?)
        } else {
            (rf.numer, rf.denom)
        };
        push_unique(&mut guards, Constraint::non_negative(a[0].clone()));
        return Ok(Some(ExpSubst {
            deg: 1,
            nonneg_y: false,
            is_sqrt: true,
            u_num,
            u_den,
            guards,
        }));
    }
    extract_rad6_subst(u, var, guards)
}

fn extract_rad6_subst(
    u: &Expr,
    var: &SymbolId,
    mut guards: Vec<Constraint>,
) -> Result<Option<ExpSubst>, Unsupported> {
    let mut raw = Vec::new();
    flatten_add_signed(u, Rat::one(), &mut raw);
    let mut c6: [Rat; 7] = core::array::from_fn(|_| Rat::zero());
    for (s, t) in raw {
        let Some((c, d)) = parse_rad6(&t, var) else {
            return Ok(None);
        };
        c6[d] = c6[d]
            .checked_add(&c.checked_mul(&s).map_err(num_error)?)
            .map_err(num_error)?;
    }
    if !c6[1..].iter().any(|c| !c.is_zero()) {
        return Ok(None);
    }
    let step = [6, 3, 2, 1]
        .into_iter()
        .find(|&st| {
            c6.iter()
                .enumerate()
                .all(|(i, c)| c.is_zero() || i % st == 0)
        })
        .unwrap_or(1);
    let (deg, nonneg_y) = ((6 / step) as u32, (6 / step) % 2 == 0);
    if nonneg_y {
        push_unique(
            &mut guards,
            Constraint::non_negative(Expr::Symbol(var.clone())),
        );
    }
    Ok(Some(ExpSubst {
        deg,
        nonneg_y,
        is_sqrt: false,
        u_num: UniPoly::from_coeffs((0..=6 / step).map(|i| c6[i * step].clone()).collect())?,
        u_den: UniPoly::one(),
        guards,
    }))
}

fn slot_to_subst(
    slot: &ExpSlot,
    var: &SymbolId,
    mut guards: Vec<Constraint>,
) -> Result<Option<ExpSubst>, Unsupported> {
    match slot {
        ExpSlot::Poly(p) => Ok(Some(ExpSubst {
            deg: 1,
            nonneg_y: false,
            is_sqrt: false,
            u_num: p.clone(),
            u_den: UniPoly::one(),
            guards,
        })),
        ExpSlot::Rat(rf, _) => {
            if rf.denom.degree().unwrap_or(0) >= 1 {
                push_unique(&mut guards, Constraint::non_zero(rf.denom.to_expr(var)));
            }
            Ok(Some(ExpSubst {
                deg: 1,
                nonneg_y: false,
                is_sqrt: false,
                u_num: rf.numer.clone(),
                u_den: rf.denom.clone(),
                guards,
            }))
        }
        ExpSlot::Opaque(u) => opaque_to_subst(u, var, guards),
    }
}

fn poly_min_nonneg(poly: &UniPoly) -> Result<Option<Rat>, Unsupported> {
    if poly.leading_coeff().is_none_or(|c| !c.is_positive()) || poly.degree().unwrap_or(0) > 3 {
        return Ok(None);
    }
    let mut min_v = poly.eval_rat(&Rat::zero())?;
    for c in roots_of(&poly.derivative()?)? {
        if c.sign_real()? == Ordering::Greater && c.b().is_zero() {
            min_v = min_v.min(poly.eval_rat(c.a())?);
        }
    }
    Ok(Some(min_v))
}

fn collect_homog_factors(
    poly_t: &UniPoly,
    unit: &PrimeVec,
    sub: &ExpSubst,
    base_rat: &Rat,
    q: i32,
) -> Result<Option<Vec<(UniPoly, usize)>>, Unsupported> {
    let min_u = if sub.nonneg_y && sub.u_den.degree().unwrap_or(0) == 0 {
        poly_min_nonneg(&sub.u_num)?
    } else if sub.is_sqrt {
        Some(Rat::zero())
    } else {
        None
    };
    let (mut factors, mut odd_den) = (Vec::new(), 0usize);
    for r in roots_of(poly_t)? {
        if r.sign_real()? != Ordering::Greater {
            continue;
        }
        let m = root_mult(poly_t, &r)?;
        if let Some(k) = surd_prime_vec(&r).and_then(|pv| vec_ratio(&pv, unit)) {
            let v = if sub.is_sqrt {
                if k.is_negative() {
                    continue;
                } else {
                    k.checked_mul(&k).map_err(num_error)?
                }
            } else {
                k
            };
            factors.push((sub.u_num.checked_sub(&sub.u_den.checked_scale(&v)?)?, m));
            if !sub.is_sqrt && sub.u_den.degree().unwrap_or(0) >= 1 && m % 2 == 1 {
                odd_den += 1;
            }
        } else if let Some(ref mu) = min_u
            && r.b().is_zero()
            && let Ok(rq) = r.a().checked_pow(q)
            && cmp_log_rat(&rq, base_rat, mu) == Some(Ordering::Less)
        {
            continue;
        } else {
            return Ok(None);
        }
    }
    if odd_den % 2 == 1 {
        factors.push((sub.u_den.clone(), 1));
    }
    Ok(Some(factors))
}

#[allow(clippy::too_many_arguments)]
pub(super) fn solve_homog_slot(
    current: &Expr,
    problem: &Expr,
    op: RelOp,
    poly_t: &UniPoly,
    lead_neg: bool,
    unit: &PrimeVec,
    slot: &ExpSlot,
    guards: Vec<Constraint>,
    var: &SymbolId,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some((base_rat, q)) = unit_base_scale(unit) else {
        return Ok(None);
    };
    let Some(sub) = slot_to_subst(slot, var, guards)? else {
        return Ok(None);
    };
    let Some(factors) = collect_homog_factors(poly_t, unit, &sub, &base_rat, q)? else {
        return Ok(None);
    };
    let Some(ivs) = solve_homog_y(op, lead_neg, &sub, &factors)? else {
        return Ok(None);
    };
    Ok(with_calc(
        finish(current, var, ivs, sub.guards)?,
        problem,
        current,
        Expr::pow(rat_expr(&base_rat), slot.to_expr(var)),
    ))
}

fn collect_homog_crit(
    sub: &ExpSubst,
    factors: &[(UniPoly, usize)],
) -> Result<Option<Vec<QuadSurd>>, Unsupported> {
    let mut crit = if sub.nonneg_y {
        vec![QuadSurd::from_rat(&Rat::zero())]
    } else {
        Vec::new()
    };
    for (f, _) in factors {
        if let Ok(rs) = roots_of(f) {
            crit.extend(
                rs.into_iter()
                    .filter(|r| !sub.nonneg_y || r.sign_real().ok() != Some(Ordering::Less)),
            );
        } else if sub.nonneg_y {
            let s0 = f.eval_rat(&Rat::zero())?.cmp(&Rat::zero());
            if s0 == Ordering::Equal || f.leading_coeff().is_none_or(|c| c.cmp(&Rat::zero()) != s0)
            {
                return Ok(None);
            }
            let cp = if s0 == Ordering::Less {
                f.checked_scale(&Rat::from_i64(-1))?
            } else {
                f.clone()
            };
            if !poly_min_nonneg(&cp)?.is_some_and(|m| m.is_positive()) {
                return Ok(None);
            }
        } else {
            return Ok(None);
        }
    }
    if sub.is_sqrt {
        crit.extend(roots_of(&sub.u_num)?);
    }
    if sub.u_den.degree().unwrap_or(0) >= 1 {
        crit.extend(roots_of(&sub.u_den)?);
    }
    Ok(Some(sorted_roots(crit)?))
}

fn solve_homog_y(
    op: RelOp,
    lead_neg: bool,
    sub: &ExpSubst,
    factors: &[(UniPoly, usize)],
) -> Result<Option<Vec<Interval>>, Unsupported> {
    let Some(crit) = collect_homog_crit(sub, factors)? else {
        return Ok(None);
    };
    let check = |y: &QuadSurd| -> Result<bool, Unsupported> {
        if (sub.nonneg_y && y.sign_real()? == Ordering::Less)
            || (sub.is_sqrt && sub.u_num.eval_surd(y)?.sign_real()? == Ordering::Less)
            || sub.u_den.eval_surd(y)?.is_zero()
        {
            return Ok(false);
        }
        let mut s = if lead_neg {
            Ordering::Less
        } else {
            Ordering::Greater
        };
        for (f, m) in factors {
            match f.eval_surd(y)?.sign_real()? {
                Ordering::Equal => return Ok(holds(op, Ordering::Equal)),
                Ordering::Less if m % 2 == 1 => s = s.reverse(),
                _ => {}
            }
        }
        Ok(holds(op, s))
    };
    let (cell_ok, pt_ok) = (
        samples_for(&crit)?
            .iter()
            .map(check)
            .collect::<Result<Vec<_>, _>>()?,
        crit.iter().map(check).collect::<Result<Vec<_>, _>>()?,
    );
    build_intervals(&crit, &cell_ok, &pt_ok, |y| {
        Ok(Some(y.checked_pow(sub.deg)?.to_expr()))
    })
}
