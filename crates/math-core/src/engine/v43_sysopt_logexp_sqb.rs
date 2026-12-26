//! Perfect-square exponential+inequality squeeze systems (LE4b: `[72]`, `[151]`).
#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};

use crate::ast::{Expr, Opts, RelOp, Report, Solution, SymbolId, Unsupported};
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;

use super::super::alg_eq::real_roots;
use super::build_tuple_sol;
use super::common::{
    Tuple, clean, const_rat, dedup_tuples, diff_expr, poly_coeff_1, poly_const, rat_expr,
    sqrt_expr, tuple_ok,
};
use super::logexp::prime_base_power;

/// LE4b: Perfect-square exp+ineq systems (`[72]`, `[151]`).
pub(super) fn try_solve_exp_sq_bound(
    input: &Expr,
    items: &[Expr],
    opts: &Opts,
) -> Result<Option<(Solution, Report)>, Unsupported> {
    if items.len() != 2 || opts.target_var().is_some() {
        return Ok(None);
    }
    let vars: Vec<SymbolId> = items
        .iter()
        .flat_map(Expr::free_symbols)
        .collect::<BTreeSet<_>>()
        .into_iter()
        .collect();
    if vars.len() != 2 {
        return Ok(None);
    }
    let Some((eq, ineq)) = match_eq_ineq_pair(items) else {
        return Ok(None);
    };
    let (vx, vy) = (&vars[0], &vars[1]);
    for (x, y) in [(vx, vy), (vy, vx)] {
        let Some(base) = find_exp_var_base(eq, x).or_else(|| find_exp_var_base(ineq, x)) else {
            continue;
        };
        let u = SymbolId::new("__u_sqb");
        let (Some(eq_mp), Some(ineq_mp)) = (
            rewrite_exp_poly(eq, x, &base, &u, false)?,
            rewrite_exp_poly(ineq, x, &base, &u, true)?,
        ) else {
            continue;
        };
        let ts = if let Some(ts) =
            solve_perfect_sq_ineq_u(&ineq_mp, &eq_mp, &u, y, x, &base, items)?
        {
            dedup_tuples(&vars, ts)
        } else if let Some(t) = solve_lin_quad_squeeze(&ineq_mp, &eq_mp, &u, y, x, &base, items)? {
            vec![t]
        } else {
            continue;
        };
        return Ok(build_tuple_sol(
            input,
            vars.clone(),
            ts,
            "sys_v43_sym_sos",
            Vec::new(),
        ));
    }
    Ok(None)
}

fn match_eq_ineq_pair(items: &[Expr]) -> Option<(&Expr, &Expr)> {
    match (&items[0], &items[1]) {
        (Expr::Rel(RelOp::Eq, _, _), Expr::Rel(RelOp::Le | RelOp::Ge, _, _)) => {
            Some((&items[0], &items[1]))
        }
        (Expr::Rel(RelOp::Le | RelOp::Ge, _, _), Expr::Rel(RelOp::Eq, _, _)) => {
            Some((&items[1], &items[0]))
        }
        _ => None,
    }
}

fn solve_lin_quad_squeeze(
    ineq_mp: &MultiPoly,
    eq_mp: &MultiPoly,
    u: &SymbolId,
    y: &SymbolId,
    x: &SymbolId,
    base: &Rat,
    items: &[Expr],
) -> Result<Option<Tuple>, Unsupported> {
    let Some((c_y, c_u, y2_coeff)) = extract_lin_quad_coeffs(ineq_mp, eq_mp, u, y) else {
        return Ok(None);
    };
    let Ok(ratio_sq) = c_u.checked_div(&c_y).and_then(|r| r.checked_mul(&r)) else {
        return Ok(None);
    };
    let neg_inv = y2_coeff
        .neg_val()
        .checked_recip()
        .unwrap_or_else(|_| Rat::zero());
    let y2_expr = eq_mp
        .coeffs_in(y)
        .get(&0)
        .cloned()
        .unwrap_or_else(MultiPoly::zero)
        .checked_scale(&neg_inv)?;
    let diff_u = MultiPoly::var(u.clone())
        .checked_pow(2)?
        .checked_scale(&ratio_sq)?
        .checked_sub(&y2_expr)?;
    let Some(up) = UniPoly::from_expr(&diff_u.to_expr(), u)? else {
        return Ok(None);
    };
    let Some(u0) = unique_pos_quad_root(&up) else {
        return Ok(None);
    };
    let Some(yr) = u0
        .checked_mul(&c_u.neg_val())
        .ok()
        .and_then(|n| n.checked_div(&c_y).ok())
    else {
        return Ok(None);
    };
    let t = BTreeMap::from([
        (x.clone(), exact_log_expr_ext(&u0, base)),
        (y.clone(), rat_expr(&yr)),
    ]);
    Ok(tuple_ok(items, &t).then_some(t))
}

fn extract_lin_quad_coeffs(
    ineq_mp: &MultiPoly,
    eq_mp: &MultiPoly,
    u: &SymbolId,
    y: &SymbolId,
) -> Option<(Rat, Rat, Rat)> {
    let (c_y, c_u) = (poly_coeff_1(ineq_mp, y, 1), poly_coeff_1(ineq_mp, u, 1));
    let y2_coeff = poly_coeff_1(eq_mp, y, 2);
    let ok = ineq_mp.terms().keys().all(|m| m.values().sum::<u32>() <= 1)
        && !c_y.is_zero()
        && !c_u.is_zero()
        && poly_const(ineq_mp).is_zero()
        && c_y.is_negative() != c_u.is_negative()
        && !y2_coeff.is_zero()
        && eq_mp.degree_in(y) == 2
        && poly_coeff_1(eq_mp, y, 1).is_zero();
    ok.then_some((c_y, c_u, y2_coeff))
}

fn unique_pos_quad_root(up: &UniPoly) -> Option<Rat> {
    if up.degree() != Some(2) || !up.coeff(2).is_positive() {
        return None;
    }
    let b2 = up.coeff(1).checked_mul(&up.coeff(1)).ok()?;
    let ac4 = Rat::from_i64(4)
        .checked_mul(&up.coeff(2))
        .ok()?
        .checked_mul(&up.coeff(0))
        .ok()?;
    if b2.checked_sub(&ac4).ok()? != Rat::zero() {
        return None;
    }
    let two_a = Rat::from_i64(2).checked_mul(&up.coeff(2)).ok()?;
    let u0 = up.coeff(1).neg_val().checked_div(&two_a).ok()?;
    u0.is_positive().then_some(u0)
}

fn solve_perfect_sq_ineq_u(
    ineq_mp: &MultiPoly,
    eq_mp: &MultiPoly,
    u: &SymbolId,
    y: &SymbolId,
    x: &SymbolId,
    base: &Rat,
    items: &[Expr],
) -> Result<Option<Vec<Tuple>>, Unsupported> {
    let target = MultiPoly::var(y.clone())
        .checked_pow(2)?
        .checked_sub(&MultiPoly::var(u.clone()))?
        .checked_pow(2)?;
    if *ineq_mp != target {
        return Ok(None);
    }
    let Some(sub) = sub_even_y_to_u(eq_mp, y, u)? else {
        return Ok(None);
    };
    let Some(up) = UniPoly::from_expr(&sub.to_expr(), u)? else {
        return Ok(None);
    };
    let ext = real_roots(&up)?;
    if ext.unresolved_real {
        return Ok(None);
    }
    let mut tuples = Vec::new();
    for (u_rt, _) in ext.roots {
        let Some(ur) = const_rat(&u_rt).filter(Rat::is_positive) else {
            continue;
        };
        let xv = exact_log_expr_ext(&ur, base);
        let s = clean(&sqrt_expr(rat_expr(&ur)));
        for yv in [clean(&Expr::mul(vec![Expr::int(-1), s.clone()])), s] {
            let t = BTreeMap::from([(x.clone(), xv.clone()), (y.clone(), yv)]);
            if tuple_ok(items, &t) {
                tuples.push(t);
            }
        }
    }
    Ok(Some(tuples))
}

fn sub_even_y_to_u(
    eq_mp: &MultiPoly,
    y: &SymbolId,
    u: &SymbolId,
) -> Result<Option<MultiPoly>, Unsupported> {
    let mut terms = BTreeMap::new();
    for (m, c) in eq_mp.terms() {
        let ye = m.get(y).copied().unwrap_or(0);
        if ye % 2 != 0 {
            return Ok(None);
        }
        let mut nm = m.clone();
        nm.remove(y);
        let ue = nm.get(u).copied().unwrap_or(0) + ye / 2;
        if ue > 0 {
            nm.insert(u.clone(), ue);
        }
        let slot = terms.entry(nm).or_insert_with(Rat::zero);
        *slot = slot.checked_add(c).unwrap_or_else(|_| Rat::zero());
    }
    Ok(Some(MultiPoly::from_terms(terms)?))
}

fn find_exp_var_base(e: &Expr, var: &SymbolId) -> Option<Rat> {
    if let Expr::Pow(b, ex) = e
        && ex.free_symbols().contains(var)
        && let Some(br) = const_rat(b)
        && let Some((pb, _)) = prime_base_power(&br)
    {
        return Some(pb);
    }
    match e {
        Expr::Add(xs) | Expr::Mul(xs) | Expr::Func(_, xs) => {
            xs.iter().find_map(|x| find_exp_var_base(x, var))
        }
        Expr::Pow(b, ex) | Expr::Rel(_, b, ex) => {
            find_exp_var_base(b, var).or_else(|| find_exp_var_base(ex, var))
        }
        _ => None,
    }
}

fn rewrite_exp_poly(
    rel: &Expr,
    var: &SymbolId,
    base: &Rat,
    u: &SymbolId,
    is_le_norm: bool,
) -> Result<Option<MultiPoly>, Unsupported> {
    let Expr::Rel(op, l, r) = rel else {
        return Ok(None);
    };
    let expr = if is_le_norm {
        match op {
            RelOp::Le => diff_expr(l, r),
            RelOp::Ge => diff_expr(r, l),
            _ => return Ok(None),
        }
    } else {
        diff_expr(l, r)
    };
    let mut min_neg = 0i64;
    let Some(rw) = rw_exp_u(&expr, var, base, u, &mut min_neg) else {
        return Ok(None);
    };
    let scaled = if min_neg < 0 {
        let sh = i64::try_from(min_neg.unsigned_abs()).unwrap_or(0);
        Expr::mul(vec![Expr::pow(Expr::Symbol(u.clone()), Expr::int(sh)), rw])
    } else {
        rw
    };
    let Some(mp) = MultiPoly::from_expr(&clean(&scaled))? else {
        return Ok(None);
    };
    Ok((mp.degree_in(var) == 0).then_some(mp))
}

pub(super) fn rw_exp_u(
    e: &Expr,
    var: &SymbolId,
    base: &Rat,
    u: &SymbolId,
    min_neg: &mut i64,
) -> Option<Expr> {
    if let Expr::Pow(b, ex) = e
        && ex.free_symbols().contains(var)
    {
        let br = const_rat(b)?;
        let (pb, bk) = prime_base_power(&br)?;
        if pb != *base {
            return None;
        }
        let lp = UniPoly::from_expr(ex, var).ok()??;
        if lp.degree() != Some(1) || !lp.coeff(1).is_integer() || !lp.coeff(0).is_integer() {
            return None;
        }
        let k = lp.coeff(1).numer().to_i64()?.checked_mul(bk)?;
        let c0 = lp.coeff(0).numer().to_i64()?.checked_mul(bk)?;
        if k.unsigned_abs() > 4 || c0.unsigned_abs() > 6 {
            return None;
        }
        if k < *min_neg {
            *min_neg = k;
        }
        let scale = base.checked_pow(i32::try_from(c0).ok()?).ok()?;
        return Some(Expr::mul(vec![
            rat_expr(&scale),
            Expr::pow(Expr::Symbol(u.clone()), Expr::int(k)),
        ]));
    }
    match e {
        Expr::Add(xs) => Some(Expr::add(
            xs.iter()
                .map(|x| rw_exp_u(x, var, base, u, min_neg))
                .collect::<Option<Vec<_>>>()?,
        )),
        Expr::Mul(xs) => Some(Expr::mul(
            xs.iter()
                .map(|x| rw_exp_u(x, var, base, u, min_neg))
                .collect::<Option<Vec<_>>>()?,
        )),
        Expr::Pow(b, ex) => Some(Expr::pow(
            rw_exp_u(b, var, base, u, min_neg)?,
            ex.as_ref().clone(),
        )),
        _ => Some(e.clone()),
    }
}

pub(super) fn exact_log_expr_ext(val: &Rat, base: &Rat) -> Expr {
    if val.is_one() {
        return Expr::int(0);
    }
    for k in -6i64..=6i64 {
        if let Ok(pw) = base.checked_pow(i32::try_from(k).unwrap_or(0))
            && pw == *val
        {
            return Expr::int(k);
        }
    }
    Expr::log(rat_expr(val), rat_expr(base))
}
