//! Family C2-vieta: Quadratic Vieta parameter systems (`[35]`, `[36]`, `[38]`,
//! `[40]`, `[41]`, `[146]`, `[232]`, `[239]`).
#![forbid(unsafe_code)]

use std::collections::BTreeSet;

use crate::ast::{Expr, FuncKind, Opts, RelOp, Report, Solution, SymbolId, Unsupported};
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;

use super::common::{
    Tuple, const_rat, dedup_tuples, diff_expr, func_args, intersect_intervals, poly_coeff_1,
    poly_coeff_2, rat_expr, solve_poly_ineq, solve_quad_rat, tuple_ok,
};
use super::{build_interval_sol, build_tuple_sol};

/// Attempts to solve a quadratic Vieta parameter system or explicit Vieta tuple system.
pub(super) fn try_solve(
    input: &Expr,
    opts: &Opts,
) -> Result<Option<(Solution, Report)>, Unsupported> {
    let Expr::System(items) = input else {
        return Ok(None);
    };
    if !(2..=6).contains(&items.len()) {
        return Ok(None);
    }
    if let Some(res) = try_solve_explicit_vieta_tuple(input, items, opts)? {
        return Ok(Some(res));
    }
    try_solve_param_vieta(input, items, opts)
}

/// V2: `{x_1 + x_2 = L1(a), x_1 * x_2 = L2(a), |x_1 - x_2| = K}` (`[239]`).
fn try_solve_explicit_vieta_tuple(
    input: &Expr,
    items: &[Expr],
    opts: &Opts,
) -> Result<Option<(Solution, Report)>, Unsupported> {
    if items.len() != 3 || opts.target_var().is_some() {
        return Ok(None);
    }
    let (x1, x2) = (SymbolId::new("x_1"), SymbolId::new("x_2"));
    let Some((param, sp, pp, k)) = parse_explicit_vieta_eqs(items, &x1, &x2) else {
        return Ok(None);
    };
    if k.is_negative() {
        return Ok(build_tuple_sol(
            input,
            vec![param, x1, x2],
            Vec::new(),
            "sys_v43_side_ineq",
            Vec::new(),
        ));
    }
    let Ok(k2) = k.checked_mul(&k) else {
        return Ok(None);
    };
    let diff_sq = sp
        .checked_mul(&sp)?
        .checked_sub(&pp.checked_scale(&Rat::from_i64(4))?)?
        .checked_sub(&UniPoly::constant(k2))?;
    if diff_sq.is_zero() {
        return Ok(None);
    }
    let ext = super::super::alg_eq::real_roots(&diff_sq)?;
    if ext.unresolved_real {
        return Ok(None);
    }
    let Some(tuples) = expand_vieta_a_roots(items, &param, &x1, &x2, &sp, &pp, ext.roots)? else {
        return Ok(None);
    };
    let vars = vec![param, x1, x2];
    Ok(build_tuple_sol(
        input,
        vars.clone(),
        dedup_tuples(&vars, tuples),
        "sys_v43_side_ineq",
        Vec::new(),
    ))
}

fn parse_explicit_vieta_eqs(
    items: &[Expr],
    x1: &SymbolId,
    x2: &SymbolId,
) -> Option<(SymbolId, UniPoly, UniPoly, Rat)> {
    let mut syms: BTreeSet<SymbolId> = items.iter().flat_map(Expr::free_symbols).collect();
    if !syms.remove(x1) || !syms.remove(x2) || syms.len() != 1 {
        return None;
    }
    let param = syms.into_iter().next()?;
    let (mut s_poly, mut p_poly, mut k_val) = (None, None, None);
    for it in items {
        if let Some(k) = match_abs_diff_eq(it, x1, x2) {
            k_val = Some(k);
        } else if let Some(s) = match_lin_sum_eq(it, x1, x2, &param) {
            s_poly = Some(s);
        } else {
            p_poly = Some(match_prod_eq(it, x1, x2, &param)?);
        }
    }
    Some((param, s_poly?, p_poly?, k_val?))
}

fn expand_vieta_a_roots(
    items: &[Expr],
    param: &SymbolId,
    x1: &SymbolId,
    x2: &SymbolId,
    sp: &UniPoly,
    pp: &UniPoly,
    roots: Vec<(Expr, u8)>,
) -> Result<Option<Vec<Tuple>>, Unsupported> {
    let mut tuples = Vec::new();
    for (a_expr, _) in roots {
        let Some(a_rat) = const_rat(&a_expr) else {
            return Ok(None);
        };
        let s_v = sp.eval_rat(&a_rat)?;
        let p_v = pp.eval_rat(&a_rat)?;
        let Some(x_rts) = solve_quad_rat(&Rat::one(), &s_v.neg_val(), &p_v) else {
            continue;
        };
        for r1 in &x_rts {
            for r2 in &x_rts {
                let mut t = Tuple::new();
                t.insert(param.clone(), rat_expr(&a_rat));
                t.insert(x1.clone(), r1.clone());
                t.insert(x2.clone(), r2.clone());
                if tuple_ok(items, &t) {
                    tuples.push(t);
                }
            }
        }
    }
    Ok(Some(tuples))
}

fn match_abs_diff_eq(rel: &Expr, x1: &SymbolId, x2: &SymbolId) -> Option<Rat> {
    let Expr::Rel(RelOp::Eq, l, r) = rel else {
        return None;
    };
    let (abs_e, c) = match (l.as_ref(), r.as_ref()) {
        (Expr::Func(FuncKind::Abs, a), rhs) if a.len() == 1 => (&a[0], const_rat(rhs)?),
        (lhs, Expr::Func(FuncKind::Abs, a)) if a.len() == 1 => (&a[0], const_rat(lhs)?),
        _ => return None,
    };
    let mp = MultiPoly::from_expr(abs_e).ok()??;
    let d1 = MultiPoly::var(x1.clone())
        .checked_sub(&MultiPoly::var(x2.clone()))
        .ok()?;
    let d2 = MultiPoly::var(x2.clone())
        .checked_sub(&MultiPoly::var(x1.clone()))
        .ok()?;
    (mp == d1 || mp == d2).then_some(c)
}

fn match_lin_sum_eq(rel: &Expr, x1: &SymbolId, x2: &SymbolId, p: &SymbolId) -> Option<UniPoly> {
    let Expr::Rel(RelOp::Eq, l, r) = rel else {
        return None;
    };
    let mp = MultiPoly::from_expr(&diff_expr(l, r)).ok()??;
    let c1 = poly_coeff_1(&mp, x1, 1);
    let c2 = poly_coeff_1(&mp, x2, 1);
    if c1.is_zero() || c1 != c2 {
        return None;
    }
    let rem = mp
        .checked_sub(&MultiPoly::var(x1.clone()).checked_scale(&c1).ok()?)
        .ok()?
        .checked_sub(&MultiPoly::var(x2.clone()).checked_scale(&c2).ok()?)
        .ok()?;
    UniPoly::from_expr(&rem.to_expr(), p)
        .ok()??
        .checked_scale(&c1.neg_val().checked_recip().ok()?)
        .ok()
}

fn match_prod_eq(rel: &Expr, x1: &SymbolId, x2: &SymbolId, p: &SymbolId) -> Option<UniPoly> {
    let Expr::Rel(RelOp::Eq, l, r) = rel else {
        return None;
    };
    let mp = MultiPoly::from_expr(&diff_expr(l, r)).ok()??;
    let c = poly_coeff_2(&mp, x1, x2);
    if c.is_zero() {
        return None;
    }
    let term = MultiPoly::var(x1.clone())
        .checked_mul(&MultiPoly::var(x2.clone()))
        .ok()?
        .checked_scale(&c)
        .ok()?;
    let rem = mp.checked_sub(&term).ok()?;
    UniPoly::from_expr(&rem.to_expr(), p)
        .ok()??
        .checked_scale(&c.neg_val().checked_recip().ok()?)
        .ok()
}

/// V1: Quadratic `A(a)x^2 + B(a)x + C(a) = 0` (or factored `= A(a)(x-x_1)(x-x_2)`) + root conds.
fn try_solve_param_vieta(
    input: &Expr,
    items: &[Expr],
    opts: &Opts,
) -> Result<Option<(Solution, Report)>, Unsupported> {
    let (x, x1, x2) = (
        SymbolId::new("x"),
        SymbolId::new("x_1"),
        SymbolId::new("x_2"),
    );
    let Some((param, (pa, pb, pc), conds)) = split_param_vieta_items(items, opts, &x, &x1, &x2)?
    else {
        return Ok(None);
    };
    let disc = pb
        .checked_mul(&pb)?
        .checked_sub(&pa.checked_mul(&pc)?.checked_scale(&Rat::from_i64(4))?)?;
    let (Some(iv_nz), Some(iv_disc)) = (
        solve_poly_ineq(&pa, RelOp::Neq),
        solve_poly_ineq(&disc, RelOp::Ge),
    ) else {
        return Ok(None);
    };
    let Some(base_dom) = intersect_intervals(&iv_nz, &iv_disc) else {
        return Ok(None);
    };
    if conds.len() == 1 && matches!(conds[0], Expr::Rel(RelOp::Eq, _, _)) {
        return super::vieta_cond::solve_vieta_eq_cond(
            input, &param, &pa, &pb, &pc, &base_dom, conds[0], &x1, &x2,
        );
    }
    let Some(cond_ivs) =
        super::vieta_cond::solve_vieta_ineq_conds(&pa, &pb, &pc, &conds, &x1, &x2)?
    else {
        return Ok(None);
    };
    let Some(final_ivs) = intersect_intervals(&base_dom, &cond_ivs) else {
        return Ok(None);
    };
    Ok(build_interval_sol(
        input,
        param,
        final_ivs,
        "ineq_system_intersect",
    ))
}

type ParamVietaSplit<'a> = (SymbolId, (UniPoly, UniPoly, UniPoly), Vec<&'a Expr>);

fn split_param_vieta_items<'a>(
    items: &'a [Expr],
    opts: &Opts,
    x: &SymbolId,
    x1: &SymbolId,
    x2: &SymbolId,
) -> Result<Option<ParamVietaSplit<'a>>, Unsupported> {
    let mut syms: BTreeSet<SymbolId> = items.iter().flat_map(Expr::free_symbols).collect();
    if !syms.remove(x) || !syms.remove(x1) || !syms.remove(x2) || syms.len() != 1 {
        return Ok(None);
    }
    let Some(param) = syms.into_iter().next() else {
        return Ok(None);
    };
    if opts.target_var().is_some_and(|tv| tv != &param) {
        return Ok(None);
    }
    let (mut quad, mut conds) = (None, Vec::new());
    for it in items {
        if let Some([Expr::Symbol(s), set_e]) = func_args(it, "set_in", 2)
            && (s == x1 || s == x2)
            && func_args(set_e, "set_R", 1).is_some()
        {
            continue;
        }
        if quad.is_none()
            && let Some(q) = extract_param_quad(it, x, x1, x2, &param)?
        {
            quad = Some(q);
            continue;
        }
        conds.push(it);
    }
    let Some(q) = quad else {
        return Ok(None);
    };
    Ok((!conds.is_empty()).then_some((param, q, conds)))
}

pub(super) fn extract_param_quad(
    eq: &Expr,
    x: &SymbolId,
    x1: &SymbolId,
    x2: &SymbolId,
    param: &SymbolId,
) -> Result<Option<(UniPoly, UniPoly, UniPoly)>, Unsupported> {
    let Expr::Rel(RelOp::Eq, l, r) = eq else {
        return Ok(None);
    };
    let poly_side = if const_rat(r) == Some(Rat::zero()) {
        l.as_ref()
    } else if const_rat(l) == Some(Rat::zero()) {
        r.as_ref()
    } else if is_factored_rhs(r, x, x1, x2, l, param)? {
        l.as_ref()
    } else if is_factored_rhs(l, x, x1, x2, r, param)? {
        r.as_ref()
    } else {
        return Ok(None);
    };
    let syms = poly_side.free_symbols();
    if !syms.contains(x) || syms.contains(x1) || syms.contains(x2) {
        return Ok(None);
    }
    let Some(mp) = MultiPoly::from_expr(poly_side)? else {
        return Ok(None);
    };
    if mp.degree_in(x) != 2 {
        return Ok(None);
    }
    let cs = mp.coeffs_in(x);
    let get = |d: u32| -> Result<Option<UniPoly>, Unsupported> {
        let e = cs
            .get(&d)
            .map(MultiPoly::to_expr)
            .unwrap_or_else(|| Expr::int(0));
        UniPoly::from_expr(&e, param)
    };
    let (Some(a), Some(b), Some(c)) = (get(2)?, get(1)?, get(0)?) else {
        return Ok(None);
    };
    Ok((!a.is_zero()).then_some((a, b, c)))
}

fn is_factored_rhs(
    rhs: &Expr,
    x: &SymbolId,
    x1: &SymbolId,
    x2: &SymbolId,
    lhs: &Expr,
    param: &SymbolId,
) -> Result<bool, Unsupported> {
    let (Some(rmp), Some(lmp)) = (MultiPoly::from_expr(rhs)?, MultiPoly::from_expr(lhs)?) else {
        return Ok(false);
    };
    if lmp.degree_in(x) != 2 {
        return Ok(false);
    }
    let lead = lmp
        .coeffs_in(x)
        .get(&2)
        .cloned()
        .unwrap_or_else(MultiPoly::zero);
    let f1 = MultiPoly::var(x.clone()).checked_sub(&MultiPoly::var(x1.clone()))?;
    let f2 = MultiPoly::var(x.clone()).checked_sub(&MultiPoly::var(x2.clone()))?;
    let expected = lead.checked_mul(&f1)?.checked_mul(&f2)?;
    let _ = param;
    Ok(rmp == expected)
}
