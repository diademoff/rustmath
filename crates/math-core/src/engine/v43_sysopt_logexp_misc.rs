//! Monotone log product (LE6b) and fractional-power symmetric (LE6c) systems.
#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};

use crate::ast::{
    Bound, Expr, FuncKind, Interval, Opts, RelOp, Report, Solution, SymbolId, Unsupported,
};
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;

use super::super::alg_eq::real_roots;
use super::common::{
    const_rat, dedup_tuples, diff_expr, flip_rel, rat_expr, solve_quad_rat, sub_one, tuple_ok,
};
use super::logexp_seq::exact_int_log;
use super::{build_interval_sol, build_tuple_sol};

/// LE6b: Strictly monotone log-product inequality (`[229]`).
pub(super) fn try_solve_monotone_log_prod(
    input: &Expr,
    items: &[Expr],
    opts: &Opts,
) -> Result<Option<(Solution, Report)>, Unsupported> {
    let Some((var, lo, lo_cl, p1, p2, b1, b2, rhs, eff)) = parse_monotone_log_prod(items, opts)?
    else {
        return Ok(None);
    };
    if !poly_gt1_and_inc_from(&p1, &lo)? || !poly_gt1_and_inc_from(&p2, &lo)? {
        return Ok(None);
    }
    let Some(r_val) = find_monotone_log_hit(&p1, &p2, &b1, &b2, &lo, &rhs)? else {
        return Ok(None);
    };
    let lo_b = if lo_cl {
        Bound::closed(rat_expr(&lo))
    } else {
        Bound::open(rat_expr(&lo))
    };
    let Some(iv) = (match eff {
        RelOp::Le => Interval::new(lo_b, Bound::closed(rat_expr(&r_val))).ok(),
        RelOp::Lt => Interval::new(lo_b, Bound::open(rat_expr(&r_val))).ok(),
        RelOp::Ge => Interval::new(Bound::closed(rat_expr(&r_val)), Bound::pos_inf()).ok(),
        RelOp::Gt => Interval::new(Bound::open(rat_expr(&r_val)), Bound::pos_inf()).ok(),
        _ => None,
    }) else {
        return Ok(None);
    };
    Ok(build_interval_sol(
        input,
        var,
        vec![iv],
        "ineq_system_intersect",
    ))
}

type MonotoneLogParsed = (SymbolId, Rat, bool, UniPoly, UniPoly, Rat, Rat, Rat, RelOp);

fn parse_monotone_log_prod(
    items: &[Expr],
    opts: &Opts,
) -> Result<Option<MonotoneLogParsed>, Unsupported> {
    let Some((var, lo, lo_cl, ineq)) = split_lower_and_ineq(items, opts) else {
        return Ok(None);
    };
    let Expr::Rel(op, l, r) = ineq else {
        return Ok(None);
    };
    let (prod_e, rhs, eff) = match (const_rat(r), const_rat(l)) {
        (Some(c), None) => (l.as_ref(), c, *op),
        (None, Some(c)) => (r.as_ref(), c, flip_rel(*op)),
        _ => return Ok(None),
    };
    let Expr::Mul(fs) = prod_e else {
        return Ok(None);
    };
    let [Expr::Func(FuncKind::Log, g1), Expr::Func(FuncKind::Log, g2)] = fs.as_slice() else {
        return Ok(None);
    };
    if g1.len() != 2 || g2.len() != 2 {
        return Ok(None);
    }
    let (Some(b1), Some(b2)) = (const_rat(&g1[1]), const_rat(&g2[1])) else {
        return Ok(None);
    };
    if b1 <= Rat::one() || b2 <= Rat::one() {
        return Ok(None);
    }
    let (Some(p1), Some(p2)) = (
        UniPoly::from_expr(&g1[0], &var)?,
        UniPoly::from_expr(&g2[0], &var)?,
    ) else {
        return Ok(None);
    };
    Ok(Some((var, lo, lo_cl, p1, p2, b1, b2, rhs, eff)))
}

fn split_lower_and_ineq<'a>(
    items: &'a [Expr],
    opts: &Opts,
) -> Option<(SymbolId, Rat, bool, &'a Expr)> {
    if items.len() != 2 {
        return None;
    }
    let syms: BTreeSet<SymbolId> = items.iter().flat_map(Expr::free_symbols).collect();
    let (1, Some(var)) = (syms.len(), syms.into_iter().next()) else {
        return None;
    };
    if opts.target_var().is_some_and(|tv| tv != &var) {
        return None;
    }
    let (mut lower, mut ineq) = (None, None);
    for it in items {
        if let Expr::Rel(op, l, r) = it {
            if l.as_ref() == &Expr::Symbol(var.clone())
                && matches!(op, RelOp::Gt | RelOp::Ge)
                && let Some(c) = const_rat(r)
            {
                lower = Some((c, *op == RelOp::Ge));
            } else if r.as_ref() == &Expr::Symbol(var.clone())
                && matches!(op, RelOp::Lt | RelOp::Le)
                && let Some(c) = const_rat(l)
            {
                lower = Some((c, *op == RelOp::Le));
            } else {
                ineq = Some(it);
            }
        }
    }
    let (lo, lo_cl) = lower?;
    Some((var, lo, lo_cl, ineq?))
}

fn find_monotone_log_hit(
    p1: &UniPoly,
    p2: &UniPoly,
    b1: &Rat,
    b2: &Rat,
    lo: &Rat,
    rhs: &Rat,
) -> Result<Option<Rat>, Unsupported> {
    for k in -8i64..=20i64 {
        let cand = Rat::from_i64(k);
        if cand < *lo {
            continue;
        }
        let (v1, v2) = (p1.eval_rat(&cand)?, p2.eval_rat(&cand)?);
        if let (Some(e1), Some(e2)) = (exact_int_log(&v1, b1), exact_int_log(&v2, b2))
            && Rat::from_i64(e1.saturating_mul(e2)) == *rhs
        {
            return Ok(Some(cand));
        }
    }
    Ok(None)
}

fn poly_gt1_and_inc_from(p: &UniPoly, lo: &Rat) -> Result<bool, Unsupported> {
    if p.is_zero() || p.degree().is_none_or(|d| d == 0 || d > 2) {
        return Ok(false);
    }
    let v_lo = p.eval_rat(lo)?;
    if v_lo < Rat::one() {
        return Ok(false);
    }
    let dp = p.derivative()?;
    if dp.degree() == Some(0) {
        return Ok(dp.coeff(0).is_positive());
    }
    Ok(dp.coeff(1).is_positive() && dp.eval_rat(lo)?.is_positive())
}

/// LE6c: `{x^(3/2) + y = c1, x + y^(2/3) = c2, x > 0, y > 0}` (`[234]`).
pub(super) fn try_solve_frac_pow_sym(
    input: &Expr,
    items: &[Expr],
    opts: &Opts,
) -> Result<Option<(Solution, Report)>, Unsupported> {
    if items.len() != 4 || opts.target_var().is_some() {
        return Ok(None);
    }
    let vars: Vec<SymbolId> = items
        .iter()
        .flat_map(Expr::free_symbols)
        .collect::<BTreeSet<_>>()
        .into_iter()
        .collect();
    let eqs: Vec<&Expr> = items
        .iter()
        .filter(|e| matches!(e, Expr::Rel(RelOp::Eq, _, _)))
        .collect();
    let pos_ok = items
        .iter()
        .filter(|e| !matches!(e, Expr::Rel(RelOp::Eq, _, _)))
        .all(|e| {
            matches!(e, Expr::Rel(RelOp::Gt, l, r) if const_rat(r) == Some(Rat::zero()) && matches!(l.as_ref(), Expr::Symbol(_)))
                || matches!(e, Expr::Rel(RelOp::Lt, l, r) if const_rat(l) == Some(Rat::zero()) && matches!(r.as_ref(), Expr::Symbol(_)))
        });
    if vars.len() != 2 || eqs.len() != 2 || !pos_ok {
        return Ok(None);
    }
    for (x, y) in [(&vars[0], &vars[1]), (&vars[1], &vars[0])] {
        let Some((c3, c2)) = extract_frac_pow_consts(&eqs, x, y)? else {
            continue;
        };
        let (Ok(k0), Ok(k1)) = (
            c3.checked_mul(&Rat::from_i64(2)),
            c2.checked_mul(&Rat::from_i64(-3)),
        ) else {
            continue;
        };
        let s_poly = UniPoly::from_coeffs(vec![k0, k1, Rat::zero(), Rat::one()])?;
        let ext = real_roots(&s_poly)?;
        if ext.unresolved_real {
            continue;
        }
        let tuples = lift_frac_pow_tuples(items, x, y, &c2, ext.roots);
        return Ok(build_tuple_sol(
            input,
            vars.clone(),
            dedup_tuples(&vars, tuples),
            "sys_v43_sym_diff",
            Vec::new(),
        ));
    }
    Ok(None)
}

fn extract_frac_pow_consts(
    eqs: &[&Expr],
    x: &SymbolId,
    y: &SymbolId,
) -> Result<Option<(Rat, Rat)>, Unsupported> {
    let (u, v) = (SymbolId::new("__u_fp"), SymbolId::new("__v_fp"));
    let x_sub = Expr::pow(Expr::Symbol(u.clone()), Expr::int(2));
    let y_sub = Expr::pow(Expr::Symbol(v.clone()), Expr::int(3));
    let simp_eq = |eq: &Expr| -> Option<MultiPoly> {
        let Expr::Rel(RelOp::Eq, l, r) = eq else {
            return None;
        };
        let s = simplify_frac_pow(&sub_one(&sub_one(&diff_expr(l, r), x, &x_sub), y, &y_sub));
        MultiPoly::from_expr(&s).ok()?
    };
    let (Some(m1), Some(m2)) = (simp_eq(eqs[0]), simp_eq(eqs[1])) else {
        return Ok(None);
    };
    let u3v3 = MultiPoly::var(u.clone())
        .checked_pow(3)?
        .checked_add(&MultiPoly::var(v.clone()).checked_pow(3)?)?;
    let u2v2 = MultiPoly::var(u)
        .checked_pow(2)?
        .checked_add(&MultiPoly::var(v).checked_pow(2)?)?;
    if let (Some(d3), Some(d2)) = (
        m1.checked_sub(&u3v3)?.as_constant().cloned(),
        m2.checked_sub(&u2v2)?.as_constant().cloned(),
    ) {
        Ok(Some((d3.neg_val(), d2.neg_val())))
    } else if let (Some(d3), Some(d2)) = (
        m2.checked_sub(&u3v3)?.as_constant().cloned(),
        m1.checked_sub(&u2v2)?.as_constant().cloned(),
    ) {
        Ok(Some((d3.neg_val(), d2.neg_val())))
    } else {
        Ok(None)
    }
}

fn lift_frac_pow_tuples(
    items: &[Expr],
    x: &SymbolId,
    y: &SymbolId,
    c2: &Rat,
    roots: Vec<(Expr, u8)>,
) -> Vec<BTreeMap<SymbolId, Expr>> {
    let mut tuples = Vec::new();
    for (s_rt, _) in roots {
        let Some(sr) = const_rat(&s_rt).filter(Rat::is_positive) else {
            continue;
        };
        let Ok(pr) = sr
            .checked_mul(&sr)
            .and_then(|s2| s2.checked_sub(c2))
            .and_then(|d| d.checked_div(&Rat::from_i64(2)))
        else {
            continue;
        };
        if !pr.is_positive() {
            continue;
        }
        let Some(uv_rts) = solve_quad_rat(&Rat::one(), &sr.neg_val(), &pr) else {
            continue;
        };
        for ue in &uv_rts {
            for ve in &uv_rts {
                let (Some(ur), Some(vr)) = (const_rat(ue), const_rat(ve)) else {
                    continue;
                };
                if ur.checked_add(&vr).ok() != Some(sr.clone())
                    || ur.checked_mul(&vr).ok() != Some(pr.clone())
                    || !ur.is_positive()
                    || !vr.is_positive()
                {
                    continue;
                }
                let (Ok(xv), Ok(yv)) = (ur.checked_pow(2), vr.checked_pow(3)) else {
                    continue;
                };
                let t = BTreeMap::from([(x.clone(), rat_expr(&xv)), (y.clone(), rat_expr(&yv))]);
                if tuple_ok(items, &t) {
                    tuples.push(t);
                }
            }
        }
    }
    tuples
}

fn simplify_frac_pow(e: &Expr) -> Expr {
    match e {
        Expr::Pow(b, ex) => {
            let sb = simplify_frac_pow(b);
            if let Expr::Pow(inn, e1) = &sb
                && let (Some(r1), Some(r2)) = (const_rat(e1), const_rat(ex))
                && let Ok(prod) = r1.checked_mul(&r2)
                && prod.is_integer()
                && let Some(k) = prod.numer().to_i64()
            {
                return Expr::pow(inn.as_ref().clone(), Expr::int(k));
            }
            Expr::pow(sb, ex.as_ref().clone())
        }
        Expr::Add(xs) => Expr::add(xs.iter().map(simplify_frac_pow).collect()),
        Expr::Mul(xs) => Expr::mul(xs.iter().map(simplify_frac_pow).collect()),
        _ => e.clone(),
    }
}
